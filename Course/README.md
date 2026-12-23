# Lean 课程讲义

从 [Course.lean](../Course.lean) 查看全部讲义。打开单个文件即可在 Lean Infoview 中跟随示例。讲义使用 Lean 的模块系统，各文件可以重复使用同一组示例名称。

## 第一讲

- [类型与证明](Lecture01/Class01_Type_in_Lean.lean)
- [改写与计算](Lecture01/Class01_Rewrite_and_Calculate.lean)
- [课堂实录](Lecture01/ClassReal01.lean)

## 第二讲

- [section 和 namespace](Lecture02/Class02_Section_and_Namespace.lean)

## 构建与维护

在仓库根目录运行 `lake build Course` 检查讲义，运行 `lake build MIL` 检查教材。新增讲义时，在对应的 Lecture 目录下创建文件，再把模块导入加到 [Course.lean](../Course.lean)。

个人仓库使用 `origin`，官方教材使用 `upstream`。远端设置只对本地克隆生效。从个人仓库重新克隆后，可运行以下命令添加官方更新源并禁用向该远端推送。

```sh
git remote add upstream https://github.com/leanprover-community/mathematics_in_lean
git remote set-url --push upstream DISABLED
```

在工作区干净的 master 分支上查看官方更新。

```sh
git fetch upstream
git diff --stat master...upstream/master
```

确认 Lean 和 Mathlib 版本兼容后，用 `git merge upstream/master` 合并。若有冲突，检查本地版本适配并解决冲突。运行 `lake build MIL Course` 验证后，再用 `git push origin master` 同步到个人仓库。
