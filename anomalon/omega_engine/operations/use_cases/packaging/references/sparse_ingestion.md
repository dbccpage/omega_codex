# Sparse External Repository Ingestion Protocol

**Document:** `anomalon/omega_engine/operations/use_cases/packaging/references/sparse_ingestion.md`  
**Status:** `ACTIVE`  
**AuthorityEffect:** `None`  
**Classification:** Operational Procedure

---

## 1. Purpose & Scope

When importing targeted application subdirectories, test fixtures, or research paper packages from large upstream monorepos (e.g. `CODA`), a full git clone wastes network bandwidth and local disk space. This procedure defines the standardized, zero-bloat workflow for selective asset ingestion into local bounded contexts.

---

## 2. Ingestion Protocol

### Step 1: Initialize Minimal Sparse Clone in Scratch Space

Clone only commit metadata without downloading tree blobs:

```bash
git clone --depth 1 --filter=blob:none --no-checkout <REPO_URL> <SCRATCH_DIR>
```

### Step 2: Configure Sparse-Checkout Patterns

Specify the exact target directory paths to retrieve:

```bash
git -C <SCRATCH_DIR> sparse-checkout set <PATH_1> <PATH_2>
```

### Step 3: Populate Worktree for Selected Paths

Perform checkout to retrieve only the matching trees and blobs:

```bash
git -C <SCRATCH_DIR> checkout
```

### Step 4: Transfer Files and Clean Scratch Space

Transfer the assets into the target destination (using `robocopy` on Windows or `rsync` on POSIX), verify presence, and immediately delete the temporary scratch clone:

```powershell
robocopy "<SCRATCH_DIR>\<PATH_1>" "<TARGET_DEST_1>" /E /NFL /NDL /NJH /NJS /nc /ns /np
robocopy "<SCRATCH_DIR>\<PATH_2>" "<TARGET_DEST_2>" /E /NFL /NDL /NJH /NJS /nc /ns /np
Remove-Item -Recurse -Force "<SCRATCH_DIR>"
```

### Step 5: Clean Worktree Staging

Audit the staged changes with `git status` to ensure no transient files, `.gitkeep` placeholders in populated folders, or untracked temporary archives remain.

---

## 3. Claim Hygiene Summary

1. **What it supports:**
   - Standardizes the minimal-bandwidth retrieval of scoped subtrees from external git remotes without storing irrelevant upstream commit histories.
2. **What it does not support:**
   - Does not establish ongoing synchronization, submodules, or two-way upstream git writebacks.
3. **Narrowest defensible claim:**
   - Provides a repeatable local command sequence to copy specific remote folders into repository worktrees without full repository bloat.
4. **Next test needed:**
   - Verify transferred files against upstream SHA-256 manifests where available.
