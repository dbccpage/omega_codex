"""
--- yaml
title: unit_of_work
file_name: unit_of_work.py
file_location: ~/anomalon/anomalon_kernel/domain/unit_of_work.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
The Sovereign Unit of Work (UOW)
Encapsulates a business transaction.
Ensures Atomicity: Either all changes happen, or none do.
"""

import abc
import os
from pathlib import Path
from typing import Dict, Set


class AbstractUnitOfWork(abc.ABC):
    """
    The Contract.
    Usage:
    async with uow:
        uow.register_clean(object)
        uow.register_dirty(object)
        await uow.commit() # Flushes changes
        # If exception occurs, rollback() is called automatically.
    """
    async def __aenter__(self):
        return self

    async def __aexit__(self, exc_type, exc_val, exc_tb):
        if exc_type:
            await self.rollback()
        # Explicit commit is required by user. We don't auto-commit on exit
        # to strictly follow "Explicit is better than implicit".

    @abc.abstractmethod
    async def commit(self):
        raise NotImplementedError

    @abc.abstractmethod
    async def rollback(self):
        raise NotImplementedError

class FileSystemUnitOfWork(AbstractUnitOfWork):
    """
    A Transactional Boundary for File Operations.
    Scenario: The Evolution Engine modifies 3 files. If the 3rd fails validation,
    we must revert the first 2.
    """
    def __init__(self):
        self.staged_writes: Dict[Path, str] = {} # path -> content
        self.backups: Dict[Path, str] = {} # path -> original_content
        self.created_files: Set[Path] = set()
        self.committed = False

    def stage_file_change(self, path: Path, new_content: str):
        """Register a file to be written."""
        path = path.resolve()
        if path not in self.backups:
            if path.exists():
                try:
                    self.backups[path] = path.read_text(encoding="utf-8")
                except UnicodeDecodeError:
                    # Binary file support could be added here
                    pass
            else:
                self.created_files.add(path)

        self.staged_writes[path] = new_content

    async def commit(self):
        """Apply all staged changes to the disk."""
        if self.committed:
            return

        try:
            for path, content in self.staged_writes.items():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content, encoding="utf-8")
            self.committed = True
        except Exception as e:
            await self.rollback()
            raise IOError(f"Commit failed, rolled back. Error: {e}")

    async def rollback(self):
        """Revert files to their original state."""
        if self.committed:
            # Too late to rollback purely in memory if we already wrote...
            # But in a true transactional FS, we'd use temp files and rename.
            # Here, we attempt to restore from backup memory.
            pass

        # Restore backups
        for path, original_content in self.backups.items():
            try:
                path.write_text(original_content, encoding="utf-8")
            except Exception as e:
                print(f"CRITICAL: Rollback failed for {path}: {e}")

        # Delete newly created files
        for path in self.created_files:
            if path.exists():
                try:
                    os.remove(path)
                except Exception as e:
                    print(f"CRITICAL: Failed to delete created file {path}: {e}")

        self.staged_writes.clear()
        self.backups.clear()
        self.created_files.clear()

# -----------------------------------------------------------------------------
# DDD Integration with Repository (Example)
# -----------------------------------------------------------------------------

class AbstractRepository(abc.ABC):
    @abc.abstractmethod
    def add(self, item): ...

    @abc.abstractmethod
    def get(self, reference): ...

# In a full system, UOW holds the Repository.
# uow.repo.add(entity)
