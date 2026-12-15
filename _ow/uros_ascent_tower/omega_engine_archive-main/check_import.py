import os
import sys

print(f"CWD: {os.getcwd()}")
print(f"Path: {sys.path}")
try:
    import evolution_harness
    print(f"Imported module: {evolution_harness.__name__}")
    print(f"Import successful: {evolution_harness.__name__}")
except Exception as e:
    print(f"Import failed: {e}")
