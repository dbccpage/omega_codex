import os, sys
from pathlib import Path
NVIDIA=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(NVIDIA))
def crucible_path():
    env=os.environ.get("OMEGA_CRUCIBLE_PATH")
    if env: return env
    p=NVIDIA.parent/"008_delusional_idea/round_005/crucible_test.py"
    return str(p)
def llm_call_path():
    env=os.environ.get("OMEGA_LLM_CALL_PATH")
    if env: return env
    return str(NVIDIA/"llm_call.py")
