#!/usr/bin/env python3
"""Step 0 CLI: one omega-engine round. AuthorityEffect: None.
Default --dry-run prints assembled prompts and sends nothing. Live calls need
explicit --live (free models only unless --allow-paid). --fake runs offline
with canned replies for plumbing checks; it is not a research result.
"""
from __future__ import annotations
import argparse, json, sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from omega_engine.engine import Seat, FakeProvider, LlmCallProvider, assemble_prompts, run_round
from omega_engine.errors import Refusal
HERE=Path(__file__).resolve().parent
REPO=HERE.parents[1]
DEFAULT_CRUCIBLE=REPO/"experiments/008_delusional_idea/round_005/crucible_test.py"
def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--round-dir",required=True)
    ap.add_argument("--dry-run",action="store_true",help="print prompts, send nothing (default)")
    ap.add_argument("--live",action="store_true",help="explicitly permit live model calls")
    ap.add_argument("--fake",action="store_true",help="offline canned provider")
    ap.add_argument("--offline-demo",action="store_true",
                    help="deterministic offline all-stages synthetic pipeline")
    ap.add_argument("--allow-paid",action="store_true")
    ap.add_argument("--state",default="")
    ap.add_argument("--crucible",default=str(DEFAULT_CRUCIBLE))
    ap.add_argument("--constructor-prompt",default=str(REPO/"experiments/008_delusional_idea/round_005/stage1_generator.md"))
    ap.add_argument("--opposer-prompt",default=str(REPO/"experiments/008_delusional_idea/round_005/stage3_critic.md"))
    ap.add_argument("--consolidator-prompt",default="")
    ap.add_argument("--constructor-model",default="nvidia/nemotron-3-ultra-550b-a55b")
    ap.add_argument("--opposer-model",default="recursive/flint-v1.1:free")
    ap.add_argument("--consolidator-model",default="gemini-4-hydrogen")
    a=ap.parse_args(argv)
    seats={"constructor":Seat("constructor",a.constructor_model,a.constructor_prompt),
           "opposer":Seat("opposer",a.opposer_model,a.opposer_prompt),
           "consolidator":Seat("consolidator",a.consolidator_model,a.consolidator_prompt)}
    state=None
    if a.state:
        from omega_engine.state import load_state; state=load_state(a.state)
    try:
        if a.offline_demo:
            from omega_engine.engine import run_offline_pipeline
            receipt=run_offline_pipeline(a.round_dir)
            print(json.dumps(receipt,indent=2,sort_keys=True,default=str))
            return 0 if receipt["terminal"]=="VERIFIED" else 1
        if not a.live and not a.fake:
            prompts=assemble_prompts(seats,state)
            for name in ("constructor","opposer","consolidator"):
                print(f"===== {name} prompt (model {seats[name].model_id}) =====")
                print(prompts[name])
            print("DRY-RUN: nothing sent. AuthorityEffect: None.")
            return 0
        provider=FakeProvider() if a.fake else LlmCallProvider(HERE/"llm_call.py",allow_paid=a.allow_paid)
        receipt=run_round(a.round_dir,seats,provider,a.crucible,state=state)
        print(json.dumps(receipt,indent=2,sort_keys=True,default=str))
        return 0 if receipt["terminal"]=="ROUND_COMPLETE" else 1
    except Refusal as e:
        print(f"REFUSED {e.code}: {e.message}",file=sys.stderr); return 2
if __name__=="__main__":
    raise SystemExit(main())
