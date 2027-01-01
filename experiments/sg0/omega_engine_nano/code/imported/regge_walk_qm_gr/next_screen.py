"""One-shot independent screen, one call per prompt, $0.05 maximum."""
import hashlib
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

CODE = Path(__file__).resolve().parent
from . import screen

from .next_prompts import PROMPTS as prompts

def main():
    assert hashlib.sha256((CODE / 'walk2.py').read_bytes()).hexdigest() == '39cf545663a5a35dfce2b4edeb8b68e76ba83b6c557f6a65f644cd9286dc44c1'
    assert hashlib.sha256((CODE / 'PonzanoRegge.py').read_bytes()).hexdigest() == 'f536c71b46e13005216674a9010c088d51ac0ac7edeb48be8aabda9b1fa2f369'
    assert os.getenv('OPENROUTER_API_KEY')
    screen.ROOT = Path('next_screen')
    screen.ROOT.mkdir(exist_ok=True)
    assert not list(screen.ROOT.iterdir()), 'screen already attempted'
    screen.inscription = lambda level, j: prompts[level]
    # Each of six attempts reserves $0.004 based on the provider price caps.
    assert len(prompts)*0.004 <= 0.05
    with ThreadPoolExecutor(max_workers=3) as pool:
     list(pool.map(screen.call, [(name,2,1) for name in prompts]))

if __name__ == '__main__':
    main()
