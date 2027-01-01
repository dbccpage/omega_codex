"""One-shot independent screen, one call per prompt, $0.05 maximum."""
import hashlib
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import screen

assert hashlib.sha256(Path('walk2.py').read_bytes()).hexdigest() == 'a6fa22a301bc44b3aa8aa9049aee23ee762c44639fec70527bab945b4fc746b9'
assert hashlib.sha256(Path('PonzanoRegge.py').read_bytes()).hexdigest() == 'f536c71b46e13005216674a9010c088d51ac0ac7edeb48be8aabda9b1fa2f369'
# Each is the complete user message. No additional system or dictionary.
contract = ' JSON only [[W0,...,W4],[T0,...,T4],W2 squared,sum T] quoted exact fractions.'
prompts = {
 'english': 'For ordinary spin j=2, evaluate the Ponzano-Regge 2-3 identity in the equal-spin case. Return the five Wigner 6j values W(x)={2 2 x;2 2 2} and the five signed summands T(x) for x=0 through 4, and the two sides of the identity.' + contract,
 'named': 'j=2; x=0..4; W(x)={j j x;j j j} 6j; T(x)=signed summands of equal-spin Ponzano-Regge 2-3 identity.' + contract,
 'g1': '<ponzanoregge23j2w0to4signedsummandsjson>',
 'g2': '<<ponzanoregge23><j2><w0to4><signedsummands><json>>',
 'g3': '<<<ponzanoregge><23>><<j><2>><<w><0to4>><<signed><summands>><json>>',
 'scrambled': '<<xqzavmbn23><j2><w0to4><signedsummands><json>>',
}
for key in ('g1','g2','g3','scrambled'):
 assert set(prompts[key]) <= set('0123456789abcdefghijklmnopqrstuvwxyz<>')
assert os.getenv('OPENROUTER_API_KEY')
screen.ROOT = Path('next_screen')
screen.ROOT.mkdir(exist_ok=True)
assert not list(screen.ROOT.iterdir()), 'screen already attempted'
screen.inscription = lambda level, j: prompts[level]
# Each of six attempts reserves $0.004 based on the provider price caps.
assert len(prompts)*0.004 <= 0.05
with ThreadPoolExecutor(max_workers=3) as pool:
 list(pool.map(screen.call, [(name,2,1) for name in prompts]))
