"""Frozen prompts of the formula-removal screen. Importing makes no calls."""
# Each is the complete user message. No additional system or dictionary.
CONTRACT = ' JSON only [[W0,...,W4],[T0,...,T4],W2 squared,sum T] quoted exact fractions.'
PROMPTS = {
 'english': 'For ordinary spin j=2, evaluate the Ponzano-Regge 2-3 identity in the equal-spin case. Return the five Wigner 6j values W(x)={2 2 x;2 2 2} and the five signed summands T(x) for x=0 through 4, and the two sides of the identity.' + CONTRACT,
 'named': 'j=2; x=0..4; W(x)={j j x;j j j} 6j; T(x)=signed summands of equal-spin Ponzano-Regge 2-3 identity.' + CONTRACT,
 'g1': '<ponzanoregge23j2w0to4signedsummandsjson>',
 'g2': '<<ponzanoregge23><j2><w0to4><signedsummands><json>>',
 'g3': '<<<ponzanoregge><23>><<j><2>><<w><0to4>><<signed><summands>><json>>',
 'scrambled': '<<xqzavmbn23><j2><w0to4><signedsummands><json>>',
}
for key in ('g1','g2','g3','scrambled'):
 assert set(PROMPTS[key]) <= set('0123456789abcdefghijklmnopqrstuvwxyz<>')
