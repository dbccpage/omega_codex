import sys,json
f=json.load(open(sys.argv[1]))
def led():
    L=f['ledger'];a=L['before'];b=L['after']
    g=lambda s:sorted(i['id'] for i in s['items'] if i['source'] in L['admit'])
    ev=g(a)!=g(b);sa=a['salience']!=b['salience']
    return ev==L['evidence_changed'] and sa==L['salience_changed'] and (ev or (a['confidence']==b['confidence'] and a['authority']==b['authority']))
def fin(fail):
    r=f['role']
    if r=='positive' and fail is None and led():
        print('POSITIVE_HOLDS');sys.exit(0)
    if r=='negative' and fail is not None and fail==f.get('expected_failure'):
        print('NEGATIVE_HOLDS');sys.exit(0)
    sys.exit(1)
def check():
    O=f['obs']
    if any(o['valence'] not in (0,1) for o in O): return 'exceeds_one_bit'
    req={}
    for o in O:
        k=tuple(o['roles'])
        if len(k)!=4: return 'bad_tuple'
        req.setdefault(k,set()).add(o['valence'])
    idx={k:sum(b<<j for j,b in enumerate(k)) for k in req}
    n=0
    for fn in range(65536):
        if all(((fn>>idx[k])&1) in v for k,v in req.items()): n+=1
    return None if n==0 else 'fifth_role_redundant'
fin(check())
