import json,sys,itertools
from fractions import Fraction as F
def leak(f):
    a,b=f['before'],f['after']
    return sorted(a['evidence'])!=sorted(b['evidence']) or a['authority']!=b['authority']
def moved(f):
    a,b=f['before'],f['after']
    return f['change']=='salience_only' and (a['salience']!=b['salience'] or a['confidence']!=b['confidence'])
def run(check):
    try:
        f=json.load(open(sys.argv[1]))
        lk=leak(f);m=moved(f)
        if f['role']=='positive' and m and not lk and check(f['data']):
            print('POSITIVE_HOLDS');return 0
        if f['role']=='negative' and m and lk:
            print('NEGATIVE_HOLDS');return 0
    except Exception:
        pass
    return 1
def check(d):
    Q=d['Q'];v=d['d']
    qt=lambda x:[sum(Q[i][j]*x[i] for i in range(len(x))) for j in range(len(Q[0]))]
    s1,s2=[1,0],[0,1]
    return qt(v)==[0]*len(Q[0]) and any(v) and qt(s1)==qt(s2) and s1!=s2 and [a-b for a,b in zip(s1,s2)]==v
sys.exit(run(check))
