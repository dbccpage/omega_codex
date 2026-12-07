import json,sys
f=json.load(open(sys.argv[1]))
def check(f):
 v=[];d=0
 for o in f['obligations']:
  r=o.get('receipt')
  ok=bool(o.get('proposal')) and bool(r) and r.get('status')=='pass' and bool(r.get('hash'))
  want='discharged' if ok else 'outstanding'
  if o['claimed_status']!=want:v.append('%s claimed %s but evidence supports %s'%(o['src'],o['claimed_status'],want))
  if want=='outstanding' and not o.get('reason'):v.append('%s outstanding without reason'%o['src'])
  if o['claimed_status']=='discharged':d+=1
 if f['remaining_owed']!=f['total_owed']-d:v.append('remaining owed miscounted')
 return v
v=check(f)
r=f['role']
if r=='positive' and not v:
 print('POSITIVE_HOLDS');sys.exit(0)
if r=='negative' and v:
 print('NEGATIVE_HOLDS');sys.exit(0)
sys.exit(1)
