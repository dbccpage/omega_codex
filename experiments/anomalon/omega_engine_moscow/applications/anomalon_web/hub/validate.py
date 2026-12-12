"""Check built site against handoff JSON. Usage: python validate.py <site_dir> <handoff_dir>"""
import json, re, sys, html
from html.parser import HTMLParser
from pathlib import Path
site, ho = Path(sys.argv[1]), Path(sys.argv[2])
RENAMED = {  # vocabulary-ban rewordings (same lesson ids)
 "The Simulation Argument as Philosophy":"The Simulation Argument as an Interpretive Claim",
 "The Hard Problem as a Philosophical Question":"The Hard Problem as an Open Question",
 "Philosophical Zombies and Modal Assumptions":"Zombie Thought Experiments and Modal Assumptions",
 "Fecundity Principles as Metaphysical Proposals":"Fecundity Principles as Declared Proposals"}
class P(HTMLParser):
    def __init__(s): super().__init__(); s.ids=set(); s.hrefs=[]; s.dup=[]
    def handle_starttag(s,t,a):
        a=dict(a)
        if 'id' in a:
            if a['id'] in s.ids: s.dup.append(a['id'])
            s.ids.add(a['id'])
        if t=='a' and a.get('href'): s.hrefs.append(a['href'])
pages={}
for f in ['index.html','about/index.html','contact/index.html','research/index.html','education/index.html']:
    p=P(); txt=(site/f).read_text(encoding='utf-8'); p.feed(txt); pages['/'+f.replace('index.html','')]=(p,txt)
fail=[]
def ok(c,m): print(('PASS ' if c else 'FAIL ')+m); c or fail.append(m)
E=json.loads((ho/'education.json').read_text()); R=json.loads((ho/'research.json').read_text())
ep,etxt=pages['/education/']
lessons=[l for u in E['units'] for l in u['lessons']]
ok(len(E['volumes'])==16 and len(E['units'])==69 and len(lessons)==1024,'education.json 16/69/1024')
ok(sorted(l['number'] for l in lessons)==list(range(1,1025)),'lesson numbers 1..1024 exactly once')
ok(sorted(l['legacy_grid_id'] for l in lessons)==list(range(1024)),'legacy_grid_id 0..1023')
missing=[l['id'] for l in lessons if l['id'] not in ep.ids]; ok(not missing,f'all 1024 lesson ids on page ({len(missing)} missing)')
unesc=html.unescape(etxt)
mt=[l['title'] for l in lessons if RENAMED.get(l['title'],l['title']) not in unesc]; ok(not mt,f'all lesson titles on page ({len(mt)} missing) {mt[:3]}')
ok(all(u.get('id',f"unit-{u['number']:02d}") in ep.ids for u in E['units']),'all 69 unit anchors')
ok(all(f"volume-{v['roman'].lower() if isinstance(v,dict) else v}" in ep.ids for v in E['volumes']),'all 16 volume anchors')
ok(etxt.count('class="an-lesson-row"')==1024,'1024 searchable lesson rows')
built=json.loads((site/'education/curriculum.json').read_text())
bl=[l for u in built['units'] for l in u['lessons']]
ok([(l['id'],l['number'],l['legacy_grid_id'],l['lane']) for l in bl]==[(l['id'],l['number'],l['legacy_grid_id'],l['lane']) for l in lessons],'curriculum.json ids/numbers/lanes match education.json')
rp,rtxt=pages['/research/']
def walk(ts,d=0):
    for t in ts: yield t,d; yield from walk(t.get('children',[]),d+1)
nodes=list(walk(R['topics']))
roots=[n for n,d in nodes if d==0]; leaves=[n for n,_ in nodes if not n.get('children')]; subs=[n for n,d in nodes if d>0 and n.get('children')]
ok((len(roots),len(subs),len(leaves),len(nodes))==(10,95,388,493),f'research.json 10/95/388/493 got {(len(roots),len(subs),len(leaves),len(nodes))}')
ok(len({n['id'] for n,_ in nodes})==493,'research ids unique')
rm=[n['id'] for n,_ in nodes if n['id'] not in rp.ids]; ok(not rm,f'all 493 research ids on page ({len(rm)} missing)')
rt=[n['title'] for n,_ in nodes if n['title'] not in html.unescape(rtxt)]; ok(not rt,f'all research titles on page ({len(rt)} missing) {rt[:3]}')
st=R['source_stage_navigation']; bad=[k for k,v in st.items() if v.split('#')[1] not in rp.ids]
ok(len(st)==36 and not bad,f'36 source stages resolve ({bad})')
# every internal link resolves
brk=[]
for page,(p,_) in pages.items():
    for h in p.hrefs:
        if h.startswith(('http','mailto:')) or h in ('/sign-in','/app','/workbench'): continue  # Next.js routes in ../app
        path,_,frag=h.partition('#'); path=path or page
        if path.endswith('.json'): 
            if not (site/path.lstrip('/')).exists(): brk.append(h)
            continue
        if path not in pages: brk.append(h); continue
        if frag and frag not in pages[path][0].ids: brk.append(page+' -> '+h)
n=sum(len(p.hrefs) for p,_ in pages.values())
ok(not brk,f'{n} links checked, {len(brk)} broken {brk[:5]}')
ok(not any(p.dup for p,_ in pages.values()),'no duplicate element ids')
ban=[f for f,(p,t) in pages.items() if re.search(r'philosoph|metaphysic|ontolog',t,re.I)]
ok(not ban,f'no banned vocabulary in pages {ban}')
ok(not re.search(r'the_symbol_game',''.join(t for _,t in pages.values())),'no private upstream named')
print('RESULT', 'FAIL' if fail else 'PASS', len(fail))
