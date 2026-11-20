"""Build the offline graph explorer and its dependency-ranked vector and bitmap exports."""

import argparse
import hashlib
import json
import math
import re
from tempfile import TemporaryDirectory
from collections import defaultdict, deque
from functools import lru_cache
from html import escape
from pathlib import Path

from build_graph import scc


OUT = Path(__file__).resolve().parents[1]
W, GAP, LEFT, TOP, PADDING = 264, 68, 162, 118, 24
BG, INK, QUIET, RULE = "#f5f4ee", "#142a29", "#485957", "#d4d8ce"
PALETTE = {
    "PROVED":"#245b50", "CHECKED":"#205a75", "REFUTED":"#973e40", "ASSUMED":"#665228",
    "CONJECTURE":"#785218", "UNRESOLVED":"#795018", "INACCESSIBLE":"#613e67",
    "REPORTED":"#545275", "OPEN":"#865816", "OWED":"#865816", "WITNESS":"#873e49",
    "SUPPLIED":"#496142", "CHOSEN":"#485d4e", "FORCED":"#2e6250",
}
LINE = {
    "support":("#446e61",(),1.8), "bridge":("#98611f",(8,5),2),
    "counter":("#a0474d",(6,3,1,3),2.2), "record":("#5c7484",(2,4),1.5),
    "reference":("#8b948c",(2,5),1.2),
}
OVERVIEW_IDS = (
    "IK-OBJ-DIFFERENCE","IK-NODE-0203","IK-OBJ-CONFLICT","IK-NODE-0227",
    "IK-NODE-0201","IK-NODE-0001","IK-NODE-0002","IK-TERM-REQUIRED-COLORS",
    "IK-CEX-LOCAL-PASSES","IK-NODE-0132","IK-NODE-0011","IK-CEX-COPY",
    "IK-OBL-HUMAN","IK-OBL-LIVE","IK-NODE-0014","IK-NODE-0305","IK-NODE-0501",
    "IK-NODE-0012","IK-NODE-0416",
)
REPRESENTATIVE = {
    "ancestry":"IK-NODE-0002", "bridges":("IK-OBL-ALIGN","IK-OBL-FOUND","IK-OBL-HUMAN","IK-OBL-LIVE"),
}


def dumps(x):
    return json.dumps(x, ensure_ascii=False, separators=(",",":"))


def json_script(x):
    return dumps(x).replace("<","\\u003c").replace("&","\\u0026").replace("\u2028","\\u2028").replace("\u2029","\\u2029")


@lru_cache(maxsize=None)
def font(size, bold=False, mono=False, serif=False):
    from PIL import ImageFont
    if mono:
        names = ["C:/Windows/Fonts/consola.ttf","DejaVuSansMono.ttf"]
    elif serif:
        names = ["C:/Windows/Fonts/georgia.ttf","DejaVuSerif.ttf"]
    elif bold:
        names = ["C:/Windows/Fonts/segoeuib.ttf","DejaVuSans-Bold.ttf"]
    else:
        names = ["C:/Windows/Fonts/segoeui.ttf","DejaVuSans.ttf"]
    for name in names:
        try:
            return ImageFont.truetype(name,size)
        except OSError:
            continue
    return ImageFont.load_default(size=size)


def require_reference_renderer():
    from PIL import __version__, features
    backend = (__version__, features.version("freetype2"), features.version("zlib"))
    reference = ("13.0.0", "2.14.3", "1.3.1.zlib-ng")
    if backend != reference:
        raise SystemExit(f"Exact renderer requires Pillow/FreeType/zlib {reference}, found {backend}. Use --check for structural validation.")
    faces = [
        ("Segoe UI", font(12), "704eada12961a27fd271f7d3b09e2066520e758390c1776744eff430fee30f6e"),
        ("Segoe UI Bold", font(12, bold=True), "b169e636719880976a97e94e3b1cb3dbe5f4a38eabc037bf9f2a9165154c3ad2"),
        ("Consolas", font(12, mono=True), "cf00b507b3286870cc5064ebd0633c303f70b491a4af25eec2d32df413db0179"),
        ("Georgia", font(12, serif=True), "38dffcaf1fac89492f7c56c600a14daf36ae42f7c21985cd4134ae113124a58f"),
    ]
    for name, face, expected in faces:
        path = getattr(face, "path", None)
        if (not isinstance(path, (str, Path)) or not Path(path).is_file() or
                hashlib.sha256(Path(path).read_bytes()).hexdigest() != expected or face.layout_engine != 0):
            raise SystemExit(f"Exact renderer requires the reference {name} font and BASIC layout. Use --check for structural validation.")


def wrap(txt, width, size, bold=False, mono=False, cap=None):
    f=font(size,bold,mono)
    result=[]
    line=""
    words=" ".join(str(txt).split()).split(" ")
    for word in words:
        if line and f.getlength(line+" "+word)>width:
            result.append(line)
            line=""
        while word and f.getlength(word)>width:
            short=word
            while f.getlength(short)>width:
                short=short[:-1]
            result.append(short)
            word=word[len(short):]
        if word:
            line=(line+" "+word).strip()
    if line or not result:
        result.append(line)
    if cap and len(result)>cap:
        result=result[:cap]
        while f.getlength(result[-1]+"…")>width:
            result[-1]=result[-1][:-1]
        result[-1]=result[-1].rstrip(".,;: ")+"…"
    return result


def supported_ranks(graph):
    ids=[n["id"] for n in graph["nodes"]]
    pairs=[(e["from"],e["to"]) for e in graph["edges"] if e["proof_path"]]
    groups=scc(ids,pairs)
    comp={k:i for i,group in enumerate(groups) for k in group}
    nxt=[set() for _ in groups]
    indeg=[0]*len(groups)
    depth=[0]*len(groups)
    for a,b in pairs:
        left,right=comp[a],comp[b]
        if left!=right and right not in nxt[left]:
            nxt[left].add(right)
            indeg[right]+=1
    q=deque(i for i,n in enumerate(indeg) if not n)
    while q:
        a=q.popleft()
        for b in nxt[a]:
            depth[b]=max(depth[b],depth[a]+1)
            indeg[b]-=1
            if not indeg[b]:
                q.append(b)
    return {k:depth[i] for k,i in comp.items()}


def ancestors(graph, focus):
    incoming=defaultdict(list)
    for e in graph["edges"]:
        if e["proof_path"]:
            incoming[e["to"]].append(e["from"])
    seen,queue={focus},[focus]
    while queue:
        for p in incoming[queue.pop()]:
            if p not in seen:
                seen.add(p)
                queue.append(p)
    return seen


def views(graph):
    ids={n["id"] for n in graph["nodes"]}
    overview=[v for v in OVERVIEW_IDS if v in ids]
    focus=REPRESENTATIVE["ancestry"] if REPRESENTATIVE["ancestry"] in ids else (overview or sorted(ids))[0]
    bridges={v for v in REPRESENTATIVE["bridges"] if v in ids}
    # One documented target per obligation keeps the static bridge view legible.
    for oid in list(bridges):
        obs=next(o for o in graph["obligations"] if o["id"]==oid)
        chosen=next((k for k in obs["dependent_claim_ids"] if k in ("IK-CLM-0011","IK-CLM-0203","IK-CLM-0416","IK-CLM-0014")),obs["dependent_claim_ids"][0])
        bridges.add(chosen.replace("-CLM-","-NODE-"))
    return {"overview":overview, "all":sorted(ids), "ancestry":sorted(ancestors(graph,focus)), "bridges":sorted(bridges)},focus


def edge_style(edge):
    if edge["proof_path"]:
        return "support"
    return {"proposed-bridge":"bridge","contradicts":"counter","checked-by":"record"}.get(edge["kind"],"reference")


def glyph(kind):
    return {"primitive":"diamond","definition":"square","assumption":"triangle","theorem":"ring",
            "finite check":"check","empirical claim":"bars","interpretation":"open","obligation":"gap"}.get(kind,"square")


def glyph_paths(kind):
    return {
        "diamond":[[(0,6),(6,0),(12,6),(6,12),(0,6)]],
        "square":[[(1,1),(11,1),(11,11),(1,11),(1,1)]],
        "triangle":[[(6,0),(12,11),(0,11),(6,0)]],
        "ring":[[(6,0),(10,2),(12,6),(10,10),(6,12),(2,10),(0,6),(2,2),(6,0)],[(3,6),(5,8),(9,4)]],
        "check":[[(1,1),(11,1),(11,11),(1,11),(1,1)],[(3,6),(5,8),(9,4)]],
        "bars":[[(1,11),(1,7)],[(6,11),(6,3)],[(11,11),(11,0)]],
        "open":[[(4,0),(0,6),(4,12)],[(8,0),(12,6),(8,12)]],
        "gap":[[(2,0),(0,0),(0,12),(3,12)],[(9,0),(12,0),(12,12),(10,12)],[(6,2),(6,7)],[(6,10),(6,11)]],
    }[kind]


def build_cards(graph):
    claims={c["claim_id"]:c for c in graph["claims"]}
    terms={t["term_id"]:t for t in graph["terms"]}
    cards={}
    for n in graph["nodes"]:
        c=claims.get(n.get("claim_id"))
        typ=n["kind"]
        status=n["status"]
        lines=wrap(n["title"],W-30,17,True,cap=3)
        ids=[]
        if c:
            ids.append(c["claim_id"])
            ids.extend(wrap("DAG  "+(" · ".join(c["existing_dag_ids"]) if c["existing_dag_ids"] else "no exact reference"),W-30,11,mono=True))
            ids.append(n["id"])
            custody=c.get("canonical_package_custody")
            if custody:
                ids.extend(wrap("Custody  "+(", ".join(custody) if isinstance(custody,list) else custody),W-30,11,mono=True))
            counts=defaultdict(int)
            for t in c.get("term_ids",[]):
                counts[terms[t]["standing"]]+=1
            details=["Terms  "+(" · ".join(f"{counts[t]} {t}" for t in ("chosen","owed","forced") if counts[t]) or "unspecified")]
            for tid in c.get("term_ids",[]):
                if terms[tid]["standing"]=="owed":
                    details.extend(wrap("Owed · "+terms[tid]["term"],W-30,12))
            if c["gap_ids"]:
                details.append(f'{len(c["gap_ids"])} open obligation'+("s" if len(c["gap_ids"])>1 else ""))
            elif c.get("gap_notes"):
                details.append("Scope extension unresolved")
        else:
            ids=wrap(n["id"],W-30,11,mono=True)
            details=[]
        h=45+len(lines)*21+len(details)*15+len(ids)*14+12
        terms_in_scope=[] if not c else [terms[t]["standing"]+" · "+terms[t]["term"] for t in c.get("term_ids",[])]
        cards[n["id"]]={"title":lines,"ids":ids,"summary":details,"terms":terms_in_scope,"status":status,"kind":typ,"glyph":glyph(typ),"band":int(n["band"]),
                         "ink":PALETTE.get(status,QUIET),"height":h,"claim":bool(c),"full":n["title"]}
    return cards


def layout(ids,cards,ranks,bands):
    buckets=defaultdict(list)
    for k in sorted(ids):
        buckets[cards[k]["band"],ranks[k]].append(k)
    maxrank=max((ranks[k] for k in ids),default=0)
    y=TOP
    positions, levels = {}, []
    for b,label in enumerate(bands):
        cols={d:buckets[b,d] for d in range(maxrank+1)}
        if not any(cols.values()):
            continue
        band_h=max(sum(cards[k]["height"]+18 for k in v) for v in cols.values())+30
        levels.append((b,label,y,band_h))
        for d,v in cols.items():
            at=y+15
            for k in v:
                positions[k]=(LEFT+d*(W+GAP),at)
                at+=cards[k]["height"]+18
        y+=band_h
    return positions,levels,LEFT+(maxrank+1)*W+maxrank*GAP+PADDING,y+30,maxrank


def connection(a,b,ha,hb,same=False):
    x,y=a; u,v=b
    if same:
        s=(x+W-15,y); t=(x+W,y+17)
        return (s,(x+W+37,y-34),(x+W+38,y+19),t)
    if u>x:
        s,t=(x+W,y+ha/2),(u,v+hb/2)
        off=max(18,(t[0]-s[0])*.45)
        return (s,(s[0]+off,s[1]),(t[0]-off,t[1]),t)
    if u<x:
        s,t=(x,y+ha/2),(u+W,v+hb/2)
        off=max(18,(s[0]-t[0])*.45)
        return (s,(s[0]-off,s[1]),(t[0]+off,t[1]),t)
    s,t=(x+W,y+ha*.65),(u+W,v+hb*.35)
    return (s,(s[0]+38,s[1]),(t[0]+38,t[1]),t)


class Draw:
    """The same measured geometry and text lines drive SVG and PNG."""
    def __init__(self,width=0,height=0,raster=False):
        from PIL import Image, ImageDraw
        self.parts=[]
        self.im=Image.new("RGB",(width,height),BG) if raster else None
        self.pic=ImageDraw.Draw(self.im) if self.im else None
        self.offset=(0,0)

    def at(self,x,y):
        return (round(x+self.offset[0]),round(y+self.offset[1]))

    def rect(self,x,y,w,h,fill,stroke=None,rx=0):
        self.parts.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="{fill}" stroke="{stroke or "none"}"/>')
        if self.pic:
            self.pic.rounded_rectangle((self.at(x,y),self.at(x+w,y+h)),radius=rx,fill=fill,outline=stroke,width=1)

    def text(self,x,y,s,size,fill=INK,bold=False,mono=False,serif=False):
        family="Georgia,serif" if serif else "Consolas,monospace" if mono else "Segoe UI,Arial,sans-serif"
        self.parts.append(f'<text x="{x}" y="{y}" fill="{fill}" font-size="{size}" font-family="{family}" font-weight="{650 if bold else 400}">{escape(str(s))}</text>')
        if self.pic:
            self.pic.text(self.at(x,y),s,font=font(size,bold,mono,serif),fill=fill,anchor="ls")

    def line(self,points,color,width=1):
        self.parts.append(f'<polyline points="{" ".join(f"{x},{y}" for x,y in points)}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round"/>')
        if self.pic:
            self.pic.line([self.at(x,y) for x,y in points],fill=color,width=max(1,round(width)),joint="curve")

    def path(self,curve,style,edge):
        color,dash,width=LINE[style]
        coords=" ".join(f"{p[0]:.1f},{p[1]:.1f}" for p in curve[1:])
        path=f"M {curve[0][0]:.1f},{curve[0][1]:.1f} C "+coords
        extra=f' stroke-dasharray="{" ".join(map(str,dash))}"' if dash else ""
        self.parts.append(f'<path data-edge="{edge["id"]}" data-kind="{edge["kind"]}" d="{path}" fill="none" stroke="{color}" stroke-width="{width}"{extra} marker-end="url(#ar-{style})"><title>{escape(edge["kind"]+" · "+edge["explanation"])}</title></path>')
        if not self.pic:
            return
        a,b,c,d=curve
        steps=max(14,int((math.dist(a,b)+math.dist(b,c)+math.dist(c,d))/3))
        old=a
        distance=0
        for i in range(1,steps+1):
            t=i/steps; u=1-t
            new=tuple((u**3)*a[j]+3*u*u*t*b[j]+3*u*t*t*c[j]+t**3*d[j] for j in (0,1))
            if not dash or (distance%sum(dash))<dash[0]:
                self.pic.line((self.at(*old),self.at(*new)),fill=color,width=max(1,round(width)))
            distance+=math.dist(old,new); old=new
        theta=math.atan2(d[1]-c[1],d[0]-c[0]); length=7
        self.pic.polygon([self.at(*d)]+[self.at(d[0]-length*math.cos(theta+v),d[1]-length*math.sin(theta+v)) for v in (-.45,.45)],fill=color)


def card(draw,c):
    h=c["height"]
    color=c["ink"]
    draw.rect(0,0,W,h,"#fffefa",RULE,8)
    if c["terms"]:
        draw.parts.append("<desc>"+escape("Terms. "+" · ".join(c["terms"]))+"</desc>")
    draw.line([(1,12),(1,h-12)],color,3)
    for points in glyph_paths(c["glyph"]):
        draw.line([(x+15,y+15) for x,y in points],color,1.6)
    draw.text(35,25,c["status"].replace("_"," "),11,color,True)
    draw.text(130,25,c["kind"],11,QUIET)
    y=48
    for s in c["title"]:
        draw.text(15,y,s,17,INK,True)
        y+=21
    for s in c["summary"]:
        draw.text(15,y-1,s,12,color)
        y+=15
    draw.line([(15,y-8),(W-15,y-8)],RULE)
    for s in c["ids"]:
        draw.text(15,y+6,s,11,QUIET,mono=True)
        y+=14


def markers():
    return '<defs>'+''.join(f'<marker id="ar-{k}" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="6" markerHeight="6" orient="auto" markerUnits="strokeWidth"><path d="M0,0 L8,4 L0,8 Z" fill="{v[0]}"/></marker>' for k,v in LINE.items())+'</defs>'


def static(graph,cards,ranks,ids,mode,sha,raster=False):
    positions,bands,width,height,maxrank=layout(ids,cards,ranks,graph["bands"])
    edges=[e for e in graph["edges"] if e["from"] in positions and e["to"] in positions]
    meta={"graph_sha256":sha,"view":mode,"node_ids":list(positions),"edge_ids":[e["id"] for e in edges],"depth_rule":"longest supported dependency path on the proof-edge SCC condensation"}
    d=Draw(width,height,raster)
    d.parts.extend([f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}" role="img" aria-labelledby="title desc">',
                    '<title id="title">Institutional knowledge transfer</title>',
                    '<desc id="desc">Columns show supported dependency depth. Rows identify construction. Every line joins a recorded pair of nodes.</desc>',
                    '<metadata id="render-metadata">'+escape(dumps(meta))+'</metadata>',markers()])
    d.rect(0,0,width,height,BG)
    titles={"overview":"Institutional knowledge transfer","all":"Complete map of institutional knowledge transfer",
            "ancestry":"Why three symbols require two fixed bits","bridges":"Open bridges in communication and teaching"}
    d.text(24,43,titles[mode],30,serif=True)
    d.text(25,70,"Horizontal position counts supported prerequisites. Rows identify the kind of construction.",15,QUIET)
    for dep in range(maxrank+1):
        x=LEFT+dep*(W+GAP)
        d.text(x,104,"DEPTH "+str(dep),12,QUIET,True,True)
        d.line([(x,109),(x+W,109)],RULE)
    for b,label,y,h in bands:
        d.rect(0,y,width,h,("#ecefe7" if b%2==0 else BG))
        d.line([(0,y),(width,y)],RULE)
        for i,t in enumerate(wrap(label,128,15,True)):
            d.text(18,y+32+18*i,t,15,QUIET,True)
    for e in edges:
        u,v=e["from"],e["to"]
        d.path(connection(positions[u],positions[v],cards[u]["height"],cards[v]["height"],u==v),edge_style(e),e)
    for k,(x,y) in positions.items():
        c=cards[k]
        d.parts.append(f'<g data-node="{k}" data-depth="{ranks[k]}" data-band="{c["band"]}" data-x="{x}" data-y="{y}" data-width="{W}" data-height="{c["height"]}" transform="translate({x},{y})"><title>{escape(c["full"])}</title>')
        d.offset=x,y
        card(d,c)
        d.parts.append("</g>")
    d.offset=0,0
    d.text(22,height-9,f'{len(positions)} nodes · {len(edges)} links · {mode} view',11,QUIET,mono=True)
    d.parts.append("</svg>")
    return "\n".join(d.parts),d.im,meta


def render(graph_path,directory):
    from PIL import PngImagePlugin
    raw=graph_path.read_bytes()
    sha=hashlib.sha256(raw).hexdigest()
    graph=json.loads(raw)
    directory.mkdir(parents=True,exist_ok=True)
    cards=build_cards(graph)
    ranks=supported_ranks(graph)
    groups,focus=views(graph)
    for key,ids in groups.items():
        svg,img,meta=static(graph,cards,ranks,ids,key,sha,raster=key=="overview")
        stem="map" if key=="overview" else key
        (directory/f"{stem}.svg").write_text(svg,encoding="utf-8",newline="\n")
        if img:
            info=PngImagePlugin.PngInfo()
            info.add_text("svg_sha256",hashlib.sha256(svg.encode("utf-8")).hexdigest())
            for field in ("graph_sha256","view","node_ids","edge_ids","depth_rule"):
                val=meta[field]
                info.add_text(field,val if isinstance(val,str) else dumps(val))
            img.save(directory/"map.png",pnginfo=info,optimize=True)
    prepared={}
    for k,c in cards.items():
        draw=Draw()
        card(draw,c)
        prepared[k]={"html":"".join(draw.parts),"height":c["height"],"band":c["band"]}
    config={"graph_sha256":sha,"overview":groups["overview"],"default_ancestry":focus,"bridges":groups["bridges"],
            "ranks":ranks,"cards":prepared,"markers":markers(),"width":W,"gap":GAP,"left":LEFT,"top":TOP}
    template_root=OUT/"visualization"
    template=(template_root/"viewer.html.in").read_text(encoding="utf-8")
    html=template.replace("/* {{CSS}} */",(template_root/"viewer.css").read_text(encoding="utf-8"))
    html=html.replace("/* {{JS}} */",(template_root/"viewer.js").read_text(encoding="utf-8"))
    html=html.replace("{{GRAPH}}",json_script(graph)).replace("{{CONFIG}}",json_script(config))
    (directory/"map.html").write_text(html,encoding="utf-8",newline="\n")
    print(dumps({"sha256":sha,"nodes":len(cards),"edges":len(graph["edges"]),"views":{k:len(v) for k,v in groups.items()}}))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph",type=Path,default=OUT/"knowledge_graph.json")
    parser.add_argument("--output",type=Path,default=OUT/"visualization")
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--check",action="store_true",help="Check the six exports against the graph without depending on fonts or Pillow.")
    mode.add_argument("--check-bytes",action="store_true",help="Rebuild and byte-compare all exports using the reference rendering environment.")
    args=parser.parse_args()
    if args.check:
        from validate import Page, parse, rendered_views
        raw=args.graph.read_bytes()
        graph=parse(raw)
        config=parse(Page((args.output/"map.html").read_text("utf-8")).scripts["map-config"])
        groups,focus=views(graph)
        if (config["overview"],config["bridges"],config["default_ancestry"]) != (groups["overview"],groups["bridges"],focus):
            raise SystemExit("Export selects different graph views")
        display=rendered_views(graph,args.output,hashlib.sha256(raw).hexdigest())
        print("PASS structural check of six exports:",dumps(display["views"]))
    elif args.check_bytes:
        require_reference_renderer()
        with TemporaryDirectory(prefix="institution-map-replay-") as tmp:
            dest=Path(tmp)
            render(args.graph,dest)
            exports={"map.html","map.svg","map.png","all.svg","ancestry.svg","bridges.svg"}
            if {p.name for p in dest.iterdir()} != exports:
                raise SystemExit("Regeneration did not produce all six reference exports")
            for path in sorted(dest.iterdir()):
                if path.read_bytes()!=(args.output/path.name).read_bytes():
                    raise SystemExit("Render differs: "+path.name)
        print("All six offline exports match the rendered graph.")
    else:
        render(args.graph,args.output)
