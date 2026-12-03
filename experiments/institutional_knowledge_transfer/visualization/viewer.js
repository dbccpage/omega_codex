(() => {
  "use strict";
  const $ = id => document.getElementById(id);
  const graph = JSON.parse($("graph-data").textContent);
  const cfg = JSON.parse($("map-config").textContent);
  const nodes = new Map(graph.nodes.map(n => [n.id,n]));
  const claims = new Map(graph.claims.map(c => [c.new_graph_node_id,c]));
  const terms = new Map(graph.terms.map(t => [t.term_id,t]));
  const obligations = new Map(graph.obligations.map(o => [o.id,o]));
  const receipts = new Map(graph.receipts.map(r => [r.id,r]));
  const bands = graph.bands;
  const incoming = new Map(), outgoing = new Map();
  for (const n of graph.nodes) { incoming.set(n.id,[]); outgoing.set(n.id,[]); }
  for (const e of graph.edges) { incoming.get(e.to).push(e); outgoing.get(e.from).push(e); }
  const ns = "http://www.w3.org/2000/svg";
  const esc = s => String(s == null ? "" : s).replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/"/g,"&quot;").replace(/'/g,"&#39;");
  const list = v => Array.isArray(v) ? v : v ? [v] : [];
  const termLabel = t => typeof t === "string" ? t : t.text || t.label || JSON.stringify(t);
  const countText = (n,s) => n + " " + s + (n === 1 ? "" : "s");
  const option = (el,val,label) => el.appendChild(new Option(label || String(val),val));
  function addOptions(id,values) { for (const v of values) option($(id),v); }
  const paperNames = [...new Set(graph.claims.map(c=>c.paper))].sort();
  const dagIds = [...new Set(graph.claims.flatMap(c=>[...c.existing_dag_ids,...list(c.canonical_package_custody)]))].sort();
  addOptions("paper-filter",paperNames); addOptions("status-filter",[...new Set(graph.claims.map(c=>c.status))].sort());
  addOptions("participant-filter",[...new Set(graph.claims.flatMap(c=>c.participant_counts))].sort((a,b)=>a-b));
  for (const o of graph.obligations) option($("obligation-filter"),o.id,o.id+" · "+nodes.get(o.id).title);
  for (const c of graph.claims) option($("claim-list"),c.claim_id);
  for (const id of dagIds) option($("dag-list"),id);
  $("stats").textContent=countText(graph.claims.length,"claim")+" · "+countText(graph.nodes.length,"node")+" · "+countText(graph.obligations.length,"obligation");
  const fields=["search","claim-filter","dag-filter","paper-filter","status-filter","participant-filter","obligation-filter"];
  const searchText=new Map(graph.nodes.map(n=>[n.id,JSON.stringify([n,claims.get(n.id),terms.get(n.id),obligations.get(n.id),receipts.get(n.id)]).toLowerCase()]));
  let selected=nodes.has("IK-NODE-0001") ? "IK-NODE-0001" : cfg.overview[0];
  let mode="overview", zoom=1, fit=false, geometry=null, visible=[];
  const edgeStyles={support:["#446e61","",1.8],bridge:["#98611f","8 5",2],counter:["#a0474d","6 3 1 3",2.2],record:["#5c7484","2 4",1.5],reference:["#8b948c","2 5",1.2]};
  function styleFor(e) { return e.proof_path ? "support" : ({"proposed-bridge":"bridge","contradicts":"counter","checked-by":"record"}[e.kind] || "reference"); }
  function filtered() {
    const f=Object.fromEntries(fields.map(id=>[id,$(id).value.trim()]));
    const search=f.search.toLowerCase(), cid=f["claim-filter"].toLowerCase(), dag=f["dag-filter"].toLowerCase();
    const limits=Object.entries(f).some(([k,v])=>k!=="search" && v);
    return graph.nodes.filter(n=>{
      const c=claims.get(n.id);
      if ((limits && !c) || (search && !searchText.get(n.id).includes(search))) return false;
      if (!c) return true;
      if (cid && !c.claim_id.toLowerCase().includes(cid)) return false;
      if (dag && ![...c.existing_dag_ids,...list(c.canonical_package_custody)].some(id=>id.toLowerCase().includes(dag))) return false;
      if (f["paper-filter"] && c.paper!==f["paper-filter"]) return false;
      if (f["status-filter"] && c.status!==f["status-filter"]) return false;
      if (f["participant-filter"] && !c.participant_counts.map(String).includes(f["participant-filter"])) return false;
      const o=f["obligation-filter"];
      return !o || (o==="*" ? c.gap_ids.length>0 : o==="none" ? c.gap_ids.length===0 : c.gap_ids.includes(o));
    }).map(n=>n.id);
  }
  function ancestry(k) {
    const seen=new Set([k]), stack=[k];
    while (stack.length) {
      for (const e of incoming.get(stack.pop()) || []) {
        if (e.proof_path && !seen.has(e.from)) { seen.add(e.from); stack.push(e.from); }
      }
    }
    return [...seen];
  }
  function bridgeFocus(k) {
    const c=claims.get(k);
    if (obligations.has(k)) {
      const o=obligations.get(k);
      return [k,...o.dependent_claim_ids.map(id=>id.replace("-CLM-","-NODE-"))];
    }
    if (c && c.gap_ids.length) return [k,...c.gap_ids];
    return cfg.bridges.slice();
  }
  function selectIds() {
    if (fields.some(id=>$(id).value.trim())) return filtered();
    if (mode==="all") return graph.nodes.map(n=>n.id);
    if (mode==="ancestry") return ancestry(selected || cfg.default_ancestry);
    if (mode==="bridges") return bridgeFocus(selected);
    return cfg.overview;
  }
  function arrange(ids) {
    const levels=[],spots=new Map();
    const maxrank=Math.max(0,...ids.map(k=>cfg.ranks[k]));
    let y=68;
    bands.forEach((label,band)=>{
      const cols=Array.from({length:maxrank+1},()=>[]);
      [...ids].sort().forEach(k=>{if (cfg.cards[k].band===band) cols[cfg.ranks[k]].push(k);});
      if (!cols.some(col=>col.length)) return;
      const h=Math.max(...cols.map(col=>col.reduce((a,k)=>a+cfg.cards[k].height+18,0)))+30;
      levels.push({band,label,y,h});
      cols.forEach((col,depth)=>{
        let at=y+15;
        for (const k of col) { spots.set(k,[cfg.left+depth*(cfg.width+cfg.gap),at]); at+=cfg.cards[k].height+18; }
      });
      y+=h;
    });
    return {levels,spots,maxrank,width:cfg.left+(maxrank+1)*cfg.width+maxrank*cfg.gap+24,height:y+16};
  }
  function edgePath(e,layout) {
    const [x,y]=layout.spots.get(e.from), [u,v]=layout.spots.get(e.to);
    const w=cfg.width, ha=cfg.cards[e.from].height, hb=cfg.cards[e.to].height;
    let s,t,a,b;
    if (e.from===e.to) {s=[x+w-15,y];t=[x+w,y+17];a=[x+w+37,y-34];b=[x+w+38,y+19];}
    else if (u>x) {s=[x+w,y+ha/2];t=[u,v+hb/2];const d=Math.max(18,(t[0]-s[0])*.45);a=[s[0]+d,s[1]];b=[t[0]-d,t[1]];}
    else if (u<x) {s=[x,y+ha/2];t=[u+w,v+hb/2];const d=Math.max(18,(s[0]-t[0])*.45);a=[s[0]-d,s[1]];b=[t[0]+d,t[1]];}
    else {s=[x+w,y+ha*.65];t=[u+w,v+hb*.35];a=[s[0]+38,s[1]];b=[t[0]+38,t[1]];}
    return "M "+s.join(",")+" C "+a.join(",")+" "+b.join(",")+" "+t.join(",");
  }
  function setScale() {
    if (!geometry) return;
    const canvas=$("network");
    const factor=fit ? Math.min(1,Math.max(.12,($("scrollbox").clientWidth-3)/geometry.width)) : zoom;
    canvas.style.width=geometry.width*factor+"px";
    canvas.style.height=geometry.height*factor+"px";
    $("fit").textContent=fit ? "Fit width" : "Fit · "+Math.round(factor*100)+"%";
  }
  function paddedLines(label) {
    const words=label.split(" "), out=[];
    let line="";
    for (const word of words) {
      if (line && (line+" "+word).length>16) {out.push(line);line="";}
      line=(line+" "+word).trim();
    }
    if (line) out.push(line);
    return out;
  }
  function updateGraph() {
    visible=selectIds();
    const filters=fields.filter(id=>$(id).value.trim());
    const filteredMode=filters.length>0;
    $("filter-indicator").textContent=filters.length ? "("+filters.length+" active)" : "";
    const names={overview:"Overview",all:"Complete graph",ancestry:"Supported proof ancestry",bridges:"Open bridges"};
    $("view-name").textContent=filteredMode ? "Filtered nodes" : names[mode];
    const notes={overview:"Columns count supported prerequisites. The overview links selected claims; the complete graph retains every source and obligation.",
      all:"Every recorded node and edge is shown. Search or filter to inspect a smaller set.",
      ancestry:"The selected node and its transitive supported prerequisites. Dashed and dotted links add context within this set.",
      bridges:"Open construction and evidence obligations with their recorded dependent claims."};
    $("view-note").textContent=filteredMode ? "Matching nodes retain their original dependency depth. Open a result for its terms and links." : notes[mode];
    document.querySelectorAll("[data-view]").forEach(b=>b.setAttribute("aria-pressed",String(!filteredMode && b.dataset.view===mode)));
    const svg=$("network"), empty=$("empty");
    if (!visible.length) {
      svg.innerHTML="";svg.style.display="none";empty.hidden=false;$("shown").textContent="0 matching nodes";$("visible-index").replaceChildren();return;
    }
    svg.style.display="block";empty.hidden=true;
    geometry=arrange(visible);
    const {spots,levels,maxrank,width,height}=geometry;
    const ids=new Set(visible), es=graph.edges.filter(e=>ids.has(e.from)&&ids.has(e.to));
    const parts=[cfg.markers,'<rect width="'+width+'" height="'+height+'" fill="#f5f4ee"/>'];
    for (let d=0;d<=maxrank;d++) {
      const x=cfg.left+d*(cfg.width+cfg.gap);
      parts.push('<text x="'+x+'" y="48" font-family="Consolas,monospace" font-size="13" fill="#485957">DEPTH '+d+'</text>');
    }
    for (const l of levels) {
      parts.push('<rect x="0" y="'+l.y+'" width="'+width+'" height="'+l.h+'" fill="'+(l.band%2?"#f5f4ee":"#ecefe7")+'" stroke="#d4d8ce"/>');
      paddedLines(l.label).forEach((s,i)=>parts.push('<text x="18" y="'+(l.y+32+18*i)+'" font-family="Segoe UI,Arial,sans-serif" font-size="15" font-weight="600" fill="#485957">'+esc(s)+'</text>'));
    }
    for (const e of es) {
      const style=styleFor(e), [color,dash,sw]=edgeStyles[style];
      parts.push('<path data-edge="'+esc(e.id)+'" data-kind="'+esc(e.kind)+'" d="'+edgePath(e,geometry)+'" fill="none" stroke="'+color+'" stroke-width="'+sw+'" stroke-dasharray="'+dash+'" marker-end="url(#ar-'+style+')"><title>'+esc(e.kind+" · "+e.explanation)+'</title></path>');
    }
    for (const [k,[x,y]] of spots) {
      parts.push('<g tabindex="0" role="button" aria-pressed="'+(k===selected)+'" aria-label="'+esc(nodes.get(k).title+" · "+nodes.get(k).status)+'" data-node="'+esc(k)+'" data-depth="'+cfg.ranks[k]+'" data-band="'+cfg.cards[k].band+'" data-x="'+x+'" data-y="'+y+'" transform="translate('+x+','+y+')">'+cfg.cards[k].html+'</g>');
    }
    svg.setAttribute("viewBox","0 0 "+width+" "+height);svg.innerHTML=parts.join("");
    svg.dataset.nodes=visible.length;svg.dataset.edges=es.length;svg.dataset.view=filteredMode?"filtered":mode;
    $("shown").textContent=countText(visible.length,"node")+" · "+countText(es.length,"link");
    const idx=$("visible-index");idx.replaceChildren();
    for (const k of visible) {
      const btn=document.createElement("button");btn.type="button";btn.dataset.jump=k;
      btn.textContent=(nodes.get(k).claim_id || nodes.get(k).existing_dag_id || k)+" · "+nodes.get(k).title;
      idx.append(btn);
    }
    setScale();
  }
  function sourceLink(loc,label) {
    if (!loc||!loc.path) return "";
    const p=String(loc.path).replace(/\\/g,"/");
    let href;
    if (/^https?:\/\//i.test(p)) href=p;
    else {
      const archive = "atlas/archive/004_cognitive_warfare_and_limits_of_knowing/";
      const moves = [
        ["atlas/sources/cognitive_warfare/", archive],
        ["atlas/archive/100_cognitive_warfare/", archive],
        ["atlas/archive/100_lggr/", "atlas/archive/005_local_green_global_red_lggr/"]
      ];
      const move = moves.find(([prefix]) => p.startsWith(prefix));
      const path = move ? move[1] + p.slice(move[0].length) : p;
      const owed = archive + "lean4_owed_OWE-8032/";
      const location = path.startsWith(owed) ? "dag/derivations/cw_migration/source/lean4_owed_OWE-8032/" + path.slice(owed.length) : path;
      href="../../../"+location.split("/").map(encodeURIComponent).join("/");
    }
    if (loc.line) href+="#L"+Number(loc.line);
    return '<a href="'+esc(href)+'" target="_blank" rel="noopener">'+esc(label||p)+(loc.line?' · line '+Number(loc.line):'')+'</a>';
  }
  const section=(heading,body)=>body?'<h3>'+esc(heading)+'</h3>'+body:"";
  const bullets=items=>items.length?'<ul>'+items.map(v=>"<li>"+v+"</li>").join("")+"</ul>":"";
  const jump=(id,text)=>'<button type="button" class="neighbor" data-jump="'+esc(id)+'">'+esc(text||nodes.get(id)?.title||id)+'</button>';
  function detail(id) {
    const n=nodes.get(id);if (!n) return;
    selected=id;
    const c=claims.get(id), o=obligations.get(id), t=terms.get(id), r=receipts.get(id);
    let html='<div class="mark"><span class="status">'+esc(n.status)+'</span><span class="kind">'+esc(n.kind)+'</span><h2>'+esc(n.title)+'</h2>';
    if (c) html+='<span class="nodeid">'+esc(c.claim_id)+' · '+esc(n.id)+'</span><p class="reftag">'+esc(c.paper)+'</p>';
    else html+='<span class="nodeid">'+esc(id)+'</span>';
    html+='<p class="reftag">Dependency depth '+Number(cfg.ranks[id])+' · '+esc(graph.bands[n.band])+'</p></div>';
    if (c) {
      html+=section("Audited statement","<p>"+esc(c.formal_statement)+"</p>");
      html+=section("Terms",bullets(c.term_ids.map(k=>'<span class="pill-title">'+esc(terms.get(k)?.standing||"supplied")+'</span>'+esc(terms.get(k)?.term||k))));
      html+=section("Source wording","<blockquote>"+esc(c.source_statement)+"</blockquote>"+bullets(c.source_locations.map(x=>sourceLink(x))));
      html+=section("Source and registry IDs","<p>"+esc(c.existing_claim_ids.join(" · ")||"No exact source ID located")+"</p><p>"+esc(c.existing_dag_ids.join(" · ")||"No exact DAG reference")+"</p>"+
        (c.canonical_package_custody?'<p class="reftag">Package custody · '+esc(list(c.canonical_package_custody).join(" · "))+'</p>':""));
      html+=section("Formal declarations",c.lean_declarations.length?bullets(c.lean_declarations.map(d=>sourceLink(d,d.name))):"<p>No exact declaration recorded for this audited proposition.</p>");
      html+=section("Formal objects",bullets((c.formal_objects||[]).map(v=>esc(termLabel(v)))));
      html+=section("Evidence","<p>"+esc(c.audited_standing)+" · "+esc(c.verification_state)+"</p><p>Source standing · "+esc(c.claimed_source_status)+"</p>"+
        bullets(c.receipt_ids.map(key=>{const rr=receipts.get(key);return jump(key,key)+(rr?'<div>'+esc(rr.scope)+'</div>'+rr.files.map(p=>sourceLink({path:p},p.split("/").pop())).join(" · "):"");})));
      html+=section("Scope",bullets((c.scope_limits||[]).map(x=>esc(termLabel(x)))));
      html+=section("Unresolved dependencies",bullets([...c.gap_ids.map(k=>jump(k,k+" · "+nodes.get(k)?.title)),...(c.gap_notes||[]).map(x=>esc(termLabel(x)))]));
      html+=section("Witnesses",bullets((c.counterexample_ids||[]).map(k=>jump(k,k))));
    } else if(o) {
      html+=section("Missing construction or evidence","<p>"+esc(o.missing)+"</p>");
      html+=section("Completion criterion","<p>"+esc(o.completion_criterion)+"</p>")+section("Proposed test","<p>"+esc(o.proposed_test)+"</p>");
      html+=section("Dependent claims",bullets(o.dependent_claim_ids.map(k=>jump(k.replace("-CLM-","-NODE-"),k))));
    } else if(t) {
      html+=section("Term","<p>"+esc(t.term)+"</p>")+section("Standing","<p>"+esc(t.standing)+"</p>");
      html+=section("Holds on",bullets(t.holds_on.map(k=>jump(k.replace("-CLM-","-NODE-"),k))));
    } else if(r) {
      html+=section("Receipt scope","<p>"+esc(r.scope)+"</p>")+section("Evidence files",bullets(r.files.map(p=>sourceLink({path:p}))));
    } else {
      if(n.source) html+=section("Source","<p>"+sourceLink(n.source,n.declaration||n.source.path)+"</p>");
      if(n.existing_dag_id) html+=section("Registry ID","<p>"+esc(n.existing_dag_id)+"</p>");
      if(n.existing_claim_id) html+=section("Source claim ID","<p>"+esc(n.existing_claim_id)+"</p>");
      if(n.receipt_ids) html+=section("Witness receipts",bullets(n.receipt_ids.map(k=>jump(k,k))));
    }
    const relations=[...incoming.get(id),...outgoing.get(id)];
    if(relations.length) html+='<details><summary>Recorded relationships ('+relations.length+')</summary><div class="neighbors">'+relations.map(e=>{
      const adjacent=e.from===id?e.to:e.from;
      return jump(adjacent,e.kind+" · "+nodes.get(adjacent).title)+'<small>'+esc(e.explanation)+'</small>';
    }).join("")+"</div></details>";
    html+='<p><button type="button" class="quick" data-focus="ancestry">Show this ancestry</button> <button type="button" class="quick" data-focus="bridges">Show open bridges</button></p>';
    $("detail").innerHTML=html;
    document.querySelectorAll("#network [data-node]").forEach(el=>el.setAttribute("aria-pressed",String(el.getAttribute("data-node")===id)));
  }
  function clearInputs() {for(const k of fields) $(k).value="";}
  function chooseView(v) {mode=v;clearInputs();if(v==="ancestry"&&!selected) selected=cfg.default_ancestry;fit=false;zoom=.88;updateGraph();$("scrollbox").scrollTo(0,0);}
  function selectNode(id) {if(!nodes.has(id))return;detail(id);}
  $("network").addEventListener("click",ev=>{const n=ev.target.closest("[data-node]");if(n)selectNode(n.getAttribute("data-node"));});
  $("network").addEventListener("keydown",ev=>{if(ev.key==="Enter"||ev.key===" "){const n=ev.target.closest("[data-node]");if(n){ev.preventDefault();selectNode(n.getAttribute("data-node"));}}});
  document.addEventListener("click",ev=>{
    const v=ev.target.closest("button[data-view],button[data-focus]");if(v){chooseView(v.dataset.view||v.dataset.focus);return;}
    const btn=ev.target.closest("button[data-jump]");if(btn){selectNode(btn.dataset.jump);$("detail").scrollTo(0,0);}
  });
  const onFilter=()=>{updateGraph();if(visible.length && !visible.includes(selected)) detail(visible[0]);$("scrollbox").scrollTo(0,0);};
  for(const k of fields) $(k).addEventListener($(k).tagName==="SELECT"?"change":"input",onFilter);
  for(const k of ["clear","empty-clear"]) $(k).addEventListener("click",()=>{clearInputs();updateGraph();});
  $("fit").addEventListener("click",()=>{fit=true;setScale();});
  function scale(factor){if(fit)zoom=Math.min(1,($("scrollbox").clientWidth-3)/geometry.width);fit=false;zoom=Math.max(.15,Math.min(2.4,zoom*factor));setScale();}
  $("minus").addEventListener("click",()=>scale(.8));$("plus").addEventListener("click",()=>scale(1.25));
  window.addEventListener("resize",setScale);
  if(location.hash) {const k=decodeURIComponent(location.hash.slice(1)).replace(/^IK-CLM-/,"IK-NODE-");if(nodes.has(k)){selected=k;mode="ancestry";}}
  zoom=.92;updateGraph();detail(selected);
})();
