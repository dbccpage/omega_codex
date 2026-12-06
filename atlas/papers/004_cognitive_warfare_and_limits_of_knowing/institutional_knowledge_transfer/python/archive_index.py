"""A searchable offline reader for every historical source span, including unpromoted rows."""
import html
import json
import os
from corpus import OUT, ROOT
from editions import edition_path

def make():
    g=json.loads((OUT/"knowledge_graph.json").read_text("utf-8"))
    declarations=json.loads((OUT/'audit/lggr/declarations.json').read_text('utf-8'))
    investigated={c['claim_id']:c for c in g['claims']}
    root_href = os.path.relpath(ROOT, OUT / "audit").replace(os.sep, "/")
    parts=[]
    for r in g["archive_inventory"]:
        esc=html.escape
        label=esc(r["archived_claim_id"]); text=esc(r["source_statement"])
        scoped=r.get("investigation_claim") or "Historical source row"
        lean=[]
        for symbol in r['qualified_lean_source_matches']:
            d=declarations[r['paper']][symbol]
            lean.append('<li><code>'+esc(symbol)+'</code><pre>'+esc(d['signature_source'])+'</pre><a href="'+root_href+'/'+esc(edition_path(d['path']).as_posix(),quote=True)+'">'+esc(d['path'])+' · line '+str(d['line'])+'</a></li>')
        audited=investigated.get(r.get('investigation_claim'))
        precise='<p><b>Audited proposition.</b> '+esc(audited['formal_statement'])+'</p>' if audited else '<p>The source scope and exact matched types are shown below. An assertion about the whole passage requires the terms of that passage.</p>'
        terms=''.join('<p><b>'+esc(k)+'</b> '+esc(str(v))+'</p>' for k,v in r['source_fields'].items() if any(w in k.lower() for w in ('scope','hypoth','assum','condition','boundary','obligation')))
        parts.append(f'<details data-paper="{esc(r["paper"])}"><summary><code>{label}</code> · {text[:180]}</summary>'
          +f'<p><b>{esc(r["paper"])} · {esc(str(scoped))}</b> · {esc(r["row_classification"].replace("_"," "))}</p>'
          +f'<blockquote>{text}</blockquote>'+precise+terms+f'<p>{esc(r["disposition"])}</p>'
          +f'<p>Source status: {esc(str(r["source_status"]))} · historical DAG standing: {esc(r["historical_subdag_status"])} · package custody: {esc(r["canonical_package_custody"])}</p>'
          +f'<a href="{root_href}/{esc(edition_path(r["path"]).as_posix(),quote=True)}">{esc(r["path"])} · line {r["line"]}</a>'
          +('<ul>'+''.join(lean)+'</ul>' if lean else '')+'<pre>'+esc(r["source_span"])+'</pre></details>')
    return """<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>LGGR source index</title>
<style>body{font:16px/1.55 system-ui,sans-serif;max-width:65rem;padding:2rem;margin:auto;color:#22363e;background:#fafbf8}h1{font:normal 2.4rem Georgia,serif}a{color:#005d56;overflow-wrap:anywhere}input{font:inherit;padding:.55rem;width:min(30rem,85vw)}summary{padding:.55rem;cursor:pointer}details{border-bottom:1px solid #b8cac8}blockquote,pre{margin:1rem 0;padding:1rem;border-left:3px solid #578681;white-space:pre-wrap;overflow-wrap:anywhere}code{font:0.86em ui-monospace,monospace}details[open]{padding-bottom:1rem}</style>
<a href="../visualization/map.html">Investigation map</a><h1>LGGR source index</h1><p>Every registered source span from papers I–VIII appears here. The source status belongs to its edition. A matched declaration name identifies a passage for inspection. The investigation claim, when present, gives the audited mathematical scope.</p>
<label>Find a source ID, paper, concept or declaration<br><input id="query" type="search"></label> <output id="count" aria-live="polite"></output><main>"""+"".join(parts)+"""</main><script>
const input=document.querySelector('input'),rows=[...document.querySelectorAll('details')];function filter(){const term=input.value.trim().toLowerCase();let n=0;for(const row of rows){row.hidden=!row.textContent.toLowerCase().includes(term);if(!row.hidden)n++;}document.querySelector('output').value=n+' of '+rows.length+' source spans';}input.addEventListener('input',filter);filter()</script></html>"""
if __name__=="__main__":
    (OUT/"audit/archive_index.html").write_text(make(),encoding="utf-8",newline="\n")
