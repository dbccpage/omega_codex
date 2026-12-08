// Run the offline explorer in a local Chromium browser. No HTTP server is required.
const fs = require("node:fs");
const path = require("node:path");
const { pathToFileURL } = require("node:url");
const { createHash } = require("node:crypto");
const { isDeepStrictEqual } = require("node:util");
const { chromium } = require("playwright");

function check(ok,label) {
  if (!ok) throw new Error(label);
}

async function run() {
  const dir=__dirname;
  const raw=fs.readFileSync(path.join(dir,"../knowledge_graph.json"));
  const g=JSON.parse(raw.toString("utf8"));
  const hash=createHash("sha256").update(raw).digest("hex");
  const windowsEdge="C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe";
  const executablePath=process.env.IK_CHROMIUM_PATH || (fs.existsSync(windowsEdge)?windowsEdge:undefined);
  const browser=await chromium.launch({executablePath,headless:true});
  const htmlHash=createHash("sha256").update(fs.readFileSync(path.join(dir,"map.html"))).digest("hex");
  const receipt={graph_sha256:hash,html_sha256:htmlHash,engine:browser.version(),network_requests:[],tested_filters:{},view_counts:{},page_errors:[]};
  try {
    const page=await browser.newPage({viewport:{width:1440,height:1000}});
    page.on("pageerror",e=>receipt.page_errors.push(String(e)));
    page.on("request",r=>{if(/^https?:/i.test(r.url())) receipt.network_requests.push(r.url());});
    await page.goto(pathToFileURL(path.join(dir,"map.html")).href);
    const embedded=await page.evaluate(()=>JSON.parse(document.getElementById("graph-data").textContent));
    check(isDeepStrictEqual(embedded,g),"The HTML embeds a different graph");
    const ids=async()=>page.locator("#network [data-node]").evaluateAll(els=>els.map(v=>v.getAttribute("data-node")).sort());
    const edges=async()=>page.locator("#network [data-edge]").evaluateAll(els=>els.map(v=>v.getAttribute("data-edge")).sort());
    const compare=async(label,expected)=>{
      const actual=await ids();
      check(isDeepStrictEqual(actual,[...expected].sort()),"Incorrect visible set for "+label);
      const set=new Set(expected);
      const expectedEdges=g.edges.filter(e=>set.has(e.from)&&set.has(e.to)).map(e=>e.id).sort();
      check(isDeepStrictEqual(await edges(),expectedEdges),"Incorrect induced edges for "+label);
      return {nodes:actual.length,edges:expectedEdges.length};
    };
    const cfg=await page.evaluate(()=>JSON.parse(document.getElementById("map-config").textContent));
    receipt.view_counts.overview=await compare("overview",cfg.overview);
    await page.locator(".filter-box summary").click();
    const filter=async(id,value,test)=>{
      await page.locator("#clear").click();
      const el=page.locator("#"+id);
      if(await el.evaluate(n=>n.tagName==="SELECT")) await el.selectOption(value);
      else await el.fill(value);
      const expected=g.claims.filter(test).map(c=>c.new_graph_node_id);
      check(expected.length>0,"filter fixture empty: "+id);
      receipt.tested_filters[id]={value,...(await compare(id,expected))};
    };
    await filter("claim-filter","IK-CLM-0126",c=>c.claim_id==="IK-CLM-0126");
    await page.locator("#network [data-node]").first().focus();
    await page.keyboard.press("Enter");
    const detail=await page.locator("#detail").innerText();
    const selected=g.claims.find(c=>c.claim_id==="IK-CLM-0126");
    check(detail.includes(selected.formal_statement)&&detail.includes(selected.source_statement),"keyboard detail missing claim text");
    receipt.keyboard_selection=selected.claim_id;
    await filter("dag-filter","OWE-8120",c=>c.existing_dag_ids.includes("OWE-8120")||[c.canonical_package_custody].flat().includes("OWE-8120"));
    await filter("paper-filter","LGGR IV",c=>c.paper==="LGGR IV");
    await filter("status-filter","REFUTED",c=>c.status==="REFUTED");
    await filter("participant-filter","5",c=>c.participant_counts.includes(5));
    await filter("obligation-filter","IK-OBL-HUMAN",c=>c.gap_ids.includes("IK-OBL-HUMAN"));
    await page.locator("#clear").click();await page.locator("#search").fill("zzzz-no-matching-graph-node");
    check(await page.locator("#empty").isVisible(),"no-result state is hidden");
    await page.locator("#empty-clear").click();
    await page.locator("[data-view=all]").click();
    receipt.view_counts.all=await compare("all",g.nodes.map(n=>n.id));
    await page.locator("#claim-filter").fill("IK-CLM-0002");
    await page.locator("#network [data-node]").first().click();
    await page.locator("#detail [data-focus=ancestry]").click();
    const seen=new Set(["IK-NODE-0002"]),queue=["IK-NODE-0002"];
    while(queue.length){const k=queue.pop();for(const e of g.edges) if(e.to===k&&e.proof_path&&!seen.has(e.from)){seen.add(e.from);queue.push(e.from);}}
    receipt.view_counts.ancestry=await compare("ancestry",seen);
    await page.locator("#detail [data-focus=bridges]").click();
    const focus=g.claims.find(c=>c.claim_id==="IK-CLM-0002");
    receipt.view_counts.bridges=await compare("bridges",focus.gap_ids.length?[focus.new_graph_node_id,...focus.gap_ids]:cfg.bridges);
    await page.locator("[data-view=overview]").click();await page.locator("#fit").click();
    check(await page.locator("#network").evaluate(el=>el.getBoundingClientRect().width<=document.getElementById("scrollbox").clientWidth),"fit-to-width control");
    await page.setViewportSize({width:390,height:844});
    check(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),"mobile page overflows horizontally");
    receipt.mobile_viewport=[390,844];
    check(!receipt.page_errors.length&&!receipt.network_requests.length,"browser errors or external requests");
    receipt.result="passed";
  } finally {await browser.close();}
  if(process.argv.includes("--record")) fs.writeFileSync(path.join(dir,"browser_receipt.json"),JSON.stringify(receipt,null,2)+"\n");
  console.log(JSON.stringify(receipt));
}

run().catch(e=>{console.error(String(e));process.exitCode=1;});
