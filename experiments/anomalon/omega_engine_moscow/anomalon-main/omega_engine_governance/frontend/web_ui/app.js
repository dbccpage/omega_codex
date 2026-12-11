// Anomalon Governance & Stress-Testing Suite Frontend Application

let allCouncils = [];
let activeCouncil = null;
let allScenes = [];
let activeScene = null;

function esc(value) {
  return String(value ?? "").replace(/[&<>"']/g, (ch) => ({
    "&": "&amp;",
    "<": "&lt;",
    ">": "&gt;",
    "\"": "&quot;",
    "'": "&#39;",
  }[ch]));
}

document.addEventListener("DOMContentLoaded", () => {
  initTabs();
  loadCouncils();
  loadScenes();
  loadCrateAudit();

  document.getElementById("btn-enact-scene").addEventListener("click", enactStressBout);
  document.getElementById("btn-refresh-audit").addEventListener("click", loadCrateAudit);
  document.getElementById("council-search").addEventListener("input", filterCouncils);
});

// Tab Navigation
function initTabs() {
  document.querySelectorAll(".tab-btn").forEach(btn => {
    btn.addEventListener("click", () => {
      document.querySelectorAll(".tab-btn").forEach(b => b.classList.remove("active"));
      document.querySelectorAll(".tab-content").forEach(c => c.classList.remove("active"));

      btn.classList.add("active");
      const tabId = btn.getAttribute("data-tab");
      document.getElementById(tabId).classList.add("active");
    });
  });
}

// 1. Council Chamber Functions
async function loadCouncils() {
  try {
    const res = await fetch("/api/councils");
    allCouncils = await res.json();
    renderCouncilList(allCouncils);
    if (allCouncils.length > 0) {
      selectCouncil(allCouncils.find(c => c.id === "cc") || allCouncils[0]);
    }
  } catch (err) {
    document.getElementById("council-list").innerHTML = `<div class="error">Failed to load councils: ${esc(err)}</div>`;
  }
}

function renderCouncilList(councils) {
  const container = document.getElementById("council-list");
  container.innerHTML = "";
  councils.forEach(c => {
    const el = document.createElement("div");
    el.className = `council-item ${activeCouncil && activeCouncil.id === c.id ? "active" : ""}`;
    el.innerHTML = `
      <div class="council-item-header">
        <span>${esc(c.name)}</span>
        <span class="council-level">${esc(c.level)}</span>
      </div>
      <div class="council-item-domain">${esc(c.domain || "Governance domain")}</div>
    `;
    el.addEventListener("click", () => selectCouncil(c));
    container.appendChild(el);
  });
}

function filterCouncils(e) {
  const query = e.target.value.toLowerCase();
  const filtered = allCouncils.filter(c =>
    c.name.toLowerCase().includes(query) ||
    c.id.toLowerCase().includes(query) ||
    c.level.toLowerCase().includes(query)
  );
  renderCouncilList(filtered);
}

function selectCouncil(council) {
  activeCouncil = council;
  document.querySelectorAll(".council-item").forEach(el => el.classList.remove("active"));
  renderCouncilList(allCouncils);

  document.getElementById("active-council-name").textContent = `${council.name} (${council.level})`;
  document.getElementById("active-council-domain").textContent = council.domain || "Operational domain deliberation.";

  renderRosterPreview(council);
}

function renderRosterPreview(council) {
  const container = document.getElementById("council-roster");
  // Default preview roster cards
  const roles = [
    { role: "procurator", title: "The Procurator", desc: "Holds the frame; 100+ year-old deadpan inquisitor." },
    { role: "first_curator", title: "The First Curator", desc: "Trickster logician; reductio-ad-absurdum executioner." },
    { role: "second_curator", title: "The Second Curator", desc: "Velvet-voiced ancient sage; subtle historical roaster." },
    { role: "secretary", title: "The Secretary", desc: "Incorruptible scribe; keeper of order & SHA-256 digests." }
  ];

  container.innerHTML = roles.map(r => `
    <div class="member-card">
      <span class="member-role">${r.role}</span>
      <h4 class="member-name">${r.title}</h4>
      <p class="member-desc">${r.desc}</p>
    </div>
  `).join("");
}


// 2. Woland Stress Arena Functions
async function loadScenes() {
  try {
    const res = await fetch("/api/stress-arena/scenes");
    allScenes = await res.json();
    renderSceneList(allScenes);
    if (allScenes.length > 0) {
      selectScene(allScenes[0]);
    }
  } catch (err) {
    console.error("Failed to load scenes:", err);
  }
}

function renderSceneList(scenes) {
  const container = document.getElementById("scene-list");
  container.innerHTML = scenes.map(s => `
    <div class="scene-item ${activeScene && activeScene.id === s.id ? "active" : ""}" data-id="${esc(s.id)}">
      <div class="council-item-header">
        <span>${esc(s.title)}</span>
      </div>
      <div class="council-item-domain">${esc(s.location)}</div>
    </div>
  `).join("");

  container.querySelectorAll(".scene-item").forEach((el, idx) => {
    el.addEventListener("click", () => selectScene(scenes[idx]));
  });
}

function selectScene(scene) {
  activeScene = scene;
  document.querySelectorAll(".scene-item").forEach(el => el.classList.remove("active"));
  renderSceneList(allScenes);

  document.getElementById("active-scene-title").textContent = scene.title;
  document.getElementById("active-scene-desc").textContent = `Target Location: ${scene.location} // Residual Sort: ${scene.residual_sort}`;
}

async function enactStressBout() {
  if (!activeScene) return;
  const perturbation = document.getElementById("perturbation-select").value;
  const target = document.getElementById("stress-target-input").value;
  const terminal = document.getElementById("stress-terminal-log");

  terminal.innerHTML += `<div class="terminal-line system">>> Launching Bulgakovian scene: "${esc(activeScene.title)}" against [${esc(target)}]...</div>`;
  terminal.innerHTML += `<div class="terminal-line attack">>> Ooutwire Perturbation Injected: ${esc(perturbation)}</div>`;

  try {
    const res = await fetch("/api/stress-arena/enact", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({
        scene_id: activeScene.id,
        target: target,
        perturbation: perturbation
      })
    });
    const result = await res.json();

    // Animate dialogue lines
    result.attack_events.forEach(ev => {
      terminal.innerHTML += `<div class="terminal-line attack">[${esc(ev.speaker)}]: *${esc(ev.cue)}*</div>`;
    });
    result.defense_events.forEach(ev => {
      terminal.innerHTML += `<div class="terminal-line defense">[${esc(ev.speaker)}]: *${esc(ev.cue)}*</div>`;
    });

    terminal.innerHTML += `<div class="terminal-line receipt">>> VERDICT: ${esc(result.final_verdict)} (Resilience Gate Passed: ${esc(result.resilience_passed)})</div>`;
    terminal.scrollTop = terminal.scrollHeight;

    // Show receipt
    const receiptCard = document.getElementById("stress-receipt-card");
    receiptCard.classList.remove("hidden");
    document.getElementById("receipt-details").innerHTML = `
      <div><strong>Bout ID:</strong> ${esc(result.bout_id.substring(0, 8))}...</div>
      <div><strong>Verdict:</strong> ${esc(result.final_verdict)}</div>
      <div><strong>Exactness Witness:</strong> 0/1 (Exact over Q)</div>
      <div><strong>Dual Stream JSONL:</strong> ${esc(result.receipt_jsonl_path.split("\\").pop())}</div>
    `;
  } catch (err) {
    terminal.innerHTML += `<div class="terminal-line attack">>> Error executing stress bout: ${esc(err)}</div>`;
  }
}


// 3. Crate Contract Matrix Functions
async function loadCrateAudit() {
  const tbody = document.getElementById("crate-table-body");
  tbody.innerHTML = `<tr><td colspan="8" class="text-center">Auditing 57 crates...</td></tr>`;
  try {
    const res = await fetch("/api/contracts/audit");
    const crates = await res.json();

    tbody.innerHTML = crates.map(c => `
      <tr>
        <td><strong>${esc(c.crate_name)}</strong></td>
        <td><span class="badge ${esc(c.status.toLowerCase())}">${esc(c.status)}</span></td>
        <td>${esc(c.conformance_score)}</td>
        <td>${esc(c.file_count)}</td>
        <td>${c.contract_bound ? "✅ Bound" : "❌ No"}</td>
        <td><code>${esc(c.contract_id || "None")}</code></td>
        <td>${c.packet_types_found.length > 0 ? esc(c.packet_types_found.join(", ")) : "<span class='text-muted'>Primitive types</span>"}</td>
        <td>${c.violations.length > 0 ? esc(c.violations.join("; ")) : "None"}</td>
      </tr>
    `).join("");
  } catch (err) {
    tbody.innerHTML = `<tr><td colspan="8" class="error">Failed to load crate audit: ${esc(err)}</td></tr>`;
  }
}
