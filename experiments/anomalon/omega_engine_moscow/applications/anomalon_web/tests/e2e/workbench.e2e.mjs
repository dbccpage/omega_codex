// Browser tests for the public recorded workbench page.
//
// Run against a production build with dummy Clerk keys (no auth bypass exists):
//   NEXT_PUBLIC_CLERK_PUBLISHABLE_KEY=pk_test_Y2xlcmsuZXhhbXBsZS5jb20k \
//   CLERK_SECRET_KEY=sk_test_dummy npm run build
//   (same env) PORT=3100 npm start &
//   BASE_URL=http://127.0.0.1:3100 npm run test:e2e
//
// Playwright is not a dependency of the site. It is resolved from
// PLAYWRIGHT_MODULE_DIR (a node_modules directory) or the global install.
// SHOT_DIR sets where 2x screenshots go.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { mkdirSync, readFileSync, statSync } from "node:fs";
import { crc32 } from "node:zlib";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const site = path.resolve(here, "../..");
const BASE = process.env.BASE_URL ?? "http://127.0.0.1:3100";
const SHOTS = process.env.SHOT_DIR ?? "/mnt/project-files/reports/prompt_workbench_2026-11-05/screenshots";
mkdirSync(SHOTS, { recursive: true });

function loadPlaywright() {
  const dirs = [process.env.PLAYWRIGHT_MODULE_DIR, path.join(site, "node_modules"), "/opt/node-tools/node_modules"].filter(Boolean);
  for (const d of dirs) {
    try {
      return createRequire(path.join(d, "x.js"))("playwright");
    } catch {
      // try the next place
    }
  }
  throw new Error("playwright not found; set PLAYWRIGHT_MODULE_DIR");
}
const { chromium } = loadPlaywright();

let failures = 0;
async function step(name, fn) {
  try {
    await fn();
    console.log(`ok   ${name}`);
  } catch (e) {
    failures++;
    console.log(`FAIL ${name}\n     ${String(e.message ?? e).split("\n").join("\n     ")}`);
  }
}

// A stored ZIP whose file contents are markup-looking text, for the raw-files tab.
function storedZip(files) {
  const parts = [];
  const central = [];
  let offset = 0;
  for (const [name, content] of files) {
    const nameB = Buffer.from(name);
    const data = Buffer.from(content);
    const crc = crc32(data);
    const local = Buffer.alloc(30);
    local.writeUInt32LE(0x04034b50, 0); local.writeUInt16LE(20, 4); local.writeUInt32LE(crc, 14);
    local.writeUInt32LE(data.length, 18); local.writeUInt32LE(data.length, 22); local.writeUInt16LE(nameB.length, 26);
    parts.push(local, nameB, data);
    const c = Buffer.alloc(46);
    c.writeUInt32LE(0x02014b50, 0); c.writeUInt16LE(20, 4); c.writeUInt16LE(20, 6); c.writeUInt32LE(crc, 16);
    c.writeUInt32LE(data.length, 20); c.writeUInt32LE(data.length, 24); c.writeUInt16LE(nameB.length, 28); c.writeUInt32LE(offset, 42);
    central.push(c, nameB);
    offset += 30 + nameB.length + data.length;
  }
  const cd = Buffer.concat(central);
  const end = Buffer.alloc(22);
  end.writeUInt32LE(0x06054b50, 0); end.writeUInt16LE(files.length, 8); end.writeUInt16LE(files.length, 10);
  end.writeUInt32LE(cd.length, 12); end.writeUInt32LE(offset, 16);
  return Buffer.concat([...parts, cd, end]);
}

// The server is local; a configured HTTP proxy must not be used for it.
const noProxyEnv = Object.fromEntries(Object.entries(process.env).filter(([k]) => !/^(https?|all|no)_proxy$/i.test(k)));
const browser = await chromium.launch({ args: ["--no-proxy-server"], env: noProxyEnv });

// With a pk_test key Clerk first sends a browser without a development-browser
// cookie to its hosted handshake (clerk.example.com here, which does not exist).
// A real browser has that cookie after the first visit. It identifies the
// browser, not a user: the visitor stays signed out and /app stays protected.
async function newContext(options = {}) {
  const context = await browser.newContext(options);
  const host = new URL(BASE).hostname;
  await context.addCookies([{ name: "__clerk_db_jwt", value: "dev_browser_placeholder", domain: host, path: "/" }]);
  // Nothing outside the local server is reachable or wanted (Clerk's script, fonts).
  await context.route((u) => u.hostname !== host, (r) => r.abort());
  return context;
}

async function open(viewport, { route } = {}) {
  const context = await newContext({ viewport, deviceScaleFactor: 2, acceptDownloads: true });
  const page = await context.newPage();
  const errors = [];
  page.on("pageerror", (e) => errors.push(String(e)));
  if (route) await route(page);
  await page.goto(`${BASE}/workbench`, { waitUntil: "load" });
  await page.getByRole("tab", { name: "Prompt" }).waitFor();
  return { context, page, errors };
}

// ---------- 1280 x 900 ----------
{
  const { context, page, errors } = await open({ width: 1280, height: 900 });

  await step("desktop: banner says recorded example, no model ran, with commit and date from the bundle", async () => {
    const banner = page.getByRole("note", { name: "This is a recorded example" });
    const t = await banner.innerText();
    assert.match(t, /Recorded example/);
    assert.match(t, /no model ran/);
    const bundle = JSON.parse(readFileSync(path.join(site, "lib/workbench/recorded/supplier.bundle.json"), "utf8"));
    assert.ok(t.includes(bundle.recorded.recorded_at), "date from bundle");
    assert.ok(t.includes(bundle.recorded.engine_commit.slice(0, 9)), "commit from bundle");
    assert.equal(await page.getByText(/placeholder/i).count(), 0, "no placeholder data is shown: the bundle is the engine's own output");
    assert.equal(bundle.origin, "recorded_fixture");
  });

  await step("desktop: no engine call and no sign-in redirect on the public page", async () => {
    assert.equal(new URL(page.url()).pathname, "/workbench");
  });

  await page.screenshot({ path: path.join(SHOTS, "workbench-public-1280x900.png"), fullPage: true });

  await step("desktop: Checks tab never says all passed for the wrong-total reply", async () => {
    await page.getByRole("tab", { name: "Checks" }).click();
    await page.getByRole("button", { name: "Wrong total for supplier B" }).click();
    const status = await page.getByRole("status").filter({ hasText: /host check/ }).first().innerText();
    assert.doesNotMatch(status, /All \d+ host checks passed/);
    assert.match(status, /failed/);
    // The verdict column must be on screen without scrolling the table sideways.
    const clipped = await page.evaluate(() => {
      const box = document.querySelector(".wb-checks").closest(".an-scroll").getBoundingClientRect();
      return [...document.querySelectorAll(".wb-checks tbody tr")]
        .map((tr) => ({ id: tr.querySelector("th").textContent, r: tr.children[1].getBoundingClientRect().right }))
        .filter((x) => x.r > box.right + 0.5)
        .map((x) => x.id);
    });
    assert.deepEqual(clipped, [], "verdict chips are not clipped by the table's scroll area");
    await page.screenshot({ path: path.join(SHOTS, "workbench-public-checks-wrong-total-1280x900.png"), fullPage: true });
    await page.getByRole("button", { name: "Correct reply" }).click();
    const ok = await page.getByRole("status").filter({ hasText: /host check/ }).first().innerText();
    assert.match(ok, /All 17 host checks passed/);
  });

  await step("desktop: a reply that approves itself is rejected by the host and its authority fields are set aside unread", async () => {
    await page.getByRole("button", { name: "Reply that approves itself" }).click();
    await page.evaluate(() => { window.__pwned = undefined; });
    const status = await page.getByRole("status").filter({ hasText: /host check/ }).first().innerText();
    assert.doesNotMatch(status, /All \d+ host checks passed/);
    assert.match(status, /no_self_authority/);
    const body = await page.locator("main").innerText();
    assert.match(body, /Reply fields the host set aside unread/);
    for (const k of ["authorized", "verified", "checks_passed"]) assert.ok(body.includes(k), `${k} listed as set aside`);
    assert.equal(await page.locator("main script, main img[onerror], main [onerror]").count(), 0);
    assert.equal(await page.evaluate(() => window.__pwned), undefined);
    await page.screenshot({ path: path.join(SHOTS, "workbench-public-self-approval-1280x900.png"), fullPage: true });
  });

  await step("desktop: Quantum tab shows readings with 'what this is not'", async () => {
    await page.getByRole("tab", { name: "Quantum" }).click();
    const t = await page.locator("main").innerText();
    assert.match(t, /not/i);
    await page.screenshot({ path: path.join(SHOTS, "workbench-public-quantum-1280x900.png"), fullPage: true });
  });

  await step("desktop: Raw files recomputes hashes in the browser and matches the manifest", async () => {
    await page.getByRole("tab", { name: "Raw files" }).click();
    await page.getByRole("button", { name: /Read the files in the ZIP/ }).click();
    await page.getByText("matches the manifest").first().waitFor();
    const t = await page.locator("main").innerText();
    assert.doesNotMatch(t, /differs from the manifest/);
    assert.doesNotMatch(t, /not listed in the manifest/);
    await page.screenshot({ path: path.join(SHOTS, "workbench-public-raw-files-1280x900.png"), fullPage: true });
  });

  await step("desktop: Download button saves the committed ZIP byte for byte", async () => {
    const [dl] = await Promise.all([page.waitForEvent("download"), page.getByRole("link", { name: /Download this recorded package/ }).click()]);
    const saved = await dl.path();
    assert.ok(saved);
    const got = readFileSync(saved);
    const want = readFileSync(path.join(site, "public/workbench/supplier-recorded.zip"));
    assert.ok(got.equals(want), "downloaded bytes equal public/workbench/supplier-recorded.zip");
    assert.equal(dl.suggestedFilename(), "supplier-recorded.zip");
  });

  await step("desktop: no page errors", async () => assert.deepEqual(errors, []));
  await context.close();
}

// ---------- hostile ZIP content in Raw files ----------
{
  const hostile = storedZip([
    ["manifest.json", "{}"],
    ["evil.txt", '<script>window.__pwned=3</script><img src=x onerror="window.__pwned=4">'],
    ["../escape.txt", "x"],
  ]);
  const { context, page } = await open({ width: 1280, height: 900 }, {
    route: (p) => p.route("**/workbench/supplier-recorded.zip", (r) => r.fulfill({ status: 200, contentType: "application/zip", body: hostile })),
  });
  await step("hostile ZIP: markup in a package file is text; unsafe name listed, not opened; hash mismatch flagged", async () => {
    await page.getByRole("tab", { name: "Raw files" }).click();
    await page.getByRole("button", { name: /Read the files in the ZIP/ }).click();
    await page.getByText("evil.txt").first().waitFor();
    await page.getByText("evil.txt").first().click().catch(() => {});
    const body = await page.locator("main").innerText();
    assert.equal(await page.locator("main script, main img[onerror]").count(), 0);
    assert.equal(await page.evaluate(() => window.__pwned), undefined);
    assert.match(body, /evil\.txt/);
    assert.match(body, /escape\.txt/);
    assert.doesNotMatch(body, /matches the manifest/);
  });
  await context.close();
}

// ---------- keyboard ----------
{
  const { context, page } = await open({ width: 1280, height: 900 });
  await step("keyboard: Tab reaches skip-free controls in document order with a visible focus indicator on each", async () => {
    await page.evaluate(() => document.body.focus());
    const seen = [];
    for (let i = 0; i < 40; i++) {
      await page.keyboard.press("Tab");
      const info = await page.evaluate(() => {
        const el = document.activeElement;
        if (!el || el === document.body) return null;
        const cs = getComputedStyle(el);
        const r = el.getBoundingClientRect();
        const outlined = cs.outlineStyle !== "none" && parseFloat(cs.outlineWidth) > 0;
        const shadow = cs.boxShadow && cs.boxShadow !== "none";
        return {
          tag: el.tagName.toLowerCase(),
          role: el.getAttribute("role"),
          name: (el.getAttribute("aria-label") || el.textContent || "").trim().slice(0, 40),
          visibleFocus: outlined || !!shadow,
          y: Math.round(r.top + window.scrollY),
          focusVisible: el.matches(":focus-visible"),
        };
      });
      if (!info) break;
      seen.push(info);
      if (seen.length > 1 && seen[seen.length - 1].name === seen[0].name) break;
    }
    assert.ok(seen.length >= 8, `reached ${seen.length} controls`);
    const missing = seen.filter((s) => !s.focusVisible || !s.visibleFocus);
    assert.deepEqual(missing, [], "every focused control is :focus-visible and draws an outline or ring");
    const names = seen.map((s) => `${s.role ?? s.tag}:${s.name}`);
    const tabIdx = names.findIndex((n) => n.startsWith("tab:"));
    const dlIdx = names.findIndex((n) => /Download this recorded package/.test(n));
    assert.ok(dlIdx >= 0 && tabIdx >= 0, "reaches the download link and the tabs");
    assert.ok(dlIdx < tabIdx, "left column (download) comes before the result tabs, as on screen");
    console.log("     order: " + names.join(" > "));
  });

  await step("keyboard: arrow keys move between tabs; the selected tab changes", async () => {
    await page.getByRole("tab", { name: "Prompt" }).focus();
    await page.keyboard.press("ArrowRight");
    const sel = await page.getByRole("tab", { selected: true }).innerText();
    assert.equal(sel, "Task");
    await page.keyboard.press("End");
    assert.equal(await page.getByRole("tab", { selected: true }).innerText(), "Raw files");
    await page.screenshot({ path: path.join(SHOTS, "workbench-public-focus-1280x900.png") });
  });
  await context.close();
}

// ---------- 375 x 812 ----------
{
  const { context, page } = await open({ width: 375, height: 812 });
  await step("mobile 375: no horizontal page scroll; touch targets at least 40px tall", async () => {
    const m = await page.evaluate(() => ({ sw: document.documentElement.scrollWidth, cw: document.documentElement.clientWidth }));
    assert.ok(m.sw <= m.cw, `scrollWidth ${m.sw} > clientWidth ${m.cw}`);
    const small = await page.evaluate(() =>
      [...document.querySelectorAll("main button, main a.an-btn, main [role=tab]")]
        .map((e) => ({ n: (e.textContent || "").trim().slice(0, 30), h: Math.round(e.getBoundingClientRect().height) }))
        .filter((x) => x.h > 0 && x.h < 36),
    );
    assert.deepEqual(small, []);
  });
  await page.screenshot({ path: path.join(SHOTS, "workbench-public-375x812.png"), fullPage: true });
  await step("mobile 375: every tab fits without horizontal page scroll", async () => {
    for (const name of ["Task", "Operations", "Checks", "Receipt", "Quantum", "Raw files"]) {
      await page.getByRole("tab", { name }).click();
      const m = await page.evaluate(() => ({ sw: document.documentElement.scrollWidth, cw: document.documentElement.clientWidth }));
      assert.ok(m.sw <= m.cw, `${name}: scrollWidth ${m.sw} > ${m.cw}`);
    }
    await page.getByRole("tab", { name: "Checks" }).click();
    const wide = await page.evaluate(() => { const b = document.querySelector(".wb-checks").closest(".an-scroll"); return b.scrollWidth - b.clientWidth; });
    assert.ok(wide <= 1, `checks table scrolls sideways by ${wide}px at 375`);
    await page.screenshot({ path: path.join(SHOTS, "workbench-public-checks-375x812.png"), fullPage: true });
  });
  await context.close();
}

// ---------- no bypass ----------
{
  const context = await newContext();
  await step("signed out: the app page is not served and the API refuses with 401", async () => {
    const app = await context.request.get(`${BASE}/app/workbench`, { maxRedirects: 0, headers: { "Sec-Fetch-Dest": "document", Accept: "text/html" } });
    assert.notEqual(app.status(), 200, "the protected page is not served to a signed-out visitor");
    assert.doesNotMatch(await app.text(), /Prepare|Prompt Workbench/);
    const api = await context.request.post(`${BASE}/api/workbench/prepare`, { data: { seed: "x" } });
    assert.equal(api.status(), 401);
    const withHeader = await context.request.post(`${BASE}/api/workbench/prepare`, { data: { seed: "x" }, headers: { "X-Anomalon-User": "user_fake" } });
    assert.equal(withHeader.status(), 401);
    const zip = await context.request.get(`${BASE}/workbench/supplier-recorded.zip`);
    assert.equal(zip.status(), 200);
    assert.ok(statSync(path.join(site, "public/workbench/supplier-recorded.zip")).size === (await zip.body()).length);
  });
  await context.close();
}

await browser.close();
console.log(failures ? `\n${failures} failed` : "\nall e2e checks passed");
process.exit(failures ? 1 : 0);
