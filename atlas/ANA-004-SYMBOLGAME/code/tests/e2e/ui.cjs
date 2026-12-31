// Drives the real UI in a browser against a running server.
// node tests/e2e/ui.cjs http://127.0.0.1:8000 [screenshot.png]
const { chromium } = require("playwright");
const assert = require("node:assert");

(async () => {
  const [base, shot] = process.argv.slice(2);
  const browser = await chromium.launch();
  const page = await browser.newPage({ viewport: { width: 1100, height: 900 }, deviceScaleFactor: shot ? 2 : 1 });
  const errors = [];
  page.on("pageerror", (e) => errors.push(e.message));
  await page.goto(base);
  await page.waitForFunction(() => document.getElementById("problem").value.length > 0);
  const text = (id) => page.locator("#" + id).innerText();
  const submit = async (op, argument) => {
    await page.selectOption("#op", op);
    await page.fill("#argument", argument);
    const done = page.waitForResponse((r) => r.url().endsWith("/proposals"));
    await page.click("#submit");
    await done;
    await page.waitForFunction(() => /^(Accepted|Refused)/.test(document.getElementById("message").textContent));
    return text("message");
  };
  await page.selectOption("#examples", "triangle_obstructed");
  await page.click("#load");
  await page.waitForFunction(() => document.getElementById("status").textContent === "OPEN");
  assert.match(await submit("assert", "-2"), /UNLICENSED_PROBLEM_MUTATION/);
  assert.match(await submit("cut", "0, 1, 2"), /Accepted: ev_0001_cut/);
  assert.match(await submit("verify_dual", "1, 1, 1"), /Accepted/);
  assert.equal(await text("status"), "OBSTRUCTED_AT_MINIMUM");
  assert.match(await text("evidence"), /"lower_bound": "3"/);
  await page.click("#showPrompt");
  await page.waitForFunction(() => document.getElementById("prompt").textContent.includes("sha256"));
  await page.click("#export");
  await page.waitForFunction(() => document.getElementById("record").value.includes("sg.session/v1"));
  await page.click("#replay");
  await page.waitForFunction(() => document.getElementById("replayed").textContent.includes("same record as the current game: true"));
  assert.match(await text("replayed"), /accepted 2, refused 1/);
  await submit("verify_zero", "");
  assert.match(await text("message"), /NONZERO_OBSTRUCTION/);
  await page.click("#load");
  await page.waitForFunction(() => document.getElementById("message").textContent === "Game started.");
  await page.click("#finish");
  await page.waitForFunction(() => /^Accepted a certificate/.test(document.getElementById("message").textContent));
  assert.equal(await text("status"), "OBSTRUCTED_AT_MINIMUM");
  assert.equal(await text("minimum"), "3");
  if (shot) await page.screenshot({ path: shot, fullPage: true });
  assert.deepEqual(errors, []);
  await browser.close();
  console.log("ui ok");
})().catch((e) => { console.error(e); process.exit(1); });
