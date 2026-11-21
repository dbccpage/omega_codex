// Offline verification of exact requests, provider receipts, and response bytes.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, readdirSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const dir = dirname(fileURLToPath(import.meta.url));
const files = readdirSync(dir);
const packet = readFileSync(join(dir, "../../owe_10_fugu_ultra_v2_prompts.md"));
const sha = bytes => createHash("sha256").update(bytes).digest("hex");
const record = name => JSON.parse(readFileSync(join(dir, name), "utf8"));
const fence = String.fromCharCode(96).repeat(3);
const pattern = new RegExp("^" + fence + "text\\n([\\s\\S]*?)\\n" + fence + "$", "gm");
const blocks = [...packet.toString("utf8").replaceAll("\r\n", "\n").matchAll(pattern)].map(m => m[1]);
assert.equal(blocks.length, 11);

const messages = [];
const ids = new Set();
const usedAttempts = new Set();
const totals = { input_tokens: 0, output_tokens: 0, total_tokens: 0 };
let rejected = 0;
let disconnected = 0;
for (let i = 1; i <= 10; i++) {
  const stem = "turn_" + String(i).padStart(2, "0");
  const user = (i === 1 ? blocks[0] + "\n\n" : "") + blocks[i];
  messages.push({ role: "user", content: user });
  const wantedHash = sha(JSON.stringify(messages));
  const result = record(stem + "_receipt.json");
  const accepted = result.attempt_file ?? stem + "_attempt.json";
  assert.equal(result.status, "completed");
  assert.equal(result.model, "fugu-ultra-v2.0");
  assert(result.response_id && !ids.has(result.response_id));
  ids.add(result.response_id);
  const attempts = files.filter(f => f.startsWith(stem + "_") && f.endsWith("_attempt.json"));
  assert(attempts.includes(accepted));
  for (const filename of attempts) {
    const attempt = record(filename);
    assert.equal(attempt.turn, i);
    assert.equal(attempt.packet_sha256, sha(packet));
    assert.equal(attempt.helper_sha256, "6c400c415317e2f6013f3d8be6f5723b5013b7a86d75835663c356b27c2dc850");
    assert.equal(attempt.requested_model, "fugu-ultra-v2.0");
    assert.equal(attempt.endpoint, "https://api.sakana.ai/v1/responses");
    assert.equal(attempt.effort, "xhigh");
    assert.equal(attempt.history_messages, 2*i - 1);
    assert.equal(attempt.history_sha256, wantedHash);
    assert.equal(attempt.prompt_sha256, sha(blocks[i]));
    const outcome = filename === accepted ? result : record(filename.replace("_attempt.json", "_failure.json"));
    for (const [k,v] of Object.entries(attempt)) assert.equal(outcome[k], v);
    if (filename !== accepted) {
      if (outcome.http_status === 429) {
        assert(outcome.provider_error_message.includes("Subscription window is exhausted"));
        const deadline = /Try again after (\S+)/.exec(outcome.provider_error_message)[1];
        assert(Date.parse(result.started_utc) > Date.parse(deadline));
        rejected++;
      } else {
        assert.equal(outcome.error_type, "APIConnectionError");
        assert.equal(outcome.http_status, null);
        disconnected++;
      }
    } else if (attempt.transport === "streaming") {
      const stream = readFileSync(join(dir, accepted.replace("_attempt.json","_stream.jsonl")),"utf8");
      const events = stream.trim().split(/\r?\n/).map(line => JSON.parse(line));
      assert.equal(events.at(-1).event, "response.completed");
      assert.equal(events.at(-1).response_id, result.response_id);
    }
    usedAttempts.add(filename);
  }
  const reply = readFileSync(join(dir, stem + ".md"));
  assert(reply.length && result.reply_sha256 === sha(reply));
  messages.push({ role: "assistant", content: reply.toString("utf8") });
  for (const k of Object.keys(totals)) totals[k] += result.usage[k];
}
assert.equal(files.filter(f=>f.endsWith("_attempt.json")).length, usedAttempts.size);
assert.equal(files.filter(f=>f.endsWith("_failure.json")).length, rejected + disconnected);
assert.equal(files.filter(f=>f.endsWith("_receipt.json")).length, ids.size);
assert.equal(files.filter(f=>/^turn_\d+\.md$/.test(f)).length, 10);
console.log(JSON.stringify({ completed: ids.size, rejected, disconnected, ...totals }, null, 2));
