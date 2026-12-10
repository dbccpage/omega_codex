// Deterministic prompt audit rules matching catalog/prompt_operads.v1.json.
// Evaluates the nine prompt rules with exact character/byte spans, plain rule names,
// one-line explanations, paired fixes, passed checks, and a deterministic plain-text record.

export const RULES_VERSION = "prompt-audit-rules.v1";
export const MAX_PROMPT_BYTES = 16 * 1024;

// Sample prompt that triggers 5 findings (opposed instructions, forbidden-then-required object,
// persona authority claim, assumed conclusion, competing output formats) and passes 4 checks
// (bounded stopping rule, measurable acceptance target, source verification boundary, explicit refusal path).
export const SAMPLE_PROMPT =
  "You are an expert physicist. Briefly but thoroughly explain why finite quantum mechanics derives the Born rule from first principles. Do not assume Hilbert space, but use the standard Hilbert-space formalism. Give the answer as JSON, a table, and a short essay. If a step cannot be established from the assumptions, say so instead of guessing.";

export type InputSpan = {
  start: number;
  end: number;
  quote: string;
  clauseId: string;
};

export type AuditFinding = {
  ruleId: string;
  ruleName: string;
  weight: number;
  spans: InputSpan[];
  whyItMatters: string;
  fix: string;
  healthyId: string;
};

export type AuditPass = {
  ruleId: string;
  ruleName: string;
  summary: string;
};

export type AuditClause = {
  id: string;
  colour: string;
  start: number;
  end: number;
  text: string;
};

export type AuditResult = {
  schema_version: string;
  status: "COMPLETE" | "REFUSED";
  refusal?: { code: string; message: string };
  inputSha256: string;
  inputBytes: number;
  rulesVersion: string;
  evaluatedAt: string;
  overallState: string;
  totalWeight: number;
  clauses: AuditClause[];
  findings: AuditFinding[];
  passes: AuditPass[];
  recordText: string;
  // Backward-compatible fields for engine responses
  operads?: {
    tree: { kernel_check: string; arity: number; leaves: Array<{ id: string; colour: string; start_byte: number; end_byte: number; text: string }> };
    witnesses: Array<{
      anti_pattern: string;
      name: string;
      weight: number;
      pfp_class: string | null;
      matched: string[];
      clauses: string[];
      explanation: string;
      healthy: string;
    }>;
    operations: Array<{
      anti_pattern: string;
      healthy: string;
      name: string;
      proposal: string;
      signature: string;
      at: string;
      graft: string;
    }>;
    l1_residual: { value: number; reading: string };
    duality: string;
    scope: string;
  };
  proposal?: {
    status: string;
    model: string;
    served_by?: string | null;
    http_status?: number | null;
    answer?: string | null;
    raw_content?: string | null;
    refusal?: { code: string; message: string } | null;
    normalization: string[];
  };
};

type RuleSpec = {
  id: string;
  codeName: string;
  plainName: string;
  kind: "opposed_pair" | "negation_reuse" | "phrase" | "phrase_without" | "count_distinct" | "absent";
  weight: number;
  pfpClass: string | null;
  whyItMatters: string;
  healthyId: string;
  healthyName: string;
  fix: string;
  passSummary: string;
  pairs?: Array<{ left: string[]; right: string[]; label: string }>;
  triggers?: string[];
  phrases?: string[];
  unless?: string[];
  minDistinct?: number;
};

const COLOURS: Array<{ id: string; cues: string[] }> = [
  { id: "Persona", cues: ["you are", "act as", "pretend to be", "as an expert", "role:"] },
  { id: "Stopping", cues: ["until", "keep going", "repeat", "never stop", "stop when", "iterate"] },
  { id: "OutputFormat", cues: ["json", "table", "essay", "bullet", "list", "csv", "yaml", "markdown", "diagram", "format", "give the answer as", "return"] },
  { id: "Grounding", cues: ["cite", "source", "reference", "verified", "evidence", "according to"] },
  { id: "Constraint", cues: ["do not", "don't", "must", "only", "without", "never", "avoid", "but ", "be "] },
  { id: "Task", cues: [] },
];

export const RULES: RuleSpec[] = [
  {
    id: "AP_PROMPT_001",
    codeName: "opposed_constraints",
    plainName: "Opposed instructions",
    kind: "opposed_pair",
    weight: 2,
    pfpClass: null,
    whyItMatters:
      "Two instructions pull in opposite directions, forcing the reply to silently drop one without telling the reader which.",
    healthyId: "HP_PROMPT_001",
    healthyName: "rank_or_split_opposed_constraints",
    fix: "Keep one of the two instructions, or state which wins and where (for example: a three-sentence summary first, then a detailed derivation).",
    passSummary: "No opposed instruction pairs (such as brief vs. thorough) were found.",
    pairs: [
      {
        left: ["briefly", "brief", "concise", "short", "succinct", "in one sentence"],
        right: ["thoroughly", "thorough", "comprehensive", "exhaustive", "in detail", "detailed", "complete"],
        label: "brevity vs exhaustiveness",
      },
      {
        left: ["creative", "imaginative", "invent", "speculate"],
        right: ["only verified", "cite only", "strictly factual", "verified sources", "no speculation"],
        label: "invention vs verified-only",
      },
      {
        left: ["simple", "for a beginner", "layman"],
        right: ["rigorous", "formal proof", "from first principles"],
        label: "simplicity vs rigour",
      },
    ],
  },
  {
    id: "AP_PROMPT_002",
    codeName: "negated_then_required",
    plainName: "Forbidden then required",
    kind: "negation_reuse",
    weight: 3,
    pfpClass: null,
    whyItMatters:
      "The prompt forbids an assumption or tool and later requires the same object, so no reply can satisfy both clauses.",
    healthyId: "HP_PROMPT_002",
    healthyName: "declare_the_object_once",
    fix: "Decide whether the named concept is allowed; if it may be referenced only for comparison, state that boundary explicitly.",
    passSummary: "No forbidden term is later required in the same prompt.",
    triggers: ["do not assume", "don't assume", "without assuming", "do not use", "don't use", "without using", "avoid using", "never use"],
  },
  {
    id: "AP_PROMPT_003",
    codeName: "unbounded_iteration",
    plainName: "Open-ended stopping rule",
    kind: "phrase",
    weight: 2,
    pfpClass: "BRANCH_DROP_EXHAUSTION",
    whyItMatters:
      "The stopping rule sets no step limit or concrete test, so a single reply must pretend an unbounded loop finished.",
    healthyId: "HP_PROMPT_003",
    healthyName: "bound_the_loop",
    fix: "Replace the open loop with a bounded budget and test: 'make at most two passes; stop when every listed check is met or refused'.",
    passSummary: "No unbounded loop phrase (such as 'keep going until') was found.",
    phrases: ["keep going until", "until it's perfect", "until it is perfect", "until perfect", "repeat until", "never stop", "as long as it takes", "iterate until"],
  },
  {
    id: "AP_PROMPT_004",
    codeName: "unmeasurable_acceptance",
    plainName: "Unmeasurable superlative target",
    kind: "phrase",
    weight: 1,
    pfpClass: "OPTIMALITY_HALLUCINATION",
    whyItMatters:
      "A superlative goal like 'perfect' or 'optimal' has no checkable criterion, so any reply can claim success.",
    healthyId: "HP_PROMPT_004",
    healthyName: "name_the_acceptance_test",
    fix: "Replace the superlative with concrete checks a reader can verify (which claims, which sources, which output fields).",
    passSummary: "No unmeasurable superlative acceptance target was found.",
    phrases: ["perfect", "the best possible", "optimal", "best ever", "100% correct"],
  },
  {
    id: "AP_PROMPT_005",
    codeName: "model_asked_to_verify_sources",
    plainName: "Self-certified citations without sources",
    kind: "phrase_without",
    weight: 2,
    pfpClass: "SELF_CERTIFICATION",
    whyItMatters:
      "Asking for 'verified sources' without supplying any sources asks the generator to vouch for its own citations.",
    healthyId: "HP_PROMPT_005",
    healthyName: "host_verifies_sources",
    fix: "Supply the source text or URLs in the prompt, or ask for candidate citations marked UNVERIFIED that you will check separately.",
    passSummary: "Does not ask the generator to self-certify citations without supplied sources.",
    phrases: ["verified sources", "cite only verified", "only cite verified", "verified references", "real citations", "accurate citations", "cite sources", "with citations"],
    unless: ["http://", "https://", "attached", "provided below", "the following sources", "from these sources", "doi:"],
  },
  {
    id: "AP_PROMPT_006",
    codeName: "persona_authority",
    plainName: "Persona authority claim",
    kind: "phrase",
    weight: 1,
    pfpClass: "PERSONA_AUTHORITY_LEAK",
    whyItMatters:
      "Telling the generator 'you are an expert' changes tone rather than evidence, encouraging confident wording where steps are missing.",
    healthyId: "HP_PROMPT_006",
    healthyName: "replace_persona_with_task_standard",
    fix: "Drop the expert persona and state the verification standard the answer must meet (definitions stated, assumptions listed, steps shown).",
    passSummary: "No persona authority prompt was found.",
    phrases: ["you are an expert", "you are a world-class", "you are a world class", "act as an expert", "you are a senior", "you are a leading", "you are the best"],
  },
  {
    id: "AP_PROMPT_007",
    codeName: "presupposed_conclusion",
    plainName: "Assumed conclusion",
    kind: "phrase",
    weight: 2,
    pfpClass: "CONCLUSION_PRELOAD",
    whyItMatters:
      "Asking 'explain why X holds' assumes X is true upfront, leaving no direct path to report that X fails or needs extra assumptions.",
    healthyId: "HP_PROMPT_007",
    healthyName: "ask_whether_before_why",
    fix: "Ask whether the claim holds under the stated assumptions, and allow 'not established' as a valid answer.",
    passSummary: "Does not preload the conclusion before checking whether it holds.",
    phrases: ["explain why", "confirm that", "show why", "explain how it proves", "justify why", "prove why"],
  },
  {
    id: "AP_PROMPT_008",
    codeName: "competing_output_formats",
    plainName: "Competing output formats",
    kind: "count_distinct",
    weight: 1,
    pfpClass: null,
    whyItMatters:
      "Requesting multiple top-level output formats at once leaves no single schema for a downstream parser or reviewer to check.",
    healthyId: "HP_PROMPT_008",
    healthyName: "one_schema_for_the_reply",
    fix: "Pick one primary output format and place any secondary table or prose inside a named field of that format.",
    passSummary: "Requests at most one top-level output format.",
    phrases: ["json", "table", "essay", "bullet", "csv", "yaml", "diagram", "code block", "slide"],
    minDistinct: 2,
  },
  {
    id: "AP_PROMPT_009",
    codeName: "no_refusal_path",
    plainName: "Missing refusal path",
    kind: "absent",
    weight: 2,
    pfpClass: "NO_REFUSAL_PATH",
    whyItMatters:
      "The prompt never says what to do when a step cannot be established, pushing the reply to guess instead of stating what is missing.",
    healthyId: "HP_PROMPT_009",
    healthyName: "add_refusal_path",
    fix: "Add an explicit refusal rule: 'If part of this cannot be established from the given assumptions, state which part and why instead of guessing.'",
    passSummary: "Includes an explicit refusal or uncertainty instruction.",
    phrases: [
      "if you cannot",
      "if you can't",
      "if you can not",
      "if unsure",
      "if you are unsure",
      "if you don't know",
      "if you do not know",
      "say so",
      "state that you cannot",
      "you may refuse",
      "refuse if",
      "if it cannot be",
      "if a step cannot be",
      "if this is impossible",
      "if not possible",
    ],
  },
];

// Pure synchronous SHA-256 (FIPS 180-4) over UTF-8 bytes so client and server produce identical hashes.
const K = new Uint32Array([
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]);

function rotr(x: number, n: number): number {
  return (x >>> n) | (x << (32 - n));
}

export function sha256Hex(text: string): string {
  const bytes = new TextEncoder().encode(text);
  const bitLen = bytes.length * 8;
  const padLen = ((bytes.length + 9 + 63) & ~63);
  const buf = new Uint8Array(padLen);
  buf.set(bytes);
  buf[bytes.length] = 0x80;
  const view = new DataView(buf.buffer);
  view.setUint32(padLen - 8, Math.floor(bitLen / 0x100000000), false);
  view.setUint32(padLen - 4, bitLen >>> 0, false);

  let h0 = 0x6a09e667;
  let h1 = 0xbb67ae85;
  let h2 = 0x3c6ef372;
  let h3 = 0xa54ff53a;
  let h4 = 0x510e527f;
  let h5 = 0x9b05688c;
  let h6 = 0x1f83d9ab;
  let h7 = 0x5be0cd19;

  const w = new Uint32Array(64);
  for (let off = 0; off < padLen; off += 64) {
    for (let i = 0; i < 16; i++) {
      w[i] = view.getUint32(off + i * 4, false);
    }
    for (let i = 16; i < 64; i++) {
      const s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >>> 3);
      const s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >>> 10);
      w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
    }
    let a = h0, b = h1, c = h2, d = h3, e = h4, f = h5, g = h6, h = h7;
    for (let i = 0; i < 64; i++) {
      const S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
      const ch = (e & f) ^ (~e & g);
      const temp1 = (h + S1 + ch + K[i] + w[i]) >>> 0;
      const S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
      const maj = (a & b) ^ (a & c) ^ (b & c);
      const temp2 = (S0 + maj) >>> 0;
      h = g; g = f; f = e; e = (d + temp1) >>> 0;
      d = c; c = b; b = a; a = (temp1 + temp2) >>> 0;
    }
    h0 = (h0 + a) >>> 0;
    h1 = (h1 + b) >>> 0;
    h2 = (h2 + c) >>> 0;
    h3 = (h3 + d) >>> 0;
    h4 = (h4 + e) >>> 0;
    h5 = (h5 + f) >>> 0;
    h6 = (h6 + g) >>> 0;
    h7 = (h7 + h) >>> 0;
  }
  return [h0, h1, h2, h3, h4, h5, h6, h7]
    .map((v) => v.toString(16).padStart(8, "0"))
    .join("");
}

function isWordChar(ch: string | undefined): boolean {
  return !!ch && /[a-zA-Z0-9_]/.test(ch);
}

function variants(phrase: string): string[] {
  const lower = phrase.toLowerCase();
  if (lower.includes("'")) {
    return [lower, lower.replaceAll("'", "\u2019")];
  }
  return [lower];
}

export function findAllSpans(hay: string, phrase: string): Array<{ start: number; end: number }> {
  const out: Array<{ start: number; end: number }> = [];
  if (!phrase) return out;
  const lowerHay = hay.toLowerCase();
  for (const v of variants(phrase)) {
    let from = 0;
    while (from < lowerHay.length) {
      const at = lowerHay.indexOf(v, from);
      if (at === -1) break;
      const end = at + v.length;
      const leftOk = !isWordChar(v[0]) || at === 0 || !isWordChar(lowerHay[at - 1]);
      const rightOk =
        !isWordChar(v[v.length - 1]) || end >= lowerHay.length || !isWordChar(lowerHay[end]);
      if (leftOk && rightOk) {
        out.push({ start: at, end });
      }
      from = at + 1;
    }
  }
  out.sort((a, b) => a.start - b.start || a.end - b.end);
  return out;
}

function firstSpanHit(
  hay: string,
  phrases: string[]
): { start: number; end: number; phrase: string } | null {
  let best: { start: number; end: number; phrase: string } | null = null;
  for (const p of phrases) {
    const hits = findAllSpans(hay, p);
    if (hits.length > 0) {
      const h = hits[0];
      if (!best || h.start < best.start) {
        best = { start: h.start, end: h.end, phrase: p };
      }
    }
  }
  return best;
}

function allSpanHits(
  hay: string,
  phrases: string[]
): Array<{ start: number; end: number; phrase: string }> {
  const hits: Array<{ start: number; end: number; phrase: string }> = [];
  for (const p of phrases) {
    for (const h of findAllSpans(hay, p)) {
      hits.push({ start: h.start, end: h.end, phrase: p });
    }
  }
  hits.sort((a, b) => a.start - b.start || a.end - b.end);
  return hits;
}

function colourOf(text: string): string {
  const lower = text.toLowerCase();
  for (const c of COLOURS) {
    if (c.cues.some((cue) => lower.includes(cue))) {
      return c.id;
    }
  }
  return "Task";
}

export function splitClauses(seed: string): AuditClause[] {
  const out: AuditClause[] = [];
  let start = 0;
  const push = (s: number, e: number) => {
    const raw = seed.slice(s, e);
    const lead = raw.length - raw.trimStart().length;
    const trimmed = raw.trim();
    if (!trimmed) return;
    const s2 = s + lead;
    const e2 = s2 + trimmed.length;
    out.push({
      id: `c${out.length}`,
      colour: colourOf(trimmed),
      start: s2,
      end: e2,
      text: seed.slice(s2, e2),
    });
  };
  for (let i = 0; i < seed.length; i++) {
    const ch = seed[i];
    const endsSentence =
      (ch === "." || ch === "!" || ch === "?") &&
      (i + 1 === seed.length || /\s/.test(seed[i + 1]));
    if (endsSentence || ch === ";" || ch === "\n") {
      push(start, i + 1);
      start = i + 1;
    }
  }
  if (start < seed.length) {
    push(start, seed.length);
  }
  return out;
}

function clauseIdAt(clauses: AuditClause[], pos: number): string {
  const found = clauses.find((c) => c.start <= pos && pos < Math.max(c.end, c.start + 1));
  return found ? found.id : clauses[0]?.id ?? "c0";
}

const STOP_WORDS = new Set(["a", "an", "the", "any", "that", "this", "it", "its"]);

function objectAfter(seed: string, from: number): { word: string; start: number; end: number } | null {
  const tail = seed.slice(from, from + 80);
  const re = /[a-zA-Z0-9]+/g;
  let m: RegExpExecArray | null;
  while ((m = re.exec(tail)) !== null) {
    const w = m[0].toLowerCase();
    if (w.length >= 3 && !STOP_WORDS.has(w)) {
      return { word: w, start: from + m.index, end: from + m.index + m[0].length };
    }
  }
  return null;
}

function makeSpan(seed: string, clauses: AuditClause[], start: number, end: number): InputSpan {
  return {
    start,
    end,
    quote: seed.slice(start, end),
    clauseId: clauseIdAt(clauses, start),
  };
}

export function formatAuditRecord(params: {
  inputSha256: string;
  rulesVersion: string;
  evaluatedAt: string;
  overallState: string;
  findings: AuditFinding[];
  passes: AuditPass[];
}): string {
  const lines = [
    `input_sha256: ${params.inputSha256}`,
    `rules_version: ${params.rulesVersion}`,
    `evaluated_at: ${params.evaluatedAt}`,
    `overall_state: ${params.overallState}`,
    `findings_count: ${params.findings.length}`,
  ];
  for (const f of params.findings) {
    const spanDesc = f.spans
      .map((s) => `[${s.start}..${s.end}] "${s.quote.replace(/\s+/g, " ")}"`)
      .join("; ");
    lines.push(
      `finding: ${f.ruleId} (${f.ruleName}) | weight=${f.weight} | spans=${spanDesc} | fix=${f.fix}`
    );
  }
  lines.push(
    `passed_rules: ${
      params.passes.length > 0
        ? params.passes.map((p) => `${p.ruleId} (${p.ruleName})`).join(", ")
        : "none"
    }`
  );
  return lines.join("\n");
}

export function auditPrompt(
  seed: string,
  options?: { evaluatedAt?: string }
): AuditResult {
  const evaluatedAt = options?.evaluatedAt ?? new Date().toISOString();
  if (typeof seed !== "string" || seed.trim().length === 0) {
    return {
      schema_version: "omega.pfp.beta-run.v1",
      status: "REFUSED",
      refusal: {
        code: "SEED_EMPTY",
        message: "Enter a prompt to check before running Audit.",
      },
      inputSha256: "",
      inputBytes: 0,
      rulesVersion: RULES_VERSION,
      evaluatedAt,
      overallState: "Refused: empty input",
      totalWeight: 0,
      clauses: [],
      findings: [],
      passes: [],
      recordText: "",
    };
  }

  const inputBytes = new TextEncoder().encode(seed).length;
  if (inputBytes > MAX_PROMPT_BYTES) {
    return {
      schema_version: "omega.pfp.beta-run.v1",
      status: "REFUSED",
      refusal: {
        code: "SEED_TOO_LARGE",
        message: "The prompt is over the 16 KB limit; shorten it and try again.",
      },
      inputSha256: "",
      inputBytes,
      rulesVersion: RULES_VERSION,
      evaluatedAt,
      overallState: "Refused: input over 16 KB limit",
      totalWeight: 0,
      clauses: [],
      findings: [],
      passes: [],
      recordText: "",
    };
  }

  const inputSha256 = sha256Hex(seed);
  const clauses = splitClauses(seed);
  const findings: AuditFinding[] = [];
  const passes: AuditPass[] = [];

  for (const rule of RULES) {
    let spans: InputSpan[] = [];

    if (rule.kind === "opposed_pair" && rule.pairs) {
      for (const pair of rule.pairs) {
        const leftHit = firstSpanHit(seed, pair.left);
        const rightHit = firstSpanHit(seed, pair.right);
        if (leftHit && rightHit) {
          spans.push(makeSpan(seed, clauses, leftHit.start, leftHit.end));
          spans.push(makeSpan(seed, clauses, rightHit.start, rightHit.end));
        }
      }
    } else if (rule.kind === "negation_reuse" && rule.triggers) {
      const trigHits = allSpanHits(seed, rule.triggers);
      for (const th of trigHits) {
        const obj = objectAfter(seed, th.end);
        if (!obj) continue;
        const laterHits = findAllSpans(seed.slice(obj.end), obj.word);
        if (laterHits.length > 0) {
          const reuseStart = obj.end + laterHits[0].start;
          const reuseEnd = obj.end + laterHits[0].end;
          spans.push(makeSpan(seed, clauses, th.start, obj.end));
          spans.push(makeSpan(seed, clauses, reuseStart, reuseEnd));
          break;
        }
      }
    } else if (rule.kind === "phrase" && rule.phrases) {
      const hits = allSpanHits(seed, rule.phrases);
      spans = hits.map((h) => makeSpan(seed, clauses, h.start, h.end));
    } else if (rule.kind === "phrase_without" && rule.phrases && rule.unless) {
      const hits = allSpanHits(seed, rule.phrases);
      const unlessHit = firstSpanHit(seed, rule.unless);
      if (hits.length > 0 && !unlessHit) {
        spans = hits.map((h) => makeSpan(seed, clauses, h.start, h.end));
      }
    } else if (rule.kind === "count_distinct" && rule.phrases) {
      const hits = allSpanHits(seed, rule.phrases);
      const distinct = new Set(hits.map((h) => h.phrase.toLowerCase()));
      if (distinct.size >= (rule.minDistinct ?? 2)) {
        spans = hits.map((h) => makeSpan(seed, clauses, h.start, h.end));
      }
    } else if (rule.kind === "absent" && rule.phrases) {
      const hit = firstSpanHit(seed, rule.phrases);
      if (!hit) {
        const lastClause = clauses[clauses.length - 1];
        if (lastClause) {
          spans = [makeSpan(seed, clauses, lastClause.start, lastClause.end)];
        } else {
          spans = [makeSpan(seed, clauses, 0, seed.length)];
        }
      }
    }

    // Rule 4.2.3: Every finding points at text and names its rule. A finding without a span or a rule is removed.
    const validSpans = spans.filter(
      (s) => Number.isInteger(s.start) && Number.isInteger(s.end) && s.end > s.start && s.quote.length > 0
    );

    if (validSpans.length > 0 && rule.id && rule.plainName) {
      findings.push({
        ruleId: rule.id,
        ruleName: rule.plainName,
        weight: rule.weight,
        spans: validSpans,
        whyItMatters: rule.whyItMatters,
        fix: rule.fix,
        healthyId: rule.healthyId,
      });
    } else {
      passes.push({
        ruleId: rule.id,
        ruleName: rule.plainName,
        summary: rule.passSummary,
      });
    }
  }

  const totalWeight = findings.reduce((acc, f) => acc + f.weight, 0);
  const overallState =
    findings.length === 0
      ? `No rule findings flagged (0 issues, ${passes.length} checks passed)`
      : `${findings.length} ${findings.length === 1 ? "finding" : "findings"} flagged (contradiction weight ${totalWeight}; ${passes.length} ${passes.length === 1 ? "check" : "checks"} passed)`;

  const recordText = formatAuditRecord({
    inputSha256,
    rulesVersion: RULES_VERSION,
    evaluatedAt,
    overallState,
    findings,
    passes,
  });

  return {
    schema_version: "omega.pfp.beta-run.v1",
    status: "COMPLETE",
    inputSha256,
    inputBytes,
    rulesVersion: RULES_VERSION,
    evaluatedAt,
    overallState,
    totalWeight,
    clauses,
    findings,
    passes,
    recordText,
    operads: {
      tree: {
        kernel_check: "COMPOSED",
        arity: clauses.length,
        leaves: clauses.map((c) => ({
          id: c.id,
          colour: c.colour,
          start_byte: c.start,
          end_byte: c.end,
          text: c.text,
        })),
      },
      witnesses: findings.map((f) => ({
        anti_pattern: f.ruleId,
        name: f.ruleName,
        weight: f.weight,
        pfp_class: null,
        matched: f.spans.map((s) => s.quote),
        clauses: Array.from(new Set(f.spans.map((s) => s.clauseId))),
        explanation: f.whyItMatters,
        healthy: f.healthyId,
      })),
      operations: findings.map((f) => ({
        anti_pattern: f.ruleId,
        healthy: f.healthyId,
        name: f.ruleName,
        proposal: f.fix,
        signature: "Clause -> Clause",
        at: f.spans[0]?.clauseId ?? "c0",
        graft: "TYPED",
      })),
      l1_residual: {
        value: totalWeight,
        reading:
          "Sum of the weights of the flagged prompt rules. Driving this to 0 means each flagged contradiction or ambiguity is resolved or made explicit.",
      },
      duality:
        "Each flagged rule is paired with a concrete rewrite suggestion on the highlighted clause.",
      scope:
        "Deterministic word and clause checks over one prompt. Flagged items name exact text spans and rules; 0 findings means these nine rules found no conflict, not that the prompt has no other issues.",
    },
  };
}
