// Run from any directory with Node. No packages, network calls or build step.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {comparisons, escapes, quotaControls} from './network.mjs';

const experiment = fileURLToPath(new URL('../../../',import.meta.url));
const receiptName = join(experiment,'receipts','adversary.json');
const read = p => readFileSync(join(experiment,p));
const load = p => JSON.parse(read(p));
const sha = p => createHash('sha256').update(read(p)).digest('hex');
const records = n => Array.from({length:n},(_,i)=>i);
const parity = x => { let v=0; while (x) {v ^= 1; x &= x-1;} return v; };
const profile = w => [w>>1,w&1,parity(w)];

function fibres(observations) {
  const partition = new Map();
  for (const [i,v] of observations.entries()) {
    const key = JSON.stringify(v);
    if (!partition.has(key)) partition.set(key,[]);
    partition.get(key).push(i);
  }
  return [...partition.values()];
}

function guaranteed(rows, partition, queries) {
  let count = 0;
  for (const cell of partition) for (const q of queries)
    if (cell.every(i => rows[i][q] === rows[cell[0]][q])) count += cell.length;
  return count;
}

function binaryCapacity() {
  const worlds = records(4), tasks = worlds.map(profile);
  const encoders = records(16).map(mask => {
    const labels = worlds.map(w=>(mask>>w)&1);
    const cells = fibres(labels);
    return {labels, sizes:cells.map(c=>c.length).sort(), guaranteed:guaranteed(tasks,cells,[0,1,2])};
  });
  const histogram = Object.fromEntries([0,3,4].map(k=>[k,encoders.filter(e=>e.guaranteed===k).length]));
  assert.deepEqual(histogram,{'0':2,'3':8,'4':6});
  assert.equal(Math.max(...encoders.map(e=>e.guaranteed)),4);
  return {encoders, guaranteed_cell_histogram:histogram, max_no_data:0, max_one_bit:4,
    max_two_bits:guaranteed(tasks,fibres(worlds),[0,1,2]), n10_storage_ceiling:2*12+8*4};
}

function teaching(old) {
  const inputs = records(8);
  const rows = records(16).map(coeff=>inputs.map(x=>parity(coeff & (8|x))));
  const arbitrary = records(256).map(table=>inputs.map(x=>(table>>x)&1));
  function test(family,prompts) {
    const later = inputs.filter(x=>!prompts.includes(x));
    const partition = fibres(family.map(row=>prompts.map(x=>row[x])));
    return {prompts,later,transcripts:partition.length, completions:[...new Set(partition.map(c=>c.length))],
      guaranteed_later:guaranteed(family,partition,later), total_later:family.length*later.length};
  }
  const scheduled = [];
  for (let mask=0; mask<256;mask++) {
    const prompts=inputs.filter(x=>mask & (1<<x));
    if (prompts.length===4) scheduled.push(test(rows,prompts));
  }
  const full = scheduled.filter(r=>r.transcripts===16 && r.guaranteed_later===64);
  const weak = scheduled.filter(r=>r.transcripts===8 && r.guaranteed_later===0);
  assert.deepEqual([scheduled.length,full.length,weak.length],[70,56,14]);
  for (const trial of scheduled) {
    const complement = test(rows,trial.later);
    assert.deepEqual([trial.transcripts,trial.guaranteed_later],[complement.transcripts,complement.guaranteed_later]);
  }
  const initial = [0,1,2,4], good = test(rows,initial), onward = test(rows,good.later);
  for (const [i,record] of old.rule_rows.entries()) {
    assert.equal(record.rule_index,i);
    for (const [key,prompts] of [['original_training',initial],['new_examples_from_first_learner',good.later],
      ['newcomer_independent_test',initial]]) assert.deepEqual(record[key],prompts.map(x=>rows[i][x]));
  }
  const bad = test(rows,[0,1,2,3]), wide = test(arbitrary,initial);
  assert.deepEqual([bad.transcripts,bad.guaranteed_later,wide.transcripts,wide.guaranteed_later],[8,0,16,0]);
  const target = inputs.map(x=>Number(x===3));
  assert.equal(rows.some(rule=>rule.every((v,i)=>v===target[i])),false);
  const compatible = rows.filter(rule=>initial.every(x=>rule[x]===target[x]));
  assert.equal(compatible.length,1);
  return {affine_four_prompt_schedules:scheduled, separating:full.length, nonseparating:weak.length,
    original_basis:good, original_disjoint_onward_basis:onward, nonseparating_example:bad,
    unrestricted_family:wide, misspecified_family:{true_row:target,predicted_row:compatible[0],
      agreeing_seen:initial, wrongly_predicted_unseen:[3]},first_and_onward_record_rows_compared:old.rule_rows.length};
}

function channel() {
  const edges = [[0,1],[1,2],[2,0]];
  const cases = edges.flatMap(([a,b],r)=>[[r,a,0],[r,b,1]]);
  function count(k) {
    return records(k**3).filter(code=>{
      const incoming=cases.map(([r,s])=>[r,Math.floor(code/k**s)%k]);
      return fibres(incoming).every(c=>c.every(i=>cases[i][2]===cases[c[0]][2]));
    }).length;
  }
  const viable = [1,2,3].map(count);
  assert.deepEqual(viable,[0,0,6]);
  const feedback = cases.map(([r,s,demand])=>{
    const request=Number(r===2);
    const forward=request ? Number(s===0) : Number(s===1);
    const decoded=forward ^ Number(r===1);
    assert.equal(decoded,demand);
    return {context:r,sender:s,demand,request,forward,decoded};
  });
  const centres = records(8).map(v=>records(8).filter(x=>hammingWeight3(v^x)<=1));
  assert.ok(centres.every(xs=>xs.length===4));
  assert.equal(new Set([...centres[0],...centres[7]]).size,8);
  const accept = [[0,1],[1,2],[0,2]];
  const joint = accept[0].filter(x=>accept.every(group=>group.includes(x)));
  assert.deepEqual(joint,[]);
  const freeEnd=['','0','1'], paidPrefix=['0','10','11'];
  const isPrefixFree = words=>words.every((s,i)=>words.every((t,j)=>i===j || !t.startsWith(s)));
  assert.equal(isPrefixFree(freeEnd),false);
  assert.equal(isPrefixFree(paidPrefix),true);
  const slots=[0,1], constant=[0,0];
  assert.equal(fibres(constant).length,1);
  assert.equal(fibres(slots.map((slot,i)=>[slot,constant[i]])).length,2);
  return {triangle_cases_context_sender_value:cases, exact_encoder_count_k_1_2_3:viable,
    feedback, one_way_fixed_forward_bits:2, interactive_forward_bits:1, interactive_reverse_bits:1,
    context_already_at_sender_forward_bits:1, free_slot_choice:{target:[0,1],schedule_slots:slots,constant_payload:constant,
      physical_payload_bits_per_run:1,case_dependent_payload_bits:0},
    free_external_end_marker:{sender_words:freeEnd,framed_free_length_max_payload:1,charged_prefix_code:paidPrefix,fixed_or_prefix_max:2},
    Hamming_triple_radius_one:{centre_sizes:centres.map(c=>c.length),sufficient_centres:[0,7]}, joint_acceptance:{allowed:accept,
      pairwise_intersections:[0,1,2].map(i=>accept[i].filter(x=>accept[(i+1)%3].includes(x))),joint}};
}

function hammingWeight3(x) {return (x&1) + ((x>>1)&1) + ((x>>2)&1);}

function attribution(old) {
  const worlds=records(4), rows=worlds.map(profile);
  const and=worlds.map(w=>[(w>>1)&(w&1)]), xor=rows.map(r=>[r[2]]);
  const initial=[worlds.map(w=>w>>1),worlds.map(w=>w&1)];
  const local=target=>initial.map(labels=>guaranteed(target,fibres(labels),[0]));
  const series=local(and), parityDecision=local(xor);
  assert.deepEqual([series,parityDecision],[[2,2],[0,0]]);
  assert.deepEqual(old.rows,worlds.map((w,i)=>[w>>1,w&1,and[i][0]]));
  const targets=records(100).map(i=>[Number(i===99)]);
  return {silent_local_decisions:guaranteed(rows,fibres(worlds),[0,1,2]),public_empty_guaranteed:guaranteed(rows,[worlds],[0,1,2]),
    series_private_decisions_of_four:series, parity_private_decisions_of_four:parityDecision,
    private_parity_with_paid_output_readback:guaranteed(xor,fibres(xor),[0]),
    closed_ports_group_parity_guaranteed:guaranteed(xor,[worlds],[0]),
    actuator_correct:guaranteed(xor,fibres(worlds),[0]),
    fixed_output_activity:{constant_task_without_messages:guaranteed(worlds.map(()=>[0]),[worlds],[0])},
    skewed_target:{cases:100,always_zero_correct:targets.filter(t=>t[0]===0).length,
      guaranteed_cells_from_empty:guaranteed(targets,[records(100)],[0])}};
}

const sourcePaths = ['python/encounter_learner.py','python/encounter_networks.py','python/encounters.py','python/theses.py',
  'lean4/PartialSender.lean','rust/conflict_check.rs','receipts/encounters.json',
  'receipts/collective.json','audit/adversary/js/network.mjs','audit/adversary/js/replay.mjs',
  'audit/adversary/README.md','audit/adversary/claims.json'];
function results() {
  const old=load('receipts/encounters.json');
  const bound=load('receipts/bound.json');
  const contacts=load('receipts/collective.json');
  assert.equal(old.base_revision,'245a3c538d1235f2f9640addec3c96afbcb653d3');
  assert.equal(bound.source_revision,old.base_revision);
  assert.equal(bound.exit_code,0);
  assert.equal(sha('rust/conflict_check.rs'),bound.sha256);
  assert.equal(sha('python/theses.py'),contacts.source_sha256);
  for (const [file,hash] of Object.entries(old.source_sha256)) assert.equal(sha('python/'+file),hash);
  const screened=channel();
  assert.deepEqual([bound.result.triangle_alphabet,bound.result.full_view_alphabet],[3,2]);
  return {id:'IK-RCT-ADVERSARY',source_revision:old.base_revision,
    command:'node experiments/institutional_knowledge_transfer/audit/adversary/js/replay.mjs',
    source_sha256:Object.fromEntries(sourcePaths.map(p=>[p,sha(p)])),
    compared_rust_bound:{source_revision:bound.source_revision,source_sha256:bound.sha256,
      triangle_alphabet:bound.result.triangle_alphabet,full_view_alphabet:bound.result.full_view_alphabet},
    stated_limits:{member_send:2,member_receive:4,member_lookups:5,member_cells:2,
      external_source:{sends:2,counted_in_total:true},external_pupil:{incoming:2,lookups:3,cells:2},
      aggregate_scaled_caps:{wire:'2*n including source and pupil lessons',deliveries:'4*n',lookups:'5*n',rounds:'4*n'}},
    binary_state:binaryCapacity(),networks:comparisons(old),quota_controls:quotaControls(),reroutes:escapes(),channel:screened,
    teaching:teaching(old.experiments['05_structured_compression']),attribution:attribution(contacts)};
}

const args=process.argv.slice(2);
assert.ok(args.length === 0 || (args.length === 1 && ['--write','--verify'].includes(args[0])));
const value=results();
const sourceLines=read('audit/adversary/README.md').toString('utf8').split(/\r?\n/);
const claims=load('audit/adversary/claims.json');
assert.deepEqual(claims.map(c=>c.claim_id),[501,502,503,504,505].map(n=>'IK-CLM-0'+n));
for (const c of claims) {
  assert.equal(sourceLines[c.source_locations[0].line-1],c.source_statement);
  assert.deepEqual(c.receipt_ids,[value.id]);
  for (const pointer of c.receipt_keys) {
    const item=pointer.split('/').slice(1).reduce((obj,k)=>Object.hasOwn(obj,k)?obj[k]:undefined,value);
    assert.notEqual(item,undefined);
  }
}
if (args[0]==='--write') {
  const fresh={run:{node:process.version,exit_status:0},...value};
  writeFileSync(receiptName,JSON.stringify(fresh,null,1)+'\n');
}
const stored=JSON.parse(readFileSync(receiptName));
assert.equal(stored.run.exit_status,0);
assert.match(stored.run.node,/^v\d+\.\d+\.\d+$/);
const {run,...payload}=stored;
assert.deepEqual(payload,value);
console.log(`Verified 128 baseline and 64 individually capped rows over four cases, four optimal routes, 70 four-prompt schedules, and the triangle and attribution controls (${process.version}).`);
