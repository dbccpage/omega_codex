// Independent evaluator. A slot carries one GF(2) linear functional of (a,b).
// A three-column decoder uses linear span, independent of the encounter table learner.
import assert from 'node:assert/strict';

export const sizes = [2, 3, 5, 10];
export const topologies = ['chain', 'star', 'ring', 'broadcast'];
export const objectives = ['designated', 'all', 'single_teacher', 'two_teachers'];
const columns = [2, 1, 3];
const cases = [0, 1, 2, 3];
const bit = (world, mask) => Number(Boolean(world & mask & 2)) ^ (world & mask & 1);

function links(n, topology) {
  const adjacent = Array.from({length:n}, () => new Set());
  function join(i, j) { adjacent[i].add(j); adjacent[j].add(i); }
  for (let j = 1; j < n; j++) join(topology === 'star' ? 0 : j - 1, j);
  if (topology === 'ring') join(0, n - 1);
  return adjacent.map(peers => [...peers].sort((a, b) => a - b));
}

function routes(n, topology) {
  const adjacent = links(n, topology);
  const distances = adjacent.map((peers, i) => adjacent.map((_, j) =>
    i === j ? 0 : peers.includes(j) ? 1 : Infinity));
  for (let k = 0; k < n; k++) for (let i = 0; i < n; i++) for (let j = 0; j < n; j++)
    distances[i][j] = Math.min(distances[i][j], distances[i][k] + distances[k][j]);
  return (from, to) => {
    const path = [from];
    while (path.at(-1) !== to) {
      const tail = path.at(-1);
      path.push(adjacent[tail].find(v => distances[v][to] < distances[tail][to]));
    }
    return path;
  };
}

const grants = n => [[-1,[0],0], [-1,[n-1],1]];

function publicPlan(n, topology, task) {
  const plan = grants(n);
  if (task === 'two_teachers') return [...plan, [0,[n],0], [n-1,[n],1]];
  if (topology === 'broadcast') {
    for (const q of task === 'all' ? [0,1] : [1]) {
      const sender = q ? n - 1 : 0;
      const recipients = Array.from({length:n}, (_,i) => i).filter(i => i !== sender);
      plan.push([sender, recipients, q]);
    }
  } else {
    const path = routes(n, topology);
    if (task === 'all') {
      const transmissions = [];
      for (const q of [0,1]) for (let dst = 0; dst < n; dst++) {
        const trail = path(q ? n - 1 : 0, dst);
        if (trail.length > 1) transmissions.push([trail.length - 1, q, dst, trail.at(-2)]);
      }
      transmissions.sort((a,b) => a[0]-b[0] || a[1]-b[1] || a[2]-b[2]);
      for (const [,q,dst,src] of transmissions) plan.push([src,[dst],q]);
    } else {
      const trail = path(0, n-1);
      for (let i = trail.length - 1; i > 0; i--) plan.push([trail[i],[trail[i-1]],1]);
    }
  }
  if (task === 'single_teacher') plan.push([0,[n],0], [0,[n],2]);
  return plan;
}

function span(registers) {
  const space = new Map([[0,0]]);
  for (const [label,value] of registers) {
    for (const [mask,sum] of [...space]) space.set(label ^ mask, value ^ sum);
  }
  return space;
}

function earliestDependency(registerDepth, wanted) {
  if (registerDepth.has(wanted)) return registerDepth.get(wanted);
  const depths = new Map([[0,0]]);
  for (const [label,depth] of registerDepth) for (const [mask,old] of [...depths]) {
    const derived = mask ^ label;
    depths.set(derived,Math.min(depths.get(derived) ?? Infinity,Math.max(depth,old)));
  }
  assert.ok(depths.has(wanted));
  return depths.get(wanted);
}

function indistinguishablePairs(labels) {
  const pairs=[];
  for (const u of cases) for (const v of cases) {
    if (u < v && labels.every(mask=>bit(u,mask)===bit(v,mask))) pairs.push([u,v]);
  }
  return pairs;
}

function execute(n, task, regime, plan, world, extraWire) {
  const fixed = regime === 'fixed_total';
  const local = regime === 'per_actor';
  const member = Array.from({length:n+1}, (_,i) => ({cells:new Map(), depths:new Map(), sent:0, got:0, lookups:0,
    memory: i === n || !fixed ? 2 : Math.floor(12/n) + Number(i < 12%n)}));
  const wireCap = extraWire ?? (fixed ? 8 : 2*n);
  const deliveryCap = fixed ? 24 : 4*n;
  const lookupCap = fixed ? 36 : 5*n;
  let oracleSent = 0, delivered = 0, evaluations = 0;
  const wire = [], dropped = {}, control = [];
  const unavailableLookup = Symbol('lookup limit reached');
  function refuse(why) { dropped[why] = (dropped[why] || 0) + 1; return why; }
  function lookup(i,q) {
    if (evaluations >= lookupCap || (local && member[i].lookups >= (i === n ? 3 : 5))) return unavailableLookup;
    member[i].lookups++;
    evaluations++;
    return span(member[i].cells).get(q);
  }
  assert.ok(plan.length <= (fixed ? 24 : 4*n));
  for (const [src, recipients, q] of plan) {
    const pupilSlot = recipients.length === 1 && recipients[0] === n;
    let tag = 'sent', value;
    if (src === -1) value = bit(world, columns[q]);
    else if (pupilSlot) value = lookup(src,columns[q]);
    else value = member[src].cells.get(columns[q]);
    if (value === unavailableLookup) tag = refuse('lookup_quota');
    else if (value === undefined) tag = refuse('unknown');
    else if (src === -1 && oracleSent >= 2) tag = refuse('oracle_quota');
    else if (wire.length === wireCap) tag = refuse('wire');
    else if (delivered + recipients.length > deliveryCap) tag = refuse('deliveries');
    else if (local && src >= 0 && member[src].sent >= 2) tag = refuse('speaker_quota');
    else if (local && recipients.some(i => member[i].got >= (i === n ? 2 : 4))) tag = refuse('receive_quota');
    else {
      const depth = src === -1 ? 1 : 1 + earliestDependency(member[src].depths,columns[q]);
      if (src === -1) oracleSent++;
      else member[src].sent++;
      for (const i of recipients) {
        const actor = member[i];
        actor.got++;
        if (actor.cells.has(columns[q])) assert.equal(actor.cells.get(columns[q]), value);
        else if (actor.cells.size < actor.memory) {
          if (!["__proto__", "constructor", "prototype"].includes(columns[q])) actor.cells.set(columns[q], value);
          actor.depths.set(columns[q],depth);
        }
        else refuse('cell_full');
      }
      delivered += recipients.length;
      wire.push([src,recipients,q,value,depth]);
    }
    control.push(tag);
  }
  const targets = task === 'all' ? [...Array(n).keys()] : [task === 'designated' ? 0 : n];
  const decisions = [];
  for (const i of targets) {
    for (const q of columns) {
      const answer = lookup(i,q);
      if (answer === unavailableLookup) { refuse('lookup_quota'); decisions.push(false); continue; }
      if (answer !== undefined) assert.equal(answer, bit(world,q));
      decisions.push(answer !== undefined);
    }
  }
  assert.equal(oracleSent, 2);
  assert.ok(evaluations <= lookupCap);
  if (local) for (const [i,actor] of member.entries()) {
    assert.ok(actor.sent <= 2 && actor.got <= (i === n ? 2 : 4));
    assert.ok(actor.cells.size <= 2 && actor.lookups <= (i === n ? 3 : 5));
  }
  return {decisions, wire, control, dropped, delivered, evaluations, targets,
    goalDepth:Math.max(0,...targets.flatMap(i=>[...member[i].depths.values()])),
    cells:member.map(actor => [...actor.cells.keys()]),
    sent:member.map(actor => actor.sent), received:member.map(actor => actor.got),
    lookups:member.map(actor => actor.lookups)};
}

export function row(n, topology, task, regime, plan=publicPlan(n,topology,task), extraWire) {
  const runs = cases.map(world => execute(n,task,regime,plan,world,extraWire));
  const first = runs[0];
  const shape = run => run.wire.map(([src,recipients,q,,depth]) => [src,recipients,q,depth]);
  for (const run of runs.slice(1)) {
    assert.deepEqual(shape(run), shape(first));
    for (const key of ['control','cells','dropped','decisions']) assert.deepEqual(run[key], first[key]);
  }
  const goal = runs.flatMap(run => run.decisions).filter(Boolean).length;
  const collisions=first.cells.map(indistinguishablePairs);
  const firstConflict=first.targets.find(i=>collisions[i].length);
  return {n,topology,task,regime,goal,possible:4*first.decisions.length,wire_cap:extraWire ?? (regime === 'fixed_total' ? 8 : 2*n),wire:first.wire.length,
    deliveries:first.delivered, lookups:first.evaluations, rounds:plan.length,
    longest_transmitted_dependency_bits:Math.max(...first.wire.map(e=>e[4])),
    longest_goal_retained_dependency_bits:first.goalDepth,
    member_unresolved_profile_pairs:collisions.slice(0,n).map(pairs=>pairs.length),
    goal_unresolved_profile_pairs_actor_sum:first.targets.reduce((sum,i)=>sum+collisions[i].length,0),
    goal_first_collision:firstConflict===undefined?null:[firstConflict,...collisions[firstConflict][0]],
    retained:first.cells.map(s => s.length), sent:first.sent, received:first.received,
    evaluations:first.lookups, refusals:first.dropped,
    trace_a0_b1:runs[1].wire};
}

export function comparisons(receipt) {
  const current = new Map(receipt.group_comparisons.rows.map(r =>
    [[r.n,r.topology,r.task,r.regime].join('/'),r]));
  const actual = [], pooled = [];
  for (const n of sizes) for (const topology of topologies) for (const task of objectives) {
    for (const regime of ['fixed_total','per_member','per_actor']) {
      const r = row(n,topology,task,regime);
      if (regime === 'per_actor') { actual.push(r); continue; }
      const baseline = current.get([n,topology,task,regime].join('/'));
      assert.ok(baseline);
      const fields = ['goal_case_answers','goal_case_answers_possible','wire_bits','delivered_bits',
        'answer_lookups','scheduled_serial_rounds'];
      assert.deepEqual([r.goal,r.possible,r.wire,r.deliveries,r.lookups,r.rounds],fields.map(k=>baseline[k]));
      assert.deepEqual(r.retained,[...baseline.retained_member_bits, baseline.retained_newcomer_bits]);
      assert.deepEqual(r.trace_a0_b1,baseline.trace_for_a0_b1);
      for (const key of ['longest_transmitted_dependency_bits','longest_goal_retained_dependency_bits',
        'member_unresolved_profile_pairs','goal_unresolved_profile_pairs_actor_sum','goal_first_collision'])
        assert.deepEqual(r[key],baseline[key]);
      if (regime === 'per_member' && r.task === 'all') pooled.push({n,topology,max_member_sent:Math.max(...r.sent)});
    }
  }
  assert.equal(current.size,128);
  const expectedAll=[[24,24,24,24],[36,28,36,36],[60,24,44,60],[120,24,64,120]];
  function score(n,topology,task) { return actual.find(r=>r.n===n && r.topology===topology && r.task===task).goal; }
  for (const [i,n] of sizes.entries()) {
    assert.deepEqual(topologies.map(t=>score(n,t,'all')),expectedAll[i]);
    for (const t of topologies) {
      assert.equal(score(n,t,'designated'),12);
      assert.equal(score(n,t,'two_teachers'),12);
      assert.equal(score(n,t,'single_teacher'),n===2 ? 4 : 12);
    }
  }
  return {baseline_rows_compared:current.size, independent_worlds_per_row:4,
    original_expanding_pool_speaker_loads:pooled, per_actor_rows:actual};
}

// Explicit alternatives for the same n=10 fixed resource envelope.
export function escapes() {
  const n = 10;
  const routesByTopology = {
    chain: publicPlan(n,'chain','all'),
    star: [...grants(n), [9,[0],1], [0,[1],0], [0,[1],1], [0,[2],0], [0,[3],0], [0,[4],0]],
    ring: [...grants(n), [9,[0],1], [0,[1],0], [0,[1],1], [1,[2],0], [9,[8],1], [2,[3],0]],
    broadcast: publicPlan(n,'broadcast','all'),
  };
  const optimal = Object.entries(routesByTopology).map(([topology,plan]) => {
    if (topology !== 'broadcast') {
      const adjacent = links(n,topology);
      for (const [src,targets] of plan) if (src >= 0) {
        assert.equal(targets.length,1); assert.ok(adjacent[src].includes(targets[0]));
      }
    }
    return row(n,topology,'all','fixed_total',plan);
  });
  assert.deepEqual(optimal.map(r=>r.goal), [32,40,40,56]);
  const early = row(n,'chain','single_teacher','fixed_total',[...grants(n),[0,[n],0]]);
  const adequate = row(n,'chain','single_teacher','fixed_total',publicPlan(n,'chain','single_teacher'),13);
  assert.deepEqual([early.goal,early.wire,adequate.goal,adequate.wire],[4,3,12,13]);
  return {every_member_attaining_routes:optimal, early_single_lesson:early, full_single_lesson_at_13:adequate};
}

export function quotaControls() {
  const n=10, members=Array.from({length:n},(_,i)=>i);
  const deliveries=[...grants(n),...[0,1,2,3].map(s=>[s,members.filter(i=>i!==s),0])];
  const attempts=[...grants(n),...Array.from({length:5},()=>[0,[n],2]),[0,[n],0]];
  const cappedReceives=row(n,'broadcast','designated','per_actor',deliveries);
  const pooledReceives=row(n,'broadcast','designated','per_member',deliveries);
  assert.equal(cappedReceives.refusals.receive_quota,1);
  assert.deepEqual([cappedReceives.received[9],pooledReceives.received[9],cappedReceives.wire,pooledReceives.wire], [4,5,5,6]);
  const cappedLookups=row(n,'chain','single_teacher','per_actor',attempts);
  const pooledLookups=row(n,'chain','single_teacher','per_member',attempts);
  assert.equal(cappedLookups.refusals.lookup_quota,1);
  assert.deepEqual([cappedLookups.evaluations[0],pooledLookups.evaluations[0],cappedLookups.goal,pooledLookups.goal],[5,6,0,4]);
  return {four_incoming_copies:{capped:cappedReceives,pooled:pooledReceives},
    five_teacher_lookups:{capped:cappedLookups,pooled:pooledLookups}};
}
