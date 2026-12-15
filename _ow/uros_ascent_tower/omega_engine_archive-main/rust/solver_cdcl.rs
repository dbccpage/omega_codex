#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Literal(i32);

impl Literal {
    pub fn positive(var: u32) -> Self {
        debug_assert!(var > 0, "Variable index must be > 0");
        Self(var as i32)
    }

    pub fn negative(var: u32) -> Self {
        debug_assert!(var > 0, "Variable index must be > 0");
        Self(-(var as i32))
    }

    pub fn var(self) -> u32 {
        self.0.unsigned_abs()
    }

    pub fn is_positive(self) -> bool {
        self.0 > 0
    }

    pub fn negated(self) -> Self {
        Self(-self.0)
    }

    /// Index into arrays: maps literal to 0-based index.
    /// Positive var v → 2*(v-1), Negative var v → 2*(v-1)+1
    fn watch_index(self) -> usize {
        let v = self.var() as usize;
        match self.is_positive() {
            true => 2 * (v - 1),
            false => 2 * (v - 1) + 1,
        }
    }
}

// ============================================================================
// Helper Functions
// ============================================================================

/// Standard Luby sequence generator for restart intervals.
fn luby(mut i: u32) -> f64 {
    let mut size = 1;
    let mut seq = 0;
    while size < i + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    while size - 1 != i {
        size = (size - 1) / 2;
        seq -= 1;
        i %= size;
    }
    (1 << seq) as f64
}

// ============================================================================
// Clause — a disjunction of literals
// ============================================================================

pub type ClauseId = usize;

#[derive(Debug, Clone)]
pub struct Clause {
    pub literals: Vec<Literal>,
    /// Literal Block Distance (LBD) — number of distinct decision levels in the clause.
    /// Lower LBD = more "glue"-like = more useful learned clause.
    pub lbd: u32,
    /// Whether this clause was learned (vs original problem clause)
    pub is_learned: bool,
    /// Whether this clause is active (false if marked for deletion)
    pub active: bool,
}

impl Clause {
    pub fn new(literals: Vec<Literal>) -> Self {
        Self {
            literals,
            lbd: 0,
            is_learned: false,
            active: true,
        }
    }

    pub fn learned(literals: Vec<Literal>, lbd: u32) -> Self {
        Self {
            literals,
            lbd,
            is_learned: true,
            active: true,
        }
    }

    pub fn len(&self) -> usize {
        self.literals.len()
    }

    pub fn is_empty(&self) -> bool {
        self.literals.is_empty()
    }
}

// ============================================================================
// Assignment — the value + metadata for a variable
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LBool {
    True,
    False,
    Undef,
}

#[derive(Debug, Clone, Copy)]
struct VarInfo {
    value: LBool,
    decision_level: u32,
    /// Which clause forced this assignment (None = decision variable)
    reason: Option<ClauseId>,
    /// Position in the trail
    trail_index: usize,
    /// VSIDS activity score
    activity: f64,
}

impl Default for VarInfo {
    fn default() -> Self {
        Self {
            value: LBool::Undef,
            decision_level: 0,
            reason: None,
            trail_index: 0,
            activity: 0.0,
        }
    }
}

// ============================================================================
// CdclSolver — the main CDCL engine
// ============================================================================

/// SAT result from the CDCL solver.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SatResult {
    /// Satisfiable — contains the satisfying assignment (1-indexed: result[v] = true/false)
    Sat(Vec<bool>),
    /// Unsatisfiable — no assignment exists
    Unsat,
}

/// CDCL solver configuration.
#[derive(Debug, Clone)]
pub struct CdclConfig {
    /// Maximum number of learned clauses before cleanup
    pub max_learned: usize,
    /// VSIDS activity decay factor (0.95 typical)
    pub var_decay: f64,
    /// Maximum conflicts before restart
    pub restart_threshold: u64,
    /// Restart growth factor (Luby sequence multiplier)
    pub restart_multiplier: f64,
}

impl Default for CdclConfig {
    fn default() -> Self {
        Self {
            max_learned: 10_000,
            var_decay: 0.95,
            restart_threshold: 100,
            restart_multiplier: 1.5,
        }
    }
}

/// The CDCL solver state.
pub struct CdclSolver {
    /// Number of variables
    num_vars: u32,
    /// Clause database (original + learned)
    clauses: Vec<Clause>,
    /// Watch lists: for each literal, which clauses watch it
    /// Indexed by Literal::watch_index()
    watches: Vec<Vec<ClauseId>>,
    /// Variable information (1-indexed, index 0 unused)
    vars: Vec<VarInfo>,
    /// Saved polarity phases for phase saving upon restarts
    saved_phases: Vec<LBool>,
    /// Assignment trail (ordered sequence of assigned literals)
    trail: Vec<Literal>,
    /// Trail position markers for each decision level
    trail_lim: Vec<usize>,
    /// Pointer to the next literal in the trail to propagate
    prop_head: usize,
    /// Current decision level
    decision_level: u32,
    /// Total conflicts encountered
    conflicts: u64,
    /// Restart count for Luby sequence
    restart_count: u32,
    /// Unit learned clauses that are explicitly stored to preserve propagation power
    pub unit_clauses: Vec<Literal>,
    /// Configuration
    config: CdclConfig,
    /// VSIDS bump amount
    var_inc: f64,
    /// Whether the solver is in an OK state (false if trivial UNSAT detected during setup)
    pub ok: bool,
}

impl CdclSolver {
    /// Create a new CDCL solver for `num_vars` variables.
    pub fn new(num_vars: u32, config: CdclConfig) -> Self {
        let watch_size = 2 * num_vars as usize;
        Self {
            num_vars,
            clauses: Vec::new(),
            watches: (0..watch_size).map(|_| Vec::new()).collect(),
            vars: (0..=num_vars).map(|_| VarInfo::default()).collect(),
            saved_phases: (0..=num_vars).map(|_| LBool::Undef).collect(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            prop_head: 0,
            decision_level: 0,
            conflicts: 0,
            restart_count: 0,
            unit_clauses: Vec::new(),
            config,
            var_inc: 1.0,
            ok: true,
        }
    }

    /// Add a clause to the database. Returns the clause ID.
    pub fn add_clause(&mut self, literals: Vec<Literal>) -> Option<ClauseId> {
        match literals.len() {
            0 => None, // Empty clause = immediate UNSAT (handled at solve level)
            1 => {
                let lit = literals[0];
                match self.lit_value(lit) {
                    LBool::True => {} // Already satisfied
                    LBool::False => {
                        self.ok = false; // Conflicting unit clause
                    }
                    LBool::Undef => self.enqueue(lit, None),
                }
                None
            }
            _ => {
                let clause = Clause::new(literals);
                let cid = self.clauses.len();
                // Watch the first two literals
                let w0 = clause.literals[0].watch_index();
                let w1 = clause.literals[1].watch_index();
                self.clauses.push(clause);
                self.watches[w0].push(cid);
                self.watches[w1].push(cid);
                Some(cid)
            }
        }
    }

    /// The value of a literal under the current assignment.
    fn lit_value(&self, lit: Literal) -> LBool {
        let var_val = self.vars[lit.var() as usize].value;
        match (var_val, lit.is_positive()) {
            (LBool::True, true) | (LBool::False, false) => LBool::True,
            (LBool::False, true) | (LBool::True, false) => LBool::False,
            (LBool::Undef, _) => LBool::Undef,
        }
    }

    /// Assign a literal and record the reason.
    fn enqueue(&mut self, lit: Literal, reason: Option<ClauseId>) {
        let v = lit.var() as usize;
        debug_assert!(
            self.vars[v].value == LBool::Undef,
            "Variable {} already assigned",
            v
        );
        self.vars[v].value = match lit.is_positive() {
            true => LBool::True,
            false => LBool::False,
        };
        self.vars[v].decision_level = self.decision_level;
        self.vars[v].reason = reason;
        self.vars[v].trail_index = self.trail.len();
        self.trail.push(lit);
    }

    /// Two-watched-literal unit propagation.
    /// Returns `None` if no conflict, or `Some(clause_id)` if a conflict clause is found.
    fn propagate(&mut self) -> Option<ClauseId> {
        // Process newly assigned literals
        while self.prop_head < self.trail.len() {
            let p = self.trail[self.prop_head];
            self.prop_head += 1;

            // We need to update watches for the negation of p
            // (clauses watching ¬p may become unit or conflict)
            let false_lit = p.negated();
            let watch_idx = false_lit.watch_index();

            // Take the watch list to avoid borrow issues
            let watch_list = std::mem::take(&mut self.watches[watch_idx]);
            let mut new_watch_list = Vec::with_capacity(watch_list.len());

            let mut conflict = None;

            watch_list.iter().copied().for_each(|cid| {
                if conflict.is_some() {
                    // Already found a conflict, keep remaining watches
                    new_watch_list.push(cid);
                    return;
                }

                let clause = &self.clauses[cid];
                if !clause.active {
                    // Dead clause, drop it from watches silently
                    return;
                }

                let lits = &clause.literals;

                // Make sure false_lit is at position 1 (swap if at position 0)
                let pos = lits.iter().position(|&l| l == false_lit);
                match pos {
                    Some(0) => {
                        // Swap literals[0] and literals[1] so false_lit is at [1]
                        // (We need mutable access for the swap)
                        let clause_mut = &mut self.clauses[cid];
                        clause_mut.literals.swap(0, 1);
                    }
                    Some(1) => {} // Already at position 1
                    _ => {
                        // Literal not in clause (shouldn't happen with correct watches)
                        new_watch_list.push(cid);
                        return;
                    }
                }

                let first_lit = self.clauses[cid].literals[0];

                // If first literal is true, clause is satisfied — keep watch
                if self.lit_value(first_lit) == LBool::True {
                    new_watch_list.push(cid);
                    return;
                }

                // Look for a new literal to watch (replacing position 1)
                let clause_lits = &self.clauses[cid].literals;
                let replacement = (2..clause_lits.len())
                    .find(|&i| self.lit_value(clause_lits[i]) != LBool::False);

                match replacement {
                    Some(new_pos) => {
                        // Found a non-false literal — swap it into position 1 and watch it
                        let new_lit = self.clauses[cid].literals[new_pos];
                        self.clauses[cid].literals.swap(1, new_pos);
                        self.watches[new_lit.watch_index()].push(cid);
                        // Don't add cid to new_watch_list (it's now watched elsewhere)
                    }
                    None => {
                        // All other literals are false
                        new_watch_list.push(cid);
                        match self.lit_value(first_lit) {
                            LBool::False => {
                                // Conflict: all literals in clause are false
                                conflict = Some(cid);
                            }
                            LBool::Undef => {
                                // Unit clause: first_lit is the only unassigned literal
                                self.enqueue(first_lit, Some(cid));
                            }
                            LBool::True => {
                                // Already satisfied
                            }
                        }
                    }
                }
            });

            self.watches[watch_idx] = new_watch_list;

            if let Some(cid) = conflict {
                return Some(cid);
            }
        }

        None // No conflict
    }

    /// 1-UIP conflict analysis.
    /// Returns the learned clause and the backjump level.
    fn analyze_conflict(&mut self, conflict_clause: ClauseId) -> (Vec<Literal>, u32) {
        let mut seen = vec![false; (self.num_vars + 1) as usize];
        let mut counter = 0u32; // Literals at current decision level not yet resolved
        let mut learned = Vec::new();
        let mut backjump_level: u32 = 0;

        // Start with conflict clause
        let mut reason_clause = Some(conflict_clause);
        let mut trail_pos = self.trail.len();

        loop {
            // Bump activity for all variables in the reason clause
            if let Some(cid) = reason_clause {
                self.clauses[cid].literals.iter().for_each(|&lit| {
                    let v = lit.var() as usize;
                    self.vars[v].activity += self.var_inc;
                });
            }

            // Resolve: add literals from reason clause
            if let Some(cid) = reason_clause {
                self.clauses[cid].literals.iter().for_each(|&lit| {
                    let v = lit.var() as usize;
                    if !seen[v] {
                        seen[v] = true;
                        if self.vars[v].decision_level == self.decision_level {
                            counter += 1;
                        } else if self.vars[v].decision_level > 0 {
                            learned.push(lit.negated());
                            backjump_level = backjump_level.max(self.vars[v].decision_level);
                        }
                    }
                });
            }

            // Walk backward on the trail to find the next literal at current level
            loop {
                trail_pos -= 1;
                let lit = self.trail[trail_pos];
                if seen[lit.var() as usize] {
                    counter -= 1;
                    if counter == 0 {
                        // This is the 1-UIP — add its negation as the asserting literal
                        learned.insert(0, lit.negated());
                        break;
                    }
                    reason_clause = self.vars[lit.var() as usize].reason;
                    break;
                }
            }

            if counter == 0 {
                break;
            }
        }

        // Decay variable activity
        self.var_inc /= self.config.var_decay;
        if self.var_inc > 1e100 {
            // Rescale to prevent overflow
            (1..=self.num_vars).for_each(|v| {
                self.vars[v as usize].activity *= 1e-100;
            });
            self.var_inc *= 1e-100;
        }

        (learned, backjump_level)
    }

    /// Backtrack to a given decision level.
    fn backtrack_to(&mut self, level: u32) {
        while self.trail.len() > self.trail_lim.get(level as usize).copied().unwrap_or(0) {
            if let Some(lit) = self.trail.pop() {
                let v = lit.var() as usize;
                self.saved_phases[v] = self.vars[v].value;
                self.vars[v].value = LBool::Undef;
                self.vars[v].reason = None;
            }
        }
        self.trail_lim.truncate(level as usize);
        self.decision_level = level;
        self.prop_head = self.prop_head.min(self.trail.len());
    }

    /// Pick the next unassigned variable using VSIDS activity ordering.
    fn pick_branching_variable(&self) -> Option<Literal> {
        let mut best_var: Option<u32> = None;
        let mut best_activity = -1.0f64;

        (1..=self.num_vars).for_each(|v| {
            if self.vars[v as usize].value == LBool::Undef
                && self.vars[v as usize].activity > best_activity
            {
                best_var = Some(v);
                best_activity = self.vars[v as usize].activity;
            }
        });

        // Default to positive polarity, but use saved phase if tracked
        best_var.map(|v| match self.saved_phases[v as usize] {
            LBool::False => Literal::negative(v),
            _ => Literal::positive(v),
        })
    }

    /// Compute LBD (Literal Block Distance) for a clause.
    fn compute_lbd(&self, literals: &[Literal]) -> u32 {
        let mut levels = std::collections::BTreeSet::new();
        literals.iter().for_each(|&lit| {
            let dl = self.vars[lit.var() as usize].decision_level;
            if dl > 0 {
                levels.insert(dl);
            }
        });
        levels.len() as u32
    }

    /// Add a learned clause and return its ID.
    fn add_learned_clause(&mut self, literals: Vec<Literal>) -> ClauseId {
        let lbd = self.compute_lbd(&literals);

        match literals.len() {
            0 => unreachable!("Empty learned clause"),
            1 => {
                // Unit learned clause: explicitly store to preserve propagation power
                self.unit_clauses.push(literals[0]);
                self.enqueue(literals[0], None);
                usize::MAX // Sentinel
            }
            _ => {
                let clause = Clause::learned(literals, lbd);
                let cid = self.clauses.len();
                let w0 = clause.literals[0].watch_index();
                let w1 = clause.literals[1].watch_index();
                self.clauses.push(clause);
                self.watches[w0].push(cid);
                self.watches[w1].push(cid);
                cid
            }
        }
    }

    /// Garbage-collect learned clauses with high LBD.
    fn reduce_learned(&mut self) {
        let learned_count = self.clauses.iter().filter(|c| c.is_learned).count();
        if learned_count <= self.config.max_learned {
            return;
        }

        // Keep half with lowest LBD
        let target = self.config.max_learned / 2;
        let mut lbd_threshold = 0u32;

        // Find the median LBD
        let mut lbds: Vec<u32> = self
            .clauses
            .iter()
            .filter(|c| c.is_learned)
            .map(|c| c.lbd)
            .collect();
        lbds.sort_unstable();
        if let Some(&median) = lbds.get(target) {
            lbd_threshold = median;
        }

        // Mark high-LBD learned clauses for removal (by deactivating them)
        (0..self.clauses.len()).for_each(|i| {
            if self.clauses[i].is_learned && self.clauses[i].lbd > lbd_threshold {
                self.clauses[i].active = false;
                self.clauses[i].literals.clear(); // Free memory
            }
        });
    }

    /// Check if all variables are assigned.
    fn all_assigned(&self) -> bool {
        (1..=self.num_vars).all(|v| self.vars[v as usize].value != LBool::Undef)
    }

    /// Extract the satisfying assignment (1-indexed vector).
    fn extract_model(&self) -> Vec<bool> {
        let mut model = vec![false; (self.num_vars + 1) as usize];
        (1..=self.num_vars).for_each(|v| {
            model[v as usize] = self.vars[v as usize].value == LBool::True;
        });
        model
    }

    // ========================================================================
    // Public API
    // ========================================================================

    /// Get the total number of conflicts encountered.
    pub fn conflict_count(&self) -> u64 {
        self.conflicts
    }

    /// Get the number of learned clauses.
    pub fn learned_clause_count(&self) -> usize {
        self.clauses.iter().filter(|c| c.is_learned).count()
    }

    /// Get the number of original clauses.
    pub fn original_clause_count(&self) -> usize {
        self.clauses.iter().filter(|c| !c.is_learned).count()
    }

    /// Run the full CDCL solve loop.
    ///
    /// Returns `Sat(model)` or `Unsat`.
    pub fn solve(&mut self) -> SatResult {
        if !self.ok {
            return SatResult::Unsat;
        }

        // Initial unit propagation
        if self.propagate().is_some() {
            return SatResult::Unsat; // Conflict at level 0 = UNSAT
        }

        let mut restart_countdown = self.config.restart_threshold;

        loop {
            // Check if all variables are assigned
            if self.all_assigned() {
                return SatResult::Sat(self.extract_model());
            }

            // Decision: pick next variable
            let decision_lit = match self.pick_branching_variable() {
                Some(lit) => lit,
                None => return SatResult::Sat(self.extract_model()),
            };

            // New decision level
            self.decision_level += 1;
            self.trail_lim.push(self.trail.len());
            self.enqueue(decision_lit, None);

            // Propagate and handle conflicts
            loop {
                match self.propagate() {
                    None => break, // No conflict — continue to next decision
                    Some(conflict_cid) => {
                        self.conflicts += 1;

                        if self.decision_level == 0 {
                            return SatResult::Unsat; // Conflict at level 0 = UNSAT
                        }

                        // Analyze conflict → learn clause + get backjump level
                        let (learned_lits, backjump_level) = self.analyze_conflict(conflict_cid);

                        // Backjump
                        self.backtrack_to(backjump_level);

                        // Add learned clause
                        let learned_cid = self.add_learned_clause(learned_lits);
                        if learned_cid != usize::MAX {
                            // The first literal of the learned clause should be unit
                            let unit_lit = self.clauses[learned_cid].literals[0];
                            if self.lit_value(unit_lit) == LBool::Undef {
                                self.enqueue(unit_lit, Some(learned_cid));
                            }
                        }

                        // Restart check
                        restart_countdown = restart_countdown.saturating_sub(1);
                        if restart_countdown == 0 {
                            self.backtrack_to(0);
                            self.restart_count += 1;
                            let l_factor = luby(self.restart_count);
                            restart_countdown =
                                (self.config.restart_threshold as f64 * l_factor) as u64;
                            self.reduce_learned();
                            break;
                        }
                    }
                }
            }
        }
    }
}

// ============================================================================
// Convenience constructor
// ============================================================================

/// Create a CdclSolver from a CNF formula.
///
/// `num_vars`: number of Boolean variables (1-indexed)
/// `clauses`: list of clauses, each a list of signed integers
///            (positive = true, negative = false, 0 not allowed)
pub fn solve_cnf(num_vars: u32, clauses: &[Vec<i32>]) -> SatResult {
    let mut solver = CdclSolver::new(num_vars, CdclConfig::default());

    clauses.iter().for_each(|clause| {
        let literals: Vec<Literal> = clause
            .iter()
            .map(|&lit| {
                debug_assert!(lit != 0, "Literal 0 is not allowed");
                match lit > 0 {
                    true => Literal::positive(lit as u32),
                    false => Literal::negative((-lit) as u32),
                }
            })
            .collect();
        solver.add_clause(literals);
    });

    solver.solve()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // Helper: create a clause from signed integers
    fn clause(lits: &[i32]) -> Vec<Literal> {
        lits.iter()
            .map(|&l| {
                if l > 0 {
                    Literal::positive(l as u32)
                } else {
                    Literal::negative((-l) as u32)
                }
            })
            .collect()
    }

    #[test]
    fn test_literal_basics() {
        let p = Literal::positive(3);
        let n = Literal::negative(3);
        assert!(p.is_positive());
        assert!(!n.is_positive());
        assert_eq!(p.var(), 3);
        assert_eq!(n.var(), 3);
        assert_eq!(p.negated(), n);
        assert_eq!(n.negated(), p);
    }

    #[test]
    fn test_trivial_sat() {
        // Single unit clause: x1
        let result = solve_cnf(1, &[vec![1]]);
        match result {
            SatResult::Sat(model) => assert!(model[1]),
            SatResult::Unsat => panic!("Should be SAT"),
        }
    }

    #[test]
    fn test_trivial_unsat() {
        // x1 AND ¬x1
        let result = solve_cnf(1, &[vec![1], vec![-1]]);
        assert_eq!(result, SatResult::Unsat);
    }

    #[test]
    fn test_two_clause_sat() {
        // (x1 ∨ x2) ∧ (¬x1 ∨ x2)
        // → x2 must be true (resolving the two clauses)
        let result = solve_cnf(2, &[vec![1, 2], vec![-1, 2]]);
        match result {
            SatResult::Sat(model) => assert!(model[2], "x2 must be true"),
            SatResult::Unsat => panic!("Should be SAT"),
        }
    }

    #[test]
    fn test_three_clause_unsat() {
        // (x1) ∧ (x2) ∧ (¬x1 ∨ ¬x2)
        // x1=T, x2=T → clause 3 = ¬T ∨ ¬T = F ∨ F = F
        let result = solve_cnf(2, &[vec![1], vec![2], vec![-1, -2]]);
        assert_eq!(result, SatResult::Unsat);
    }

    #[test]
    fn test_implication_chain() {
        // (¬x1 ∨ x2) ∧ (¬x2 ∨ x3) ∧ (x1) ∧ (¬x3)
        // x1=T → x2=T → x3=T, but ¬x3 → UNSAT
        let result = solve_cnf(3, &[vec![-1, 2], vec![-2, 3], vec![1], vec![-3]]);
        assert_eq!(result, SatResult::Unsat);
    }

    #[test]
    fn test_satisfiable_3sat() {
        // A satisfiable 3-SAT instance:
        // (x1 ∨ x2 ∨ x3) ∧ (¬x1 ∨ ¬x2 ∨ x3) ∧ (x1 ∨ ¬x2 ∨ ¬x3)
        let result = solve_cnf(3, &[vec![1, 2, 3], vec![-1, -2, 3], vec![1, -2, -3]]);
        match result {
            SatResult::Sat(model) => {
                // Verify all clauses
                assert!(model[1] || model[2] || model[3]);
                assert!(!model[1] || !model[2] || model[3]);
                assert!(model[1] || !model[2] || !model[3]);
            }
            SatResult::Unsat => panic!("Should be SAT"),
        }
    }

    #[test]
    fn test_pigeonhole_2_into_1_unsat() {
        // Pigeonhole: 2 pigeons, 1 hole
        // x1 = pigeon 1 in hole 1, x2 = pigeon 2 in hole 1
        // Each pigeon must be in a hole: (x1) ∧ (x2)
        // No two pigeons in same hole: (¬x1 ∨ ¬x2)
        let result = solve_cnf(2, &[vec![1], vec![2], vec![-1, -2]]);
        assert_eq!(result, SatResult::Unsat);
    }

    #[test]
    fn test_pigeonhole_2_into_2_sat() {
        // Pigeonhole: 2 pigeons, 2 holes
        // x_{p,h} = pigeon p in hole h
        // x1 = p1h1, x2 = p1h2, x3 = p2h1, x4 = p2h2
        // Each pigeon in at least one hole: (x1∨x2) ∧ (x3∨x4)
        // At most one pigeon per hole: (¬x1∨¬x3) ∧ (¬x2∨¬x4)
        let result = solve_cnf(4, &[vec![1, 2], vec![3, 4], vec![-1, -3], vec![-2, -4]]);
        match result {
            SatResult::Sat(model) => {
                // Verify: each pigeon somewhere
                assert!(model[1] || model[2]);
                assert!(model[3] || model[4]);
                // No shared hole
                assert!(!(model[1] && model[3]));
                assert!(!(model[2] && model[4]));
            }
            SatResult::Unsat => panic!("Should be SAT"),
        }
    }

    #[test]
    fn test_solver_learns_clauses() {
        let mut solver = CdclSolver::new(3, CdclConfig::default());
        // Simple search required that skips level-0 BCP
        // (x1 ∨ x2), (x1 ∨ ¬x2), (¬x1 ∨ x3), (¬x1 ∨ ¬x3)
        solver.add_clause(clause(&[1, 2]));
        solver.add_clause(clause(&[1, -2]));
        solver.add_clause(clause(&[-1, 3]));
        solver.add_clause(clause(&[-1, -3]));

        let result = solver.solve();
        assert_eq!(result, SatResult::Unsat);
        assert!(solver.conflict_count() >= 1);
    }

    #[test]
    fn test_empty_formula_sat() {
        // No clauses = trivially satisfiable
        let result = solve_cnf(3, &[]);
        match result {
            SatResult::Sat(model) => assert_eq!(model.len(), 4), // 1-indexed
            SatResult::Unsat => panic!("Empty formula should be SAT"),
        }
    }

    #[test]
    fn test_all_positive_units() {
        // x1 ∧ x2 ∧ x3 → should all be true
        let result = solve_cnf(3, &[vec![1], vec![2], vec![3]]);
        match result {
            SatResult::Sat(model) => {
                assert!(model[1]);
                assert!(model[2]);
                assert!(model[3]);
            }
            SatResult::Unsat => panic!("Should be SAT"),
        }
    }

    #[test]
    fn test_medium_sat_instance() {
        // A medium-sized instance with 6 variables and 10 clauses
        let clauses = vec![
            vec![1, 2, 3],
            vec![-1, -2, 3],
            vec![1, -3, 4],
            vec![-2, 4, 5],
            vec![3, -4, 6],
            vec![-1, 5, -6],
            vec![2, -5, 6],
            vec![-3, -4, -5],
            vec![1, 4, -6],
            vec![-2, 3, 6],
        ];
        let result = solve_cnf(6, &clauses);
        match result {
            SatResult::Sat(model) => {
                // Verify all clauses are satisfied
                clauses.iter().enumerate().for_each(|(i, cl)| {
                    let satisfied = cl.iter().any(|&lit| match lit > 0 {
                        true => model[lit as usize],
                        false => !model[(-lit) as usize],
                    });
                    assert!(satisfied, "Clause {} not satisfied: {:?}", i, cl);
                });
            }
            SatResult::Unsat => {
                // This might be UNSAT — verify by brute force
                let is_sat = (0u32..64).any(|bits| {
                    clauses.iter().all(|cl| {
                        cl.iter().any(|&lit| {
                            let v = lit.unsigned_abs() as u32;
                            let val = (bits >> (v - 1)) & 1 == 1;
                            match lit > 0 {
                                true => val,
                                false => !val,
                            }
                        })
                    })
                });
                assert!(!is_sat, "Solver says UNSAT but brute force found SAT");
            }
        }
    }

    #[test]
    fn test_model_verification() {
        // Random SAT instance — verify any model the solver returns
        let clauses = vec![vec![1, -2], vec![-1, 3], vec![2, -3], vec![1, 2, 3]];
        let result = solve_cnf(3, &clauses);
        match result {
            SatResult::Sat(model) => {
                clauses.iter().for_each(|cl| {
                    let satisfied = cl.iter().any(|&lit| match lit > 0 {
                        true => model[lit as usize],
                        false => !model[(-lit) as usize],
                    });
                    assert!(satisfied, "Clause not satisfied: {:?}", cl);
                });
            }
            SatResult::Unsat => panic!("Should be SAT"),
        }
    }

    #[test]
    fn test_determinism() {
        // Solving the same formula twice should yield the exact same result
        let result1 = solve_cnf(4, &[vec![1, 2], vec![3, 4], vec![-1, -3], vec![-2, -4]]);
        let result2 = solve_cnf(4, &[vec![1, 2], vec![3, 4], vec![-1, -3], vec![-2, -4]]);
        assert_eq!(result1, result2);
    }

    #[test]
    fn test_clause_deletion_watch_integrity() {
        let mut solver = CdclSolver::new(4, CdclConfig::default());
        solver.add_clause(clause(&[1, 2, 3]));
        solver.add_clause(clause(&[-1, -2, -3]));

        // Artificially learn a clause and delete it
        let learned_cid = solver.add_learned_clause(clause(&[2, 3, 4]));
        assert!(solver.clauses[learned_cid].active);

        solver.config.max_learned = 0; // Force reduction
        solver.reduce_learned();

        assert!(!solver.clauses[learned_cid].active);

        // Propagate should silently skip the inactive learned clause and not crash
        solver.enqueue(Literal::negative(2), None);
        let conflict = solver.propagate();
        assert!(conflict.is_none());
    }

    #[test]
    fn test_unit_learned_clause_storage() {
        let mut solver = CdclSolver::new(2, CdclConfig::default());
        solver.add_learned_clause(clause(&[1]));
        assert_eq!(solver.unit_clauses.len(), 1);
        assert_eq!(solver.unit_clauses[0], Literal::positive(1));
    }
}
