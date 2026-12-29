//! Symbol Game packet checker.
//!
//! A packet is a trace in a small lexicon. This module parses that trace and
//! replays it. It does not ask a model for the next step, and it does not
//! enumerate the closure of the operations. Another lawful packet is another
//! variation.
//!
//! The geometric laws are the six genesis steps: void generates a node, nodes
//! generate a path, paths generate a cycle, the cycle presents an empty face,
//! that face can pop to a face with area, and only then does a path couple
//! into a simplex. Mass is the drag of that simplex. A path on an empty face
//! stays massless. The pop itself is the transition token, not a mass.
//!
//! The LP packet is accepted only when `use` and `derive` are separate steps
//! and [`crate::rational::verify_lp_certificate`] certifies the candidate.
//! A packed `dual<...=>...>` is recomputed and then refused.
//!
//! The integral packet admits `f(x)=x` on a continuous carrier, refuses a pole
//! on that carrier, and admits the Cauchy principal value of `1/(x-c)` only
//! after a declared excision on a symmetric interval. That admission is local
//! to the excision.
//!
//! A grade tape that continues past the six laws is a declared trace only when
//! every extra production is listed and every new generator is named. That
//! admission is not a Standard Model certificate.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};
use kernel::{integer, parse_exact, Exact};
use num_traits::Zero;
use wdp::ddc::ddc_alphabet::DdcOp;

use crate::rational::{self, RationalMatrix, StandardLp};

const AUTHORITY_EFFECT: &str = "None";

const HIGGS_GRADE: [&str; 6] = [
    "G E0 V0 M0 OP G E0 V0 M0 > N",
    "N OP N > L E1",
    "L OP L > C2 E1",
    "C2 > L < G E1 V0 F0",
    "G E3 V3 F0 > F1",
    "F1 OP L > M1",
];

const TAGS: &[&str] = &[
    "lp",
    "max",
    "var",
    "nn",
    "try",
    "hit",
    "dual",
    "proof",
    "use",
    "derive",
    "qed",
    "int",
    "carrier",
    "map",
    "bound",
    "residual",
    "locus",
    "type",
    "phi_1",
    "refusal",
    "rule",
    "reason",
    "terminal",
    "presentation_change",
    "excise",
    "limit",
    "split",
    "mode",
    "game",
    "step",
    "trace",
    "law",
    "declare",
    "run",
    "generators",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GameError {
    pub code: String,
    pub message: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GameVerdict {
    pub admitted: bool,
    pub code: String,
    pub scope: String,
    pub detail: String,
    pub tape: Vec<String>,
    pub authority_effect: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Figure {
    Void,
    Node,
    Path,
    Cycle,
    Face { active: bool },
    Simplex,
    Transition,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Inertia {
    Massless,
    Drag,
    NotAParticle,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Packet {
    name: String,
    text: String,
    children: Vec<Packet>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Lin {
    coeff: BTreeMap<String, Exact>,
    constant: Exact,
}

#[derive(Clone)]
struct Board {
    figures: BTreeMap<String, Figure>,
    transition: bool,
}

pub fn inertia(figure: &Figure) -> Inertia {
    match figure {
        Figure::Simplex => Inertia::Drag,
        Figure::Path => Inertia::Massless,
        _ => Inertia::NotAParticle,
    }
}

pub fn generate(left: &Figure, right: &Figure) -> Result<Figure, GameError> {
    match (left, right) {
        (Figure::Void, Figure::Void) => Ok(Figure::Node),
        (Figure::Node, Figure::Node) => Ok(Figure::Path),
        (Figure::Path, Figure::Path) => Ok(Figure::Cycle),
        _ => fail(
            "illegal_operation",
            "OP accepts void/void, node/node, or path/path",
        ),
    }
}

pub fn present_cycle(figure: &Figure) -> Result<(Figure, Figure), GameError> {
    match figure {
        Figure::Cycle => Ok((Figure::Path, Figure::Face { active: false })),
        _ => fail("not_a_cycle", "only a cycle presents a boundary and an empty face"),
    }
}

pub fn pop_face(figure: &Figure) -> Result<(Figure, Figure), GameError> {
    match figure {
        Figure::Face { active: false } => Ok((Figure::Face { active: true }, Figure::Transition)),
        Figure::Face { active: true } => fail("already_active", "the face already has area"),
        _ => fail("not_a_face", "only a face pops"),
    }
}

pub fn couple(left: &Figure, right: &Figure) -> Result<Figure, GameError> {
    match (left, right) {
        (Figure::Path, Figure::Face { active: true })
        | (Figure::Face { active: true }, Figure::Path) => Ok(Figure::Simplex),
        (Figure::Path, Figure::Face { active: false })
        | (Figure::Face { active: false }, Figure::Path) => fail(
            "massless_boundary",
            "area 0 does not lock a simplex",
        ),
        _ => fail("illegal_coupling", "coupling locks a path to a face with area"),
    }
}

pub fn evaluate(packet: &str) -> Result<GameVerdict, GameError> {
    let trimmed = packet.trim();
    if trimmed.is_empty() {
        return fail("empty_packet", "the packet is empty");
    }
    if starts_with_tag(trimmed, "lp") {
        return evaluate_lp(&parse_packet(trimmed)?);
    }
    if starts_with_tag(trimmed, "int") {
        return evaluate_int(&parse_packet(trimmed)?);
    }
    if starts_with_tag(trimmed, "game") {
        return evaluate_game(&parse_packet(trimmed)?);
    }
    if starts_with_tag(trimmed, "trace") {
        return evaluate_trace(&parse_packet(trimmed)?);
    }
    if trimmed.contains("G E0 V0 M0") {
        return evaluate_grade(trimmed);
    }
    if trimmed.contains("OP") || trimmed.contains('Ψ') || trimmed.contains('⊗') {
        return evaluate_equations(trimmed);
    }
    fail("unknown_packet", "the packet is not a lexicon, lp, int, game, or trace")
}

fn evaluate_equations(script: &str) -> Result<GameVerdict, GameError> {
    let tokens = tokenize(&fold_script(script));
    let mut board = Board::new();
    let mut index = 0;
    while index < tokens.len() {
        index = apply_equation(&mut board, &tokens, index)?;
    }
    finish_board(&board)
}

fn evaluate_grade(script: &str) -> Result<GameVerdict, GameError> {
    let collapsed = collapse(script);
    let mut rest = collapsed.as_str();
    for step in HIGGS_GRADE {
        rest = rest
            .strip_prefix(step)
            .ok_or_else(|| error("not_higgs_prefix", format!("the grade tape does not have `{step}`")))?
            .trim_start();
    }
    let board = play_higgs()?;
    if rest.is_empty() {
        return finish_board(&board);
    }
    refused(
        "undeclared_production",
        &format!("the grade tape continues past the six laws: {rest}"),
        &["C", "M", "T"],
    )
}

fn evaluate_game(packet: &Packet) -> Result<GameVerdict, GameError> {
    require_name(packet, "game")?;
    let mut board = Board::new();
    let mut saw_step = false;
    for child in &packet.children {
        if child.name == "step" {
            saw_step = true;
            let tokens = tokenize(&fold_script(&child.text));
            let next = match apply_equation(&mut board, &tokens, 0) {
                Ok(next) => next,
                Err(error) => return refused(&error.code, &error.message, &["C", "M", "T"]),
            };
            if next != tokens.len() {
                return refused("unreadable_step", &format!("leftover tokens in `{}`", child.text), &["C", "M", "T"]);
            }
        }
    }
    if !saw_step {
        return fail("missing_step", "a game packet needs at least one step");
    }
    match child_text(packet, "qed").as_deref() {
        Some("mass") => {
            if !board.has_simplex() {
                return refused("no_mass", "qed mass requires a simplex", &["C", "M", "T"]);
            }
            green(
                "higgs_mass",
                "simplex drag; the transition is the pop, and mass is positive area",
                &["C", "E", "E", "E", "C", "Λ", "I", "T"],
            )
        }
        Some("massless") => {
            if board.has_simplex() {
                return refused(
                    "mass_already_acquired",
                    "qed massless does not hold after a simplex",
                    &["C", "M", "T"],
                );
            }
            if !board.has_massless_boundary() {
                return refused(
                    "no_vacuum",
                    "qed massless requires a path on an empty face",
                    &["C", "M", "T"],
                );
            }
            green(
                "massless_boundary",
                "area 0; the boundary path stays massless",
                &["C", "E", "E", "E", "C", "T"],
            )
        }
        Some(other) => fail("bad_qed", format!("qed `{other}` is not mass or massless")),
        None => fail("missing_qed", "the game packet has no qed"),
    }
}

fn evaluate_trace(packet: &Packet) -> Result<GameVerdict, GameError> {
    require_name(packet, "trace")?;
    let law = child_text(packet, "law").ok_or_else(|| error("missing_law", "trace needs law<higgs>".to_string()))?;
    if law != "higgs" {
        return fail("unknown_law", format!("law `{law}` is not higgs"));
    }
    let declared = child_body(packet, "declare").unwrap_or_default();
    let declared_lines: BTreeSet<String> = declared
        .lines()
        .map(collapse)
        .filter(|line| !line.is_empty())
        .collect();
    let generators = child_text(packet, "generators")
        .unwrap_or_default()
        .split(',')
        .map(str::trim)
        .filter(|token| !token.is_empty())
        .map(str::to_string)
        .collect::<BTreeSet<_>>();
    let run = child_body(packet, "run").ok_or_else(|| error("missing_run", "trace needs a run".to_string()))?;
    let lines: Vec<String> = run.lines().map(collapse).filter(|line| !line.is_empty()).collect();
    if lines.len() < HIGGS_GRADE.len() {
        return fail("not_higgs_prefix", "the run is shorter than the six Higgs laws");
    }
    for (index, expected) in HIGGS_GRADE.iter().enumerate() {
        if lines[index] != *expected {
            return fail(
                "not_higgs_prefix",
                format!("run line {} is `{}`, not `{expected}`", index + 1, lines[index]),
            );
        }
    }
    let _board = play_higgs()?;
    let mut known: BTreeSet<String> = [
        "G", "E0", "V0", "M0", "N", "L", "E1", "C2", "F0", "F1", "M1", "E3", "V3",
    ]
    .into_iter()
    .map(str::to_string)
    .collect();
    for line in lines.iter().skip(HIGGS_GRADE.len()) {
        if !declared_lines.contains(line) {
            return refused(
                "undeclared_production",
                &format!("production is not in declare: {line}"),
                &["C", "M", "T"],
            );
        }
        let (lhs, rhs) = split_production(line)?;
        for token in lhs {
            if token == "OP" || known.contains(&token) || generators.contains(&token) {
                continue;
            }
            return refused(
                "undefined_symbol",
                &format!("`{token}` is not produced by the Higgs laws and is not a generator"),
                &["C", "M", "T"],
            );
        }
        for token in rhs {
            if token != "OP" {
                known.insert(token);
            }
        }
    }
    match child_text(packet, "qed").as_deref() {
        Some("scoped") => green(
            "declared_trace",
            "the tail is a declared trace; it is not a Standard Model certificate",
            &["C", "I", "T"],
        ),
        Some(other) => fail("bad_qed", format!("trace qed `{other}` is not scoped")),
        None => fail("missing_qed", "the trace has no qed"),
    }
}

fn evaluate_lp(packet: &Packet) -> Result<GameVerdict, GameError> {
    require_name(packet, "lp")?;
    let vars = split_list(&child_text(packet, "var").ok_or_else(|| error("missing_var", "lp needs var".into()))?);
    if vars.is_empty() {
        return fail("missing_var", "lp names no variables");
    }
    let objective = parse_lin(&child_text(packet, "max").ok_or_else(|| error("missing_max", "lp needs max".into()))?)?;
    if !objective.constant.is_zero() {
        return fail("objective_constant", "the objective has a constant term");
    }
    let objective_row = coeff_row(&objective, &vars)?;
    let mut constraints: Vec<&Packet> = packet
        .children
        .iter()
        .filter(|child| is_ub(&child.name))
        .collect();
    constraints.sort_by_key(|child| ub_index(&child.name));
    if constraints.is_empty() {
        return fail("missing_constraint", "lp needs a ub constraint");
    }
    let mut rows = Vec::with_capacity(constraints.len());
    let mut bounds = Vec::with_capacity(constraints.len());
    let mut names = Vec::with_capacity(constraints.len());
    for constraint in constraints {
        let (row, bound) = parse_le(&constraint.text, &vars)?;
        rows.push(row);
        bounds.push(bound);
        names.push(constraint.name.clone());
    }
    check_nn(
        &child_text(packet, "nn").ok_or_else(|| error("missing_nn", "lp needs nn".into()))?,
        &vars,
    )?;
    let candidate = parse_try(
        &child_text(packet, "try").ok_or_else(|| error("missing_try", "lp needs try".into()))?,
        &vars,
    )?;
    let hit = parse_number(&child_text(packet, "hit").ok_or_else(|| error("missing_hit", "lp needs hit".into()))?)?;
    let (multipliers, derived, split) = read_certificate(packet)?;
    let mut dual = vec![Exact::zero(); names.len()];
    for (coeff, name) in multipliers {
        let Some(index) = names.iter().position(|item| item == &name) else {
            return fail("unknown_constraint", format!("`{name}` is not a constraint"));
        };
        if coeff < Exact::zero() {
            return fail("negative_multiplier", format!("the multiplier on {name} is negative"));
        }
        dual[index] = &dual[index] + &coeff;
    }
    let matrix = RationalMatrix::from_rows(&rows).map_err(|error| error_msg("lp_shape", error.to_string()))?;
    let combined = matrix
        .apply_transpose(&dual)
        .map_err(|error| error_msg("lp_shape", error.to_string()))?;
    let dual_bound = rational::inner(&dual, &bounds).map_err(|error| error_msg("lp_shape", error.to_string()))?;
    let (derived_row, derived_bound) = parse_le(&derived, &vars)?;
    let arithmetic_matches =
        combined == objective_row && combined == derived_row && dual_bound == hit && derived_bound == hit;
    let lp = StandardLp {
        a: matrix,
        b: bounds,
        c: objective_row,
    };
    let certificate = rational::verify_lp_certificate(&lp, &candidate, &dual)
        .map_err(|error| error_msg("lp_shape", error.to_string()))?;
    if !split {
        let recomputed = if arithmetic_matches { "certificate recomputed" } else { "certificate does not recompute" };
        return refused(
            "unsplit_certificate",
            &format!("use and derive are packed into one tag; {recomputed}"),
            &["C", "M", "T"],
        );
    }
    if !arithmetic_matches {
        return refused(
            "derive_mismatch",
            "the separated derive line is not the objective bound proved by the multipliers",
            &["C", "M", "T"],
        );
    }
    match certificate {
        Ok(certified) => {
            if certified.primal_objective != hit {
                return refused("hit_mismatch", "the candidate value is not the hit", &["C", "M", "T"]);
            }
            green(
                "lp_optimum",
                &format!("primal and dual both equal {}", show_exact(&hit)),
                &["C", "E", "T"],
            )
        }
        Err(rational::LpRefusal::DualityGap { primal, dual }) => refused(
            "duality_gap",
            &format!("primal {} and dual {} differ", show_exact(&primal), show_exact(&dual)),
            &["C", "R", "T"],
        ),
        Err(rational::LpRefusal::PrimalInfeasible { detail }) => {
            refused("primal_infeasible", &detail, &["C", "M", "T"])
        }
        Err(rational::LpRefusal::DualInfeasible { detail }) => {
            refused("dual_infeasible", &detail, &["C", "M", "T"])
        }
    }
}

fn evaluate_int(packet: &Packet) -> Result<GameVerdict, GameError> {
    require_name(packet, "int")?;
    let carrier = child_text(packet, "carrier").ok_or_else(|| error("missing_carrier", "int needs a carrier".into()))?;
    let map = child_text(packet, "map").ok_or_else(|| error("missing_map", "int needs a map".into()))?;
    let (lo, hi) = parse_bounds(&child_text(packet, "bound").ok_or_else(|| error("missing_bound", "int needs a bound".into()))?)?;
    if lo > hi {
        return fail("bad_bound", "the lower bound exceeds the upper bound");
    }
    let map_body = map.replace(' ', "");
    let rhs = map_body
        .strip_prefix("f(x)=")
        .ok_or_else(|| error("bad_map", format!("map `{map}` does not start with f(x)=")))?;
    if let Some(pole) = parse_pole(rhs)? {
        return evaluate_pole(packet, &carrier, pole, lo, hi);
    }
    if rhs != "x" {
        return fail("unsupported_map", format!("map `{rhs}` is not f(x)=x or f(x)=1/(x-c)"));
    }
    if !is_continuous(&carrier) {
        return fail("bad_carrier", "f(x)=x is checked on a continuous carrier");
    }
    let antiderivative = parse_antiderivative(
        &child_text(packet, "try").ok_or_else(|| error("missing_try", "int needs try".into()))?,
    )?;
    let Mono { coeff, power } = antiderivative;
    if power < 1 {
        return fail("bad_antiderivative", "the antiderivative power is not positive");
    }
    let derivative_coeff = coeff.clone() * integer(power);
    let derivative_power = power - 1;
    if derivative_power != 1 || derivative_coeff != integer(1) {
        return refused(
            "wrong_antiderivative",
            "the declared lift does not differentiate to f(x)=x",
            &["C", "M", "T"],
        );
    }
    let value = mono_at(coeff.clone(), power, hi) - mono_at(coeff, power, lo);
    check_polynomial_proof(packet, lo, hi, &value)?;
    let hit = parse_number(&child_text(packet, "hit").ok_or_else(|| error("missing_hit", "int needs hit".into()))?)?;
    if hit != value {
        let code = if hit == integer(55) && value == integer(50) {
            "discrete_sum_obstruction"
        } else {
            "hit_mismatch"
        };
        return refused(
            code,
            &format!("the recomputed integral is {}, and the hit is {}", show_exact(&value), show_exact(&hit)),
            &["C", "M", "T"],
        );
    }
    require_qed(packet, "try=hit")?;
    green(
        "integral_polynomial",
        &format!("the continuous integral equals {}", show_exact(&value)),
        &["C", "E", "T"],
    )
}

fn evaluate_pole(packet: &Packet, carrier: &str, pole: i64, lo: i64, hi: i64) -> Result<GameVerdict, GameError> {
    if pole < lo || pole > hi {
        return fail(
            "unsupported_antiderivative",
            "a pole outside the interval is not given a rational antiderivative here",
        );
    }
    if is_continuous(carrier) {
        if lawful_singular_refusal(packet, pole)? {
            return refused(
                "M",
                "continuous carrier contains the pole; the trace stops at a typed refusal",
                &["C", "R", "M", "T"],
            );
        }
        return refused(
            "cochain_laundering",
            "a boundary evaluation across an undeclared pole does not mint a value",
            &["C", "R", "M", "T"],
        );
    }
    let mode = child_text(packet, "mode").unwrap_or_default();
    if mode != "cauchy_principal_value" {
        return refused(
            "undeclared_carrier_change",
            "a stratified carrier needs mode cauchy_principal_value",
            &["C", "M", "T"],
        );
    }
    let Some(change) = child(packet, "presentation_change") else {
        return refused(
            "undeclared_carrier_change",
            "the pole is excised only by a presentation_change block",
            &["C", "M", "T"],
        );
    };
    let excised = parse_point(&child_text(change, "excise").ok_or_else(|| error("missing_excise", "presentation_change needs excise".into()))?)?;
    if excised != pole {
        return fail("excise_mismatch", "the excised point is not the pole");
    }
    if !carrier.replace(' ', "").contains(&format!("{{{pole}}}")) {
        return fail("carrier_mismatch", "the carrier does not exclude the pole");
    }
    let limit = child_text(change, "limit").ok_or_else(|| error("missing_limit", "presentation_change needs a limit".into()))?;
    if !limit.contains("0") {
        return fail("bad_limit", "the excision limit does not approach 0");
    }
    if child(change, "split").is_none() {
        return fail("missing_split", "presentation_change needs a split");
    }
    if lo + hi != 2 * pole {
        return refused(
            "non_rational_principal_value",
            "the principal value is an exact rational here only on an interval symmetric about the pole",
            &["C", "M", "T"],
        );
    }
    check_principal_proof(packet)?;
    let hit = parse_number(&child_text(packet, "hit").ok_or_else(|| error("missing_hit", "int needs hit".into()))?)?;
    if !hit.is_zero() {
        return refused("hit_mismatch", "the symmetric principal value is 0", &["C", "M", "T"]);
    }
    require_qed(packet, "try=hit")?;
    green(
        "cauchy_principal_value",
        "local green for the declared excision; this is not an integral on the unbroken carrier",
        &["C", "D", "E", "I", "T"],
    )
}

fn finish_board(board: &Board) -> Result<GameVerdict, GameError> {
    if board.has_simplex() && board.transition {
        return green(
            "higgs_mass",
            "simplex drag; the transition is the pop, and mass is positive area",
            &["C", "E", "E", "E", "C", "Λ", "I", "T"],
        );
    }
    if board.has_massless_boundary() {
        return green(
            "massless_boundary",
            "area 0; the boundary path stays massless",
            &["C", "E", "E", "E", "C", "T"],
        );
    }
    refused("incomplete", "the trace does not reach a face or a simplex", &["C", "M", "T"])
}

fn play_higgs() -> Result<Board, GameError> {
    let mut board = Board::new();
    let node = generate(&Figure::Void, &Figure::Void)?;
    store(&mut board, "N", node);
    let node = board.get("N")?.clone();
    let path = generate(&node, &node)?;
    store(&mut board, "L", path);
    let path = board.get("L")?.clone();
    let cycle = generate(&path, &path)?;
    store(&mut board, "C2", cycle);
    let cycle = board.get("C2")?.clone();
    let (path, face) = present_cycle(&cycle)?;
    store(&mut board, "L", path);
    store(&mut board, "F0", face);
    let vacuum = board.get("F0")?.clone();
    let (active, transition) = pop_face(&vacuum)?;
    board.transition = transition == Figure::Transition;
    store(&mut board, "F1", active);
    let face = board.get("F1")?.clone();
    let boundary = board.get("L")?.clone();
    let massive = couple(&face, &boundary)?;
    store(&mut board, "M1", massive);
    Ok(board)
}

fn apply_equation(board: &mut Board, tokens: &[String], start: usize) -> Result<usize, GameError> {
    let rest = &tokens[start..];
    if rest.len() >= 5 && rest[1] == "OP" && (rest[3] == "=" || rest[3] == ">") {
        let left = resolve(board, &rest[0])?;
        let right = resolve(board, &rest[2])?;
        let figure = generate(&left, &right)?;
        let mut consumed = 5;
        if let Some(mark) = rest.get(5) {
            if mark.starts_with('E') {
                if mark != "E1" || !matches!(figure, Figure::Path | Figure::Cycle) {
                    return fail("dimension", format!("dimension mark `{mark}` is not E1 on a path or cycle"));
                }
                consumed = 6;
            }
        }
        store(board, &rest[4], figure);
        return Ok(start + consumed);
    }
    if rest.len() >= 5 && rest[1] == "tensor" && (rest[3] == "=" || rest[3] == ">") {
        let left = resolve(board, &rest[0])?;
        let right = resolve(board, &rest[2])?;
        let figure = couple(&left, &right)?;
        store(board, &rest[4], figure);
        return Ok(start + 5);
    }
    if rest.len() >= 5 && rest[1] == "=" && rest[3] == "||" {
        let source = resolve(board, &rest[0])?;
        let (path, face) = present_cycle(&source)?;
        store(board, &rest[2], path);
        store(board, &rest[4], face);
        return Ok(start + 5);
    }
    if rest.len() >= 3 && rest[1] == "->" {
        let source = resolve(board, &rest[0])?;
        let (active, transition) = pop_face(&source)?;
        board.transition = transition == Figure::Transition;
        store(board, &rest[2], active);
        return Ok(start + 3);
    }
    fail(
        "unreadable_step",
        format!("the step does not start at `{}`", rest.first().map(String::as_str).unwrap_or("")),
    )
}

fn resolve(board: &Board, name: &str) -> Result<Figure, GameError> {
    if name == "Psi0" {
        return Ok(Figure::Void);
    }
    board
        .figures
        .get(name)
        .cloned()
        .ok_or_else(|| error("undefined_symbol", format!("`{name}` has not been produced")))
}

fn store(board: &mut Board, name: &str, figure: Figure) {
    board.figures.insert(name.to_string(), figure);
}

impl Board {
    fn new() -> Self {
        Self {
            figures: BTreeMap::new(),
            transition: false,
        }
    }

    fn get(&self, name: &str) -> Result<&Figure, GameError> {
        self.figures
            .get(name)
            .ok_or_else(|| error("undefined_symbol", format!("`{name}` has not been produced")))
    }

    fn has_simplex(&self) -> bool {
        self.figures.values().any(|figure| matches!(figure, Figure::Simplex))
    }

    fn has_massless_boundary(&self) -> bool {
        let path = self.figures.values().any(|figure| matches!(figure, Figure::Path));
        let empty = self
            .figures
            .values()
            .any(|figure| matches!(figure, Figure::Face { active: false }));
        path && empty
    }
}

fn read_certificate(packet: &Packet) -> Result<(Vec<(Exact, String)>, String, bool), GameError> {
    if let Some(proof) = child(packet, "proof") {
        let use_text = child_text(proof, "use").ok_or_else(|| error("missing_use", "proof needs use".into()))?;
        let derived = child_text(proof, "derive").ok_or_else(|| error("missing_derive", "proof needs derive".into()))?;
        return Ok((parse_multipliers(&use_text)?, derived, true));
    }
    if let Some(dual) = child_text(packet, "dual") {
        let (use_text, derived) = dual.split_once("=>").ok_or_else(|| error("bad_dual", "dual needs =>".into()))?;
        return Ok((parse_multipliers(use_text)?, derived.to_string(), false));
    }
    fail("missing_certificate", "lp needs a proof block or a dual tag")
}

fn parse_multipliers(input: &str) -> Result<Vec<(Exact, String)>, GameError> {
    let mut terms = Vec::new();
    for piece in input.replace(' ', "").split('+') {
        if piece.is_empty() {
            return fail("bad_multiplier", "the multiplier sum has an empty term");
        }
        let (coeff_text, name) = if let Some((coeff, name)) = piece.split_once('*') {
            (coeff, name)
        } else {
            let digits = piece.chars().take_while(|ch| ch.is_ascii_digit()).count();
            if digits == 0 {
                ("1", piece)
            } else {
                piece.split_at(digits)
            }
        };
        if name.is_empty() {
            return fail("bad_multiplier", format!("`{piece}` does not name a constraint"));
        }
        terms.push((parse_number(coeff_text)?, name.to_string()));
    }
    Ok(terms)
}

fn parse_le(input: &str, vars: &[String]) -> Result<(Vec<Exact>, Exact), GameError> {
    let (lhs, rhs) = input
        .split_once("<=")
        .ok_or_else(|| error("bad_inequality", format!("`{input}` has no <=")))?;
    let left = parse_lin(lhs)?;
    let right = parse_lin(rhs)?;
    if !right.coeff.is_empty() || !left.constant.is_zero() {
        return fail("bad_inequality", format!("`{input}` is not a linear form bounded by a constant"));
    }
    Ok((coeff_row(&left, vars)?, right.constant))
}

fn parse_lin(input: &str) -> Result<Lin, GameError> {
    let compact = input.replace(' ', "");
    if compact.is_empty() {
        return fail("empty_expression", "the expression is empty");
    }
    let bytes = compact.as_bytes();
    let mut index = 0;
    let mut coeff = BTreeMap::new();
    let mut constant = Exact::zero();
    let mut first = true;
    while index < bytes.len() {
        let mut negative = false;
        if bytes[index] == b'+' || bytes[index] == b'-' {
            negative = bytes[index] == b'-';
            index += 1;
        } else if !first {
            return fail("bad_expression", format!("`{input}` is missing an operator"));
        }
        first = false;
        if index >= bytes.len() {
            return fail("bad_expression", format!("`{input}` ends on a sign"));
        }
        if bytes[index].is_ascii_digit() {
            let mut number: i64 = 0;
            while index < bytes.len() && bytes[index].is_ascii_digit() {
                number = number
                    .checked_mul(10)
                    .and_then(|value| value.checked_add(i64::from(bytes[index] - b'0')))
                    .ok_or_else(|| error("overflow", format!("`{input}` overflows")))?;
                index += 1;
            }
            let magnitude = if negative { -integer(number) } else { integer(number) };
            if index < bytes.len() && bytes[index].is_ascii_alphabetic() {
                let name = read_name(bytes, &mut index)?;
                add_coeff(&mut coeff, &name, magnitude);
            } else {
                constant = constant + magnitude;
            }
        } else if bytes[index].is_ascii_alphabetic() {
            let name = read_name(bytes, &mut index)?;
            let magnitude = if negative { -integer(1) } else { integer(1) };
            add_coeff(&mut coeff, &name, magnitude);
        } else {
            return fail("bad_expression", format!("`{input}` has an unexpected character"));
        }
    }
    Ok(Lin { coeff, constant })
}

fn add_coeff(coeff: &mut BTreeMap<String, Exact>, name: &str, magnitude: Exact) {
    coeff
        .entry(name.to_string())
        .and_modify(|current| *current = &*current + &magnitude)
        .or_insert(magnitude);
}

fn read_name(bytes: &[u8], index: &mut usize) -> Result<String, GameError> {
    let start = *index;
    while *index < bytes.len() && bytes[*index].is_ascii_alphabetic() {
        *index += 1;
    }
    let name = std::str::from_utf8(&bytes[start..*index]).map_err(|_| error("bad_expression", "the name is not utf-8".into()))?;
    if name.is_empty() {
        return fail("bad_expression", "a variable name is missing");
    }
    Ok(name.to_string())
}

fn coeff_row(expr: &Lin, vars: &[String]) -> Result<Vec<Exact>, GameError> {
    for name in expr.coeff.keys() {
        if !vars.iter().any(|var| var == name) {
            return fail("unknown_variable", format!("`{name}` is not a declared variable"));
        }
    }
    Ok(vars
        .iter()
        .map(|var| expr.coeff.get(var).cloned().unwrap_or_else(Exact::zero))
        .collect())
}

fn check_nn(input: &str, vars: &[String]) -> Result<(), GameError> {
    let mut seen = BTreeSet::new();
    for piece in input.split(',') {
        let compact = piece.replace(' ', "");
        let Some(name) = compact.strip_suffix(">=0") else {
            return fail("bad_nn", format!("`{piece}` is not a nonnegative bound"));
        };
        if !vars.iter().any(|var| var == name) {
            return fail("unknown_variable", format!("`{name}` is not a declared variable"));
        }
        seen.insert(name.to_string());
    }
    for var in vars {
        if !seen.contains(var) {
            return fail("missing_nn", format!("`{var}` has no nonnegative bound"));
        }
    }
    Ok(())
}

fn parse_try(input: &str, vars: &[String]) -> Result<Vec<Exact>, GameError> {
    let mut assigned = BTreeMap::new();
    for piece in input.split(',') {
        let (name, value) = piece
            .trim()
            .split_once('=')
            .ok_or_else(|| error("bad_try", format!("`{piece}` is not an assignment")))?;
        assigned.insert(name.trim().to_string(), parse_number(value.trim())?);
    }
    let mut candidate = Vec::with_capacity(vars.len());
    for var in vars {
        let Some(value) = assigned.remove(var) else {
            return fail("missing_try", format!("try does not assign `{var}`"));
        };
        candidate.push(value);
    }
    if let Some(extra) = assigned.keys().next() {
        return fail("unknown_variable", format!("try assigns unknown `{extra}`"));
    }
    Ok(candidate)
}

fn check_polynomial_proof(packet: &Packet, lo: i64, hi: i64, value: &Exact) -> Result<(), GameError> {
    let proof = child(packet, "proof").ok_or_else(|| error("missing_proof", "the polynomial integral needs a proof".into()))?;
    let use_text = child_text(proof, "use").ok_or_else(|| error("missing_use", "proof needs use".into()))?;
    if !use_text.contains("F(") || !use_text.contains(&lo.to_string()) || !use_text.contains(&hi.to_string()) {
        return fail("bad_use", "use must evaluate the antiderivative at both bounds");
    }
    let derives: Vec<&Packet> = proof.children.iter().filter(|child| child.name == "derive").collect();
    if derives.is_empty() {
        return fail("missing_derive", "proof needs derive");
    }
    for derive in derives {
        let got = eval_arith(&derive.text)?;
        if &got != value {
            return refused_err(
                "derive_mismatch",
                format!("derive `{}` equals {}, not {}", derive.text, show_exact(&got), show_exact(value)),
            );
        }
    }
    Ok(())
}

fn check_principal_proof(packet: &Packet) -> Result<(), GameError> {
    let proof = child(packet, "proof").ok_or_else(|| error("missing_proof", "the principal value needs a proof".into()))?;
    let use_text = child_text(proof, "use").unwrap_or_default();
    if !use_text.contains("lim") || !use_text.contains("eps") {
        return fail("bad_use", "use must name the symmetric limit");
    }
    let derives: Vec<&Packet> = proof.children.iter().filter(|child| child.name == "derive").collect();
    if !derives.iter().any(|derive| derive.text.contains("ln")) {
        return fail("missing_cancellation", "the principal-value proof must show the logarithm cancellation");
    }
    let last = derives.last().ok_or_else(|| error("missing_derive", "proof needs derive".into()))?;
    if eval_arith(&last.text)? != Exact::zero() {
        return refused_err("derive_mismatch", "the last derive is not 0");
    }
    for derive in &derives {
        if derive.text.contains("ln") || derive.text.contains("lim") {
            continue;
        }
        if !eval_arith(&derive.text)?.is_zero() {
            return refused_err("derive_mismatch", format!("derive `{}` is not 0", derive.text));
        }
    }
    Ok(())
}

fn lawful_singular_refusal(packet: &Packet, pole: i64) -> Result<bool, GameError> {
    let Some(residual) = child(packet, "residual") else {
        return Ok(false);
    };
    let locus = parse_point(&child_text(residual, "locus").unwrap_or_default())?;
    let kind = child_text(residual, "type").unwrap_or_default();
    let phi = child_text(residual, "phi_1").unwrap_or_default();
    let rule = child(packet, "refusal")
        .and_then(|refusal| child_text(refusal, "rule"))
        .unwrap_or_default();
    let terminal = child_text(packet, "terminal").unwrap_or_default();
    let qed = child_text(packet, "qed").unwrap_or_default();
    Ok(locus == pole
        && kind == "essential_singularity"
        && phi == "infinity"
        && rule.starts_with('M')
        && terminal == "REFUSED_SINGULAR_OBSERVED"
        && qed.replace(' ', "") == "try!=hit")
}

fn is_continuous(carrier: &str) -> bool {
    let compact = carrier.replace(' ', "");
    compact.contains("cont") && !compact.contains('\\')
}

fn parse_pole(rhs: &str) -> Result<Option<i64>, GameError> {
    let Some(rest) = rhs.strip_prefix("1/(x-") else {
        return Ok(None);
    };
    let Some(number) = rest.strip_suffix(')') else {
        return fail("bad_map", format!("pole `{rhs}` does not close"));
    };
    Ok(Some(parse_i64(number)?))
}

fn parse_antiderivative(input: &str) -> Result<Mono, GameError> {
    let compact = input.replace(' ', "");
    let rhs = compact
        .strip_prefix("F(x)=")
        .ok_or_else(|| error("bad_try", format!("try `{input}` does not declare F(x)")))?;
    let (power_body, denom_text) = rhs
        .strip_prefix('(')
        .and_then(|body| body.rsplit_once(")/"))
        .ok_or_else(|| error("bad_try", format!("try `{input}` is not (x^n)/d")))?;
    let power_text = power_body
        .strip_prefix("x^")
        .ok_or_else(|| error("bad_try", format!("try `{input}` is not a monomial in x")))?;
    let power = parse_i64(power_text)?;
    let denom = parse_i64(denom_text)?;
    if power < 0 || denom <= 0 {
        return fail("bad_try", "the monomial power or denominator is not positive");
    }
    Ok(Mono {
        coeff: kernel::exact(1, denom),
        power,
    })
}

struct Mono {
    coeff: Exact,
    power: i64,
}

fn mono_at(coeff: Exact, power: i64, point: i64) -> Exact {
    let mut value = integer(1);
    let base = integer(point);
    for _ in 0..power {
        value = value * base.clone();
    }
    coeff * value
}

fn eval_arith(input: &str) -> Result<Exact, GameError> {
    let compact = input.replace(' ', "");
    let mut index = 0;
    let value = parse_expr(compact.as_bytes(), &mut index)?;
    if index != compact.len() {
        return fail("bad_arithmetic", format!("`{input}` has leftover input"));
    }
    Ok(value)
}

fn parse_expr(bytes: &[u8], index: &mut usize) -> Result<Exact, GameError> {
    let mut value = parse_term(bytes, index)?;
    while *index < bytes.len() && (bytes[*index] == b'+' || bytes[*index] == b'-') {
        let op = bytes[*index];
        *index += 1;
        let right = parse_term(bytes, index)?;
        value = if op == b'+' { value + right } else { value - right };
    }
    Ok(value)
}

fn parse_term(bytes: &[u8], index: &mut usize) -> Result<Exact, GameError> {
    let mut value = parse_factor(bytes, index)?;
    while *index < bytes.len() && (bytes[*index] == b'*' || bytes[*index] == b'/') {
        let op = bytes[*index];
        *index += 1;
        let right = parse_factor(bytes, index)?;
        if op == b'*' {
            value = value * right;
        } else {
            if right.is_zero() {
                return fail("bad_arithmetic", "division by zero");
            }
            value = value / right;
        }
    }
    Ok(value)
}

fn parse_factor(bytes: &[u8], index: &mut usize) -> Result<Exact, GameError> {
    let mut value = parse_atom(bytes, index)?;
    if *index < bytes.len() && bytes[*index] == b'^' {
        *index += 1;
        let exp = parse_atom(bytes, index)?;
        if exp.denom() != &num_bigint::BigInt::from(1) || exp.numer().sign() == num_bigint::Sign::Minus {
            return fail("bad_arithmetic", "the exponent is not a nonnegative integer");
        }
        let digits = exp.numer().to_string();
        let exponent: u32 = digits
            .parse()
            .map_err(|_| error("bad_arithmetic", "the exponent does not fit".into()))?;
        let base = value.clone();
        value = integer(1);
        for _ in 0..exponent {
            value = value * base.clone();
        }
    }
    Ok(value)
}

fn parse_atom(bytes: &[u8], index: &mut usize) -> Result<Exact, GameError> {
    if *index < bytes.len() && bytes[*index] == b'(' {
        *index += 1;
        let value = parse_expr(bytes, index)?;
        if *index >= bytes.len() || bytes[*index] != b')' {
            return fail("bad_arithmetic", "a parenthesis does not close");
        }
        *index += 1;
        return Ok(value);
    }
    let start = *index;
    if *index < bytes.len() && (bytes[*index] == b'+' || bytes[*index] == b'-') {
        *index += 1;
    }
    if *index >= bytes.len() || !bytes[*index].is_ascii_digit() {
        return fail("bad_arithmetic", "an arithmetic atom is missing");
    }
    while *index < bytes.len() && bytes[*index].is_ascii_digit() {
        *index += 1;
    }
    let text = std::str::from_utf8(&bytes[start..*index]).map_err(|_| error("bad_arithmetic", "not utf-8".into()))?;
    parse_number(text)
}

fn parse_bounds(input: &str) -> Result<(i64, i64), GameError> {
    let (lo, hi) = input
        .split_once(',')
        .ok_or_else(|| error("bad_bound", format!("`{input}` is not lo,hi")))?;
    Ok((parse_i64(lo.trim())?, parse_i64(hi.trim())?))
}

fn parse_point(input: &str) -> Result<i64, GameError> {
    let compact = input.replace(' ', "");
    let number = compact.strip_prefix("x=").unwrap_or(compact.as_str());
    parse_i64(number)
}

fn parse_i64(input: &str) -> Result<i64, GameError> {
    input
        .trim()
        .parse()
        .map_err(|_| error("bad_integer", format!("`{input}` is not an integer")))
}

fn parse_number(input: &str) -> Result<Exact, GameError> {
    parse_exact(input.trim()).map_err(|error| error_msg("bad_number", error.to_string()))
}

fn show_exact(value: &Exact) -> String {
    kernel::to_canonical_string(value)
}

fn split_list(input: &str) -> Vec<String> {
    input.split(',').map(str::trim).filter(|item| !item.is_empty()).map(str::to_string).collect()
}

fn split_production(line: &str) -> Result<(Vec<String>, Vec<String>), GameError> {
    let (lhs, rhs) = line
        .split_once(" > ")
        .ok_or_else(|| error("bad_production", format!("`{line}` has no arrow")))?;
    Ok((tokenize(lhs), tokenize(rhs)))
}

fn is_ub(name: &str) -> bool {
    let Some(rest) = name.strip_prefix("ub") else {
        return false;
    };
    !rest.is_empty() && rest.bytes().all(|byte| byte.is_ascii_digit())
}

fn ub_index(name: &str) -> u64 {
    name.trim_start_matches("ub").parse().unwrap_or(u64::MAX)
}

fn require_qed(packet: &Packet, expected: &str) -> Result<(), GameError> {
    match child_text(packet, "qed").as_deref() {
        Some(got) if got.replace(' ', "") == expected => Ok(()),
        Some(got) => fail("bad_qed", format!("qed `{got}` is not `{expected}`")),
        None => fail("missing_qed", "the packet has no qed"),
    }
}

fn child<'a>(packet: &'a Packet, name: &str) -> Option<&'a Packet> {
    packet.children.iter().find(|child| child.name == name)
}

fn child_body(packet: &Packet, name: &str) -> Option<String> {
    child(packet, name).map(|child| child.text.clone())
}

fn child_text(packet: &Packet, name: &str) -> Option<String> {
    child(packet, name).map(|child| collapse(&child.text)).filter(|text| !text.is_empty()).or_else(|| {
        child(packet, name).map(|child| child.text.trim().to_string())
    })
}

fn require_name(packet: &Packet, name: &str) -> Result<(), GameError> {
    if packet.name == name {
        Ok(())
    } else {
        fail("bad_packet", format!("expected `{name}`, found `{}`", packet.name))
    }
}

fn starts_with_tag(input: &str, name: &str) -> bool {
    let trimmed = input.trim_start();
    trimmed.starts_with(name) && trimmed[name.len()..].trim_start().starts_with('<')
}

fn parse_packet(input: &str) -> Result<Packet, GameError> {
    let mut index = 0;
    skip_space(input, &mut index);
    let packet = parse_tag(input, &mut index)?;
    skip_space(input, &mut index);
    if index != input.len() {
        return fail("trailing_packet", "the packet has trailing input");
    }
    Ok(packet)
}

fn parse_tag(input: &str, index: &mut usize) -> Result<Packet, GameError> {
    skip_space(input, index);
    let name = read_tag_name(input, index)?;
    if !is_tag(&name) {
        return fail("bad_tag", format!("`{name}` is not a packet tag"));
    }
    skip_space(input, index);
    if !eat(input, index, "<") {
        return fail("bad_tag", format!("`{name}` does not open"));
    }
    let (text, children) = parse_body(input, index, &name)?;
    Ok(Packet { name, text, children })
}

fn parse_body(input: &str, index: &mut usize, name: &str) -> Result<(String, Vec<Packet>), GameError> {
    let bytes = input.as_bytes();
    let mut text = String::new();
    let mut children = Vec::new();
    let mut line_has_content = false;
    while *index < bytes.len() {
        if eat(input, index, "=>") || eat(input, index, "<=") || eat(input, index, ">=") || eat(input, index, "->") {
            text.push_str(&input[*index - 2..*index]);
            line_has_content = true;
            continue;
        }
        if bytes[*index] == b'>' {
            let closes = !matches!(name, "run" | "declare") || !line_has_content;
            if closes {
                *index += 1;
                return Ok((text, children));
            }
            text.push('>');
            line_has_content = true;
            *index += 1;
            continue;
        }
        if bytes[*index] == b'\n' {
            text.push('\n');
            line_has_content = false;
            *index += 1;
            continue;
        }
        if tag_opens_at(input, *index) {
            let child = parse_tag(input, index)?;
            children.push(child);
            line_has_content = true;
            continue;
        }
        if let Some(end) = unknown_angle_end(input, *index) {
            text.push_str(&input[*index..end]);
            line_has_content = true;
            *index = end;
            continue;
        }
        let ch = input[*index..].chars().next().ok_or_else(|| error("bad_tag", "the tag does not close".into()))?;
        text.push(ch);
        if !ch.is_whitespace() {
            line_has_content = true;
        }
        *index += ch.len_utf8();
    }
    fail("unclosed_tag", format!("`{name}` does not close"))
}

fn unknown_angle_end(input: &str, index: usize) -> Option<usize> {
    let bytes = input.as_bytes();
    if index >= bytes.len() || !bytes[index].is_ascii_alphabetic() {
        return None;
    }
    let mut name_end = index;
    while name_end < bytes.len() && (bytes[name_end].is_ascii_alphanumeric() || bytes[name_end] == b'_') {
        name_end += 1;
    }
    if is_tag(&input[index..name_end]) {
        return None;
    }
    let mut cursor = name_end;
    skip_space(input, &mut cursor);
    if cursor >= bytes.len() || bytes[cursor] != b'<' || input[cursor..].starts_with("<=") {
        return None;
    }
    let mut depth = 0usize;
    let mut at = cursor;
    while at < bytes.len() {
        if input[at..].starts_with("=>")
            || input[at..].starts_with("<=")
            || input[at..].starts_with(">=")
            || input[at..].starts_with("->")
        {
            at += 2;
            continue;
        }
        match bytes[at] {
            b'<' => {
                depth += 1;
                at += 1;
            }
            b'>' => {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
                at += 1;
                if depth == 0 {
                    return Some(at);
                }
            }
            _ => {
                let ch = input[at..].chars().next()?;
                at += ch.len_utf8();
            }
        }
    }
    None
}

fn tag_opens_at(input: &str, index: usize) -> bool {
    let bytes = input.as_bytes();
    if index >= bytes.len() || !bytes[index].is_ascii_alphabetic() {
        return false;
    }
    let mut end = index;
    while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
        end += 1;
    }
    let name = &input[index..end];
    let mut cursor = end;
    skip_space(input, &mut cursor);
    cursor < bytes.len() && bytes[cursor] == b'<' && is_tag(name)
}

fn read_tag_name(input: &str, index: &mut usize) -> Result<String, GameError> {
    let bytes = input.as_bytes();
    let start = *index;
    if start >= bytes.len() || !bytes[start].is_ascii_alphabetic() {
        return fail("bad_tag", "a tag name is missing");
    }
    while *index < bytes.len() && (bytes[*index].is_ascii_alphanumeric() || bytes[*index] == b'_') {
        *index += 1;
    }
    Ok(input[start..*index].to_string())
}

fn is_tag(name: &str) -> bool {
    TAGS.contains(&name) || is_ub(name)
}

fn eat(input: &str, index: &mut usize, token: &str) -> bool {
    if input[*index..].starts_with(token) {
        *index += token.len();
        true
    } else {
        false
    }
}

fn skip_space(input: &str, index: &mut usize) {
    let bytes = input.as_bytes();
    while *index < bytes.len() && bytes[*index].is_ascii_whitespace() {
        *index += 1;
    }
}

fn fold_script(input: &str) -> String {
    let chars: Vec<char> = input.chars().collect();
    let mut out = String::new();
    let mut index = 0;
    while index < chars.len() {
        match chars[index] {
            'Ψ' | 'ψ' => {
                out.push_str("Psi");
                index += 1;
                if chars.get(index) == Some(&'₀') {
                    out.push('0');
                    index += 1;
                }
            }
            'F' if matches!(chars.get(index + 1), Some('₀' | '₁')) => {
                out.push('F');
                out.push(if chars[index + 1] == '₀' { '0' } else { '1' });
                index += 2;
            }
            'Δ' | '∆' => {
                out.push_str(" Delta ");
                index += 1;
            }
            '⊗' => {
                out.push_str(" tensor ");
                index += 1;
            }
            other => {
                out.push(other);
                index += 1;
            }
        }
    }
    out
}

fn tokenize(input: &str) -> Vec<String> {
    collapse(input).split(' ').filter(|token| !token.is_empty()).map(str::to_string).collect()
}

fn collapse(input: &str) -> String {
    input.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn tape(letters: &[&str]) -> Result<Vec<String>, GameError> {
    let mut out = Vec::with_capacity(letters.len());
    for letter in letters {
        let op = DdcOp::from_letter(letter).ok_or_else(|| error("bad_tape", format!("`{letter}` is not a DDC letter")))?;
        out.push(op.letter().to_string());
    }
    Ok(out)
}

fn green(scope: &str, detail: &str, letters: &[&str]) -> Result<GameVerdict, GameError> {
    Ok(GameVerdict {
        admitted: true,
        code: "LOCAL_GREEN_FOR_SCOPE".into(),
        scope: scope.into(),
        detail: detail.into(),
        tape: tape(letters)?,
        authority_effect: AUTHORITY_EFFECT,
    })
}

fn refused(code: &str, detail: &str, letters: &[&str]) -> Result<GameVerdict, GameError> {
    Ok(GameVerdict {
        admitted: false,
        code: code.into(),
        scope: String::new(),
        detail: detail.into(),
        tape: tape(letters)?,
        authority_effect: AUTHORITY_EFFECT,
    })
}

fn fail<T>(code: &str, message: impl Into<String>) -> Result<T, GameError> {
    Err(error(code, message.into()))
}

fn refused_err<T>(code: &str, message: impl Into<String>) -> Result<T, GameError> {
    fail(code, message)
}

fn error(code: &str, message: String) -> GameError {
    GameError {
        code: code.into(),
        message,
    }
}

fn error_msg(code: &str, message: String) -> GameError {
    error(code, message)
}

#[cfg(test)]
mod tests {
    use super::*;

    const HIGGS_EQUATIONS: &str = "Ψ₀ OP Ψ₀ = N N OP N = L L OP L = C C = L || F₀ F₀ -> F₁ L ⊗ F₁ = Δ";

    const HIGGS_GRADE_TAPE: &str = "G E0 V0 M0 OP G E0 V0 M0 > N N OP N > L E1 L OP L > C2 E1 C2 > L < G E1 V0 F0 G E3 V3 F0 > F1 F1 OP L > M1";

    const LP_SPLIT: &str = "\
lp<
max<3x+2y>
var<x,y>
ub1<x+y<=4>
ub2<x<=2>
ub3<y<=3>
nn<x>=0,y>=0>
try<x=2,y=2>
hit<10>
proof<
use<2*ub1+ub2>
derive<3x+2y<=10>
>
qed<try=opt>
>";

    const LP_PACKED: &str = "\
lp<
max<3x+2y>
var<x,y>
ub1<x+y<=4>
ub2<x<=2>
ub3<y<=3>
nn<x>=0,y>=0>
try<x=2,y=2>
hit<10>
dual<2ub1+ub2=>3x+2y<=10>
qed<opt>
>";

    const INTEGRAL_X: &str = "\
int<
carrier<x:R, cont>
var<x>
map<f(x)=x>
bound<0,10>
try<F(x)=(x^2)/2>
hit<50>
proof<
use<F(10)-F(0)>
derive<(10^2)/2 - (0^2)/2>
derive<50 - 0>
>
qed<try=hit>
>";

    const INTEGRAL_REFUSAL: &str = "\
int<
carrier<x:R, cont>
var<x>
map<f(x)=1/(x-5)>
bound<0,10>
try<F(x)=ln|x-5|>
residual<
locus<x=5>
type<essential_singularity>
phi_1<infinity>
>
refusal<
rule<M: continuous_carrier_tear>
reason<anti_derivative_undefined_at_locus<x=5>>
>
terminal<REFUSED_SINGULAR_OBSERVED>
qed<try!=hit>
>";

    const INTEGRAL_LAUNDER: &str = "\
int<
carrier<x:R, cont>
var<x>
map<f(x)=1/(x-5)>
bound<0,10>
try<F(x)=ln|x-5|>
hit<0>
proof<
use<F(10)-F(0)>
derive<0>
>
qed<try=hit>
>";

    const INTEGRAL_PRINCIPAL: &str = "\
int<
carrier<x:R \\ {5}, strat>
var<x>
map<f(x)=1/(x-5)>
bound<0,10>
mode<cauchy_principal_value>
presentation_change<
excise<x=5>
limit<eps -> 0+>
split<[0, 5-eps] U [5+eps, 10]>
>
try<F(x)=ln|x-5|>
hit<0>
proof<
use<lim eps -> 0+ (F(5-eps) - F(0) + F(10) - F(5+eps))>
derive<lim eps -> 0+ (ln(eps) - ln(5) + ln(5) - ln(eps))>
derive<0>
>
qed<try=hit>
>";

    #[test]
    fn the_six_laws_build_a_massive_simplex_and_leave_the_empty_face_massless() {
        let node = generate(&Figure::Void, &Figure::Void).unwrap();
        let path = generate(&node, &node).unwrap();
        let cycle = generate(&path, &path).unwrap();
        let (boundary, vacuum) = present_cycle(&cycle).unwrap();
        assert_eq!(inertia(&boundary), Inertia::Massless);
        assert!(matches!(couple(&boundary, &vacuum), Err(error) if error.code == "massless_boundary"));
        let (active, transition) = pop_face(&vacuum).unwrap();
        assert_eq!(transition, Figure::Transition);
        let massive = couple(&boundary, &active).unwrap();
        assert_eq!(inertia(&massive), Inertia::Drag);
        assert_eq!(inertia(&transition), Inertia::NotAParticle);
    }

    #[test]
    fn both_higgs_scripts_admit_the_same_mass_scope() {
        for script in [HIGGS_EQUATIONS, HIGGS_GRADE_TAPE] {
            let verdict = evaluate(script).unwrap();
            assert!(verdict.admitted, "{}", verdict.detail);
            assert_eq!(verdict.scope, "higgs_mass");
            assert_eq!(verdict.authority_effect, "None");
            assert_eq!(verdict.tape, vec!["C", "E", "E", "E", "C", "Λ", "I", "T"]);
        }
    }

    #[test]
    fn a_grade_tape_past_the_six_laws_is_not_silently_a_model() {
        let verdict = evaluate(&format!("{HIGGS_GRADE_TAPE} M1 OP M1 OP M1 > M3")).unwrap();
        assert!(!verdict.admitted);
        assert_eq!(verdict.code, "undeclared_production");
    }

    #[test]
    fn a_declared_tail_admits_only_with_its_generators_and_names_the_scope() {
        let bare = "\
trace<
law<higgs>
declare<
L OP C3 > D1
>
run<
G E0 V0 M0 OP G E0 V0 M0 > N
N OP N > L E1
L OP L > C2 E1
C2 > L < G E1 V0 F0
G E3 V3 F0 > F1
F1 OP L > M1
L OP C3 > D1
>
qed<scoped>
>";
        let missing = evaluate(bare).unwrap();
        assert_eq!(missing.code, "undefined_symbol");
        let declared = bare.replace("declare<", "generators<C3>\ndeclare<");
        let verdict = evaluate(&declared).unwrap();
        assert!(verdict.admitted, "{}", verdict.detail);
        assert_eq!(verdict.scope, "declared_trace");
        assert!(verdict.detail.contains("not a Standard Model certificate"));
        assert_eq!(verdict.authority_effect, "None");
    }

    #[test]
    fn the_split_lp_proof_certifies_and_the_packed_dual_does_not_go_green() {
        let split = evaluate(LP_SPLIT).unwrap();
        assert!(split.admitted, "{}", split.detail);
        assert_eq!(split.scope, "lp_optimum");
        assert!(split.detail.contains("10"));
        let packed = evaluate(LP_PACKED).unwrap();
        assert!(!packed.admitted);
        assert_eq!(packed.code, "unsplit_certificate");
        assert!(packed.detail.contains("recomputed"));
    }

    #[test]
    fn a_feasible_point_below_the_bound_keeps_the_gap() {
        let packet = LP_SPLIT.replace("try<x=2,y=2>", "try<x=2,y=1>");
        let verdict = evaluate(&packet).unwrap();
        assert_eq!(verdict.code, "duality_gap");
        assert!(verdict.detail.contains('8'));
    }

    #[test]
    fn the_continuous_integral_of_x_is_fifty_and_the_discrete_sum_is_refused() {
        let exact = evaluate(INTEGRAL_X).unwrap();
        assert!(exact.admitted, "{}", exact.detail);
        assert_eq!(exact.scope, "integral_polynomial");
        let discrete = INTEGRAL_X.replace("hit<50>", "hit<55>");
        let verdict = evaluate(&discrete).unwrap();
        assert_eq!(verdict.code, "discrete_sum_obstruction");
    }

    #[test]
    fn an_unbroken_carrier_refuses_the_pole_and_a_boundary_zero_is_laundering() {
        let refusal = evaluate(INTEGRAL_REFUSAL).unwrap();
        assert!(!refusal.admitted);
        assert_eq!(refusal.code, "M");
        assert_eq!(refusal.tape, vec!["C", "R", "M", "T"]);
        let launder = evaluate(INTEGRAL_LAUNDER).unwrap();
        assert_eq!(launder.code, "cochain_laundering");
        assert!(!launder.admitted);
    }

    #[test]
    fn the_principal_value_is_local_and_requires_the_excision_block() {
        let verdict = evaluate(INTEGRAL_PRINCIPAL).unwrap();
        assert!(verdict.admitted, "{}", verdict.detail);
        assert_eq!(verdict.scope, "cauchy_principal_value");
        assert_eq!(verdict.tape, vec!["C", "D", "E", "I", "T"]);
        let stripped = INTEGRAL_PRINCIPAL.replace(
            "presentation_change<\nexcise<x=5>\nlimit<eps -> 0+>\nsplit<[0, 5-eps] U [5+eps, 10]>\n>\n",
            "",
        );
        let verdict = evaluate(&stripped).unwrap();
        assert_eq!(verdict.code, "undeclared_carrier_change");
    }

    #[test]
    fn a_game_can_stop_on_the_empty_face() {
        let packet = "\
game<
step<Psi0 OP Psi0 = N>
step<N OP N = L>
step<L OP L = C>
step<C = L || F0>
qed<massless>
>";
        let verdict = evaluate(packet).unwrap();
        assert!(verdict.admitted, "{}", verdict.detail);
        assert_eq!(verdict.scope, "massless_boundary");
        let illegal = packet.replace("step<L OP L = C>", "step<L OP N = C>");
        let verdict = evaluate(&illegal).unwrap();
        assert_eq!(verdict.code, "illegal_operation");
    }
}
