//! Statement mutations of PauliStrings that must fail to compile.
//!
//! Each mutation changes a theorem statement, a hypothesis or a fixture so that the statement
//! becomes false. A mutation that still compiles means the theorem did not carry the content it
//! claims. Gated like the other real-Lean mutation tests. The module has no imports; each copy is
//! compiled with `lake env lean`, so the module itself need not be a build root.
//!
//! Every mutation names the declaration where the first compile error must land, and how its
//! falsity is shown:
//! * "decide": the first error is a `decide` failure in that declaration, so the kernel evaluated
//!   the mutated finite statement to false.
//! * "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False` with a
//!   counterexample; all refutations are appended to the unmutated module and must compile with
//!   no `sorry`. This shows the mutated statement is false, independently of why the mutated proof
//!   script stops.
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "lean4/WitnessedDifference/PauliStrings.lean";
const STEM: &str = "PauliStrings";

/// (label, original text, mutated text, declaration of the first error, kind)
const MUTATIONS: &[(&str, &str, &str, &str, &str)] = &[
    // label: (old, new, declaration of the first error, kind)
    (
        "M1_y_phase_wrong",
        "theorem y_eq_i_x_z : ofWord [.Y] = smul 1 (mul (ofWord [.X]) (ofWord [.Z])) := by decide",
        "theorem y_eq_i_x_z : ofWord [.Y] = smul 3 (mul (ofWord [.X]) (ofWord [.Z])) := by decide",
        "y_eq_i_x_z",
        "decide",
    ),
    (
        "M2_yx_phase_wrong",
        "    mul (ofWord [.Y]) (ofWord [.X]) = smul 3 (ofWord [.Z]) := by decide",
        "    mul (ofWord [.Y]) (ofWord [.X]) = smul 1 (ofWord [.Z]) := by decide",
        "single_qubit_table",
        "decide",
    ),
    (
        "M3_swap_sign_inverted",
        "    mul b a = if symp a b then neg (mul a b) else mul a b := by",
        "    mul b a = if symp a b then mul a b else neg (mul a b) := by",
        "mul_swap",
        "refute",
    ),
    (
        "M4_act_order_reversed",
        "    act (mul a b) m = act a (act b m) := by",
        "    act (mul a b) m = act b (act a m) := by",
        "act_mul",
        "refute",
    ),
    (
        "M5_act_mul_drops_state_length",
        concat!(
            "    (m : Fin 4 × List Bool) (hm : m.2.length = n) :\n",
            "    act (mul a b) m",
        ),
        concat!(
            "    (m : Fin 4 × List Bool) :\n",
            "    act (mul a b) m",
        ),
        "act_mul",
        "refute",
    ),
    (
        "M6_faithful_drops_size",
        "theorem act_faithful (n : Nat) (a b : Pauli) (ha : Sized n a) (hb : Sized n b)",
        "theorem act_faithful (n : Nat) (a b : Pauli) (hb : Sized n b)",
        "act_faithful",
        "refute",
    ),
    (
        "M7_every_square_is_identity",
        "    mul a a = if herm a then ident n else neg (ident n) := by",
        "    mul a a = ident n := by",
        "mul_self",
        "refute",
    ),
    (
        "M8_adjoint_iff_flipped",
        "theorem adj_eq_self_iff (a : Pauli) : adj a = a ↔ herm a = true := by",
        "theorem adj_eq_self_iff (a : Pauli) : adj a = a ↔ herm a = false := by",
        "adj_eq_self_iff",
        "refute",
    ),
    (
        "M9_symp_not_additive",
        "    symp a (mul b c) = (symp a b ^^ symp a c) := by",
        "    symp a (mul b c) = (symp a b && symp a c) := by",
        "symp_mul_right",
        "refute",
    ),
    (
        "M10_iz_hermitian",
        "    herm (smul 1 (ofWord [.Z])) = false := by decide",
        "    herm (smul 1 (ofWord [.Z])) = true := by decide",
        "single_qubit_hermitian",
        "decide",
    ),
    (
        "M11_y_matrix_entry",
        "    act (ofWord [.Y]) (0, [true]) = (3, [false]) := by decide",
        "    act (ofWord [.Y]) (0, [true]) = (1, [false]) := by decide",
        "y_matrix",
        "decide",
    ),
    (
        "M12_string_is_own_negative",
        "theorem anticommute_ne (a : Pauli) : a ≠ neg a := by",
        "theorem anticommute_ne (a : Pauli) : a = neg a := by",
        "anticommute_ne",
        "refute",
    ),
    (
        "M13_assoc_drops_first_size",
        "theorem mul_assoc (n : Nat) (a b c : Pauli) (ha : Sized n a) (hb : Sized n b)\n",
        "theorem mul_assoc (n : Nat) (a b c : Pauli) (hb : Sized n b)\n",
        "mul_assoc",
        "refute",
    ),
    (
        "M14_assoc_drops_middle_size",
        "theorem mul_assoc (n : Nat) (a b c : Pauli) (ha : Sized n a) (hb : Sized n b)\n",
        "theorem mul_assoc (n : Nat) (a b c : Pauli) (ha : Sized n a)\n",
        "mul_assoc",
        "refute",
    ),
    (
        "M15_assoc_drops_last_size",
        "    (hc : Sized n c) : mul (mul a b) c = mul a (mul b c) := by",
        "    : mul (mul a b) c = mul a (mul b c) := by",
        "mul_assoc",
        "refute",
    ),
    (
        "M16_left_identity_drops_size",
        "theorem mul_ident_left (n : Nat) (a : Pauli) (ha : Sized n a) : mul (ident n) a = a := by",
        "theorem mul_ident_left (n : Nat) (a : Pauli) : mul (ident n) a = a := by",
        "mul_ident_left",
        "refute",
    ),
    (
        "M17_right_identity_drops_size",
        "theorem mul_ident_right (n : Nat) (a : Pauli) (ha : Sized n a) : mul a (ident n) = a := by",
        "theorem mul_ident_right (n : Nat) (a : Pauli) : mul a (ident n) = a := by",
        "mul_ident_right",
        "refute",
    ),
    (
        "M18_symp_left_not_additive",
        "    symp (mul a b) c = (symp a c ^^ symp b c) := by",
        "    symp (mul a b) c = (symp a c && symp b c) := by",
        "symp_mul_left",
        "refute",
    ),
    (
        "M19_commute_when_symp_true",
        "theorem commute_of_symp_false {a b : Pauli} (h : symp a b = false) : mul b a = mul a b := by",
        "theorem commute_of_symp_false {a b : Pauli} (h : symp a b = true) : mul b a = mul a b := by",
        "commute_of_symp_false",
        "refute",
    ),
    (
        "M20_faithful_drops_second_size",
        "theorem act_faithful (n : Nat) (a b : Pauli) (ha : Sized n a) (hb : Sized n b)\n",
        "theorem act_faithful (n : Nat) (a b : Pauli) (ha : Sized n a)\n",
        "act_faithful",
        "refute",
    ),
    (
        "M21_pinned_product_phase",
        "    mul (ofWord [.X, .Z]) (ofWord [.Z, .Y]) = ⟨3, [true, true], [true, false]⟩ ∧",
        "    mul (ofWord [.X, .Z]) (ofWord [.Z, .Y]) = ⟨1, [true, true], [true, false]⟩ ∧",
        "carrier_fixtures",
        "decide",
    ),
    (
        "M22_negative_acts_as_i",
        "    act (neg a) m = ((act a m).1 + 2, (act a m).2) := by",
        "    act (neg a) m = ((act a m).1 + 1, (act a m).2) := by",
        "act_neg",
        "refute",
    ),
];

// Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
/// (label, `example (H : <mutated statement>) : False`, checked on the unmutated module)
const REFUTATIONS: &[(&str, &str)] = &[
    (
        "M3_swap_sign_inverted",
        concat!(
            "\n",
            "example (H : ∀ a b : Pauli, mul b a = if symp a b then mul a b else neg (mul a b)) : False := by\n",
            "  have := H (ofWord [.X]) (ofWord [.Z])\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M4_act_order_reversed",
        concat!(
            "\n",
            "example (H : ∀ (n : Nat) (a b : Pauli) (ha : Sized n a) (hb : Sized n b)\n",
            "    (m : Fin 4 × List Bool) (hm : m.2.length = n), act (mul a b) m = act b (act a m)) :\n",
            "    False := by\n",
            "  have := H 1 (ofWord [.X]) (ofWord [.Z]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (0, [false]) rfl\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M5_act_mul_drops_state_length",
        concat!(
            "\n",
            "example (H : ∀ (n : Nat) (a b : Pauli) (ha : Sized n a) (hb : Sized n b)\n",
            "    (m : Fin 4 × List Bool), act (mul a b) m = act a (act b m)) : False := by\n",
            "  have := H 1 (ofWord [.Z]) (ofWord [.X]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (0, [])\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M6_faithful_drops_size",
        concat!(
            "\n",
            "example (H : ∀ (n : Nat) (a b : Pauli) (hb : Sized n b),\n",
            "    (∀ m : Fin 4 × List Bool, m.2.length = n → act a m = act b m) → a = b) : False := by\n",
            "  have := H 1 ⟨0, [false, true], [false]⟩ ⟨0, [false], [false]⟩ ⟨rfl, rfl⟩ (by\n",
            "    intro m hm\n",
            "    obtain ⟨q, c⟩ := m\n",
            "    match c, hm with\n",
            "    | [b], _ => cases b <;> rfl)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M7_every_square_is_identity",
        concat!(
            "\n",
            "example (H : ∀ (n : Nat) (a : Pauli) (ha : Sized n a), mul a a = ident n) : False := by\n",
            "  have := H 1 (smul 1 (ofWord [.Z])) ⟨rfl, rfl⟩\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M8_adjoint_iff_flipped",
        concat!(
            "\n",
            "example (H : ∀ a : Pauli, adj a = a ↔ herm a = false) : False := by\n",
            "  have := (H (ofWord [.X])).1 (by decide)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M9_symp_not_additive",
        concat!(
            "\n",
            "example (H : ∀ (n : Nat) (a b c : Pauli) (hb : Sized n b) (hc : Sized n c),\n",
            "    symp a (mul b c) = (symp a b && symp a c)) : False := by\n",
            "  have := H 1 (ofWord [.X]) (ofWord [.Z]) (ofWord [.I]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M12_string_is_own_negative",
        concat!(
            "\n",
            "example (H : ∀ a : Pauli, a = neg a) : False := by\n",
            "  have := H (ident 0)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M13_assoc_drops_first_size",
        concat!(
            "\n",
            "example (H : ∀ (n : Nat) (a b c : Pauli) (hb : Sized n b) (hc : Sized n c),\n",
            "    mul (mul a b) c = mul a (mul b c)) : False := by\n",
            "  have := H 1 ⟨0, [false], []⟩ ⟨0, [false], [true]⟩ ⟨0, [true], [false]⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M14_assoc_drops_middle_size",
        concat!(
            "\n",
            "example (H : ∀ (n : Nat) (a b c : Pauli) (ha : Sized n a) (hc : Sized n c),\n",
            "    mul (mul a b) c = mul a (mul b c)) : False := by\n",
            "  have := H 1 ⟨0, [false], [true]⟩ ⟨0, [true], []⟩ ⟨0, [true], [false]⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M15_assoc_drops_last_size",
        concat!(
            "\n",
            "example (H : ∀ (n : Nat) (a b c : Pauli) (ha : Sized n a) (hb : Sized n b),\n",
            "    mul (mul a b) c = mul a (mul b c)) : False := by\n",
            "  have := H 1 ⟨0, [false], [true]⟩ ⟨0, [true], [false]⟩ ⟨0, [], []⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M16_left_identity_drops_size",
        concat!(
            "\n",
            "example (H : ∀ (n : Nat) (a : Pauli), mul (ident n) a = a) : False := by\n",
            "  have := H 0 ⟨0, [true], []⟩\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M17_right_identity_drops_size",
        concat!(
            "\n",
            "example (H : ∀ (n : Nat) (a : Pauli), mul a (ident n) = a) : False := by\n",
            "  have := H 0 ⟨0, [true], []⟩\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M18_symp_left_not_additive",
        concat!(
            "\n",
            "example (H : ∀ (n : Nat) (a b c : Pauli) (ha : Sized n a) (hb : Sized n b),\n",
            "    symp (mul a b) c = (symp a c && symp b c)) : False := by\n",
            "  have := H 1 (ofWord [.X]) (ofWord [.I]) (ofWord [.Z]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M19_commute_when_symp_true",
        concat!(
            "\n",
            "example (H : ∀ {a b : Pauli}, symp a b = true → mul b a = mul a b) : False := by\n",
            "  have := @H (ofWord [.X]) (ofWord [.Z]) (by decide)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M20_faithful_drops_second_size",
        concat!(
            "\n",
            "example (H : ∀ (n : Nat) (a b : Pauli) (ha : Sized n a),\n",
            "    (∀ m : Fin 4 × List Bool, m.2.length = n → act a m = act b m) → a = b) : False := by\n",
            "  have := H 1 ⟨0, [false], [false]⟩ ⟨0, [false, true], [false]⟩ ⟨rfl, rfl⟩ (by\n",
            "    intro m hm\n",
            "    obtain ⟨q, c⟩ := m\n",
            "    match c, hm with\n",
            "    | [b], _ => cases b <;> rfl)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M22_negative_acts_as_i",
        concat!(
            "\n",
            "example (H : ∀ (a : Pauli) (m : Fin 4 × List Bool),\n",
            "    act (neg a) m = ((act a m).1 + 1, (act a m).2)) : False := by\n",
            "  have := H (ident 0) (0, [])\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
];

const KEYWORDS: &[&str] = &["theorem", "def", "abbrev", "example", "instance", "structure", "@[reducible] def"];
const NAMESPACE_END: &str = "end WitnessedDifference.PauliStrings";

fn cfg() -> lm::Config {
    lm::Config::lake(SOURCE, STEM, Some(900))
}

/// Needs no compiler: every mutation site is present exactly once in the unmutated source.
#[test]
fn mutation_sites_occur_exactly_once() {
    let sites: Vec<(&str, &str)> = MUTATIONS.iter().map(|m| (m.0, m.1)).collect();
    lm::assert_sites_unique(SOURCE, &sites);
}

#[test]
fn test_original_compiles() {
    if lm::enabled() {
        lm::assert_original_compiles(&cfg());
    }
}

/// Needs no compiler.
#[test]
fn test_every_refute_mutation_has_a_refutation() {
    assert!(MUTATIONS.len() >= 6);
    lm::assert_refute_bookkeeping(MUTATIONS, REFUTATIONS);
}

#[test]
fn test_refutations_compile() {
    if lm::enabled() {
        lm::assert_refutations_compile(&cfg(), NAMESPACE_END, REFUTATIONS);
    }
}

#[test]
fn test_mutations_fail_at_the_mutated_statement() {
    if lm::enabled() {
        lm::assert_fail_at_statement(&cfg(), MUTATIONS, KEYWORDS);
    }
}
