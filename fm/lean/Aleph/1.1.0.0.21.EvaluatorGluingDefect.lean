import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/EvaluatorGluingDefect.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Evaluator gluing defect: a three-valued defect between a global verdict and the product of two local verdicts

Source: LGGR (github.com/dbccpage/local_green_global_red_lggr) at revision
`0b026fac77076df047bcc77f2dfd6533d9e91f11`, folder
`papers/010_lggr_i_evaluated_path_kernels/lean4/`, files `01_local_green_counterexample.lean`
(`local_green_global_red_counterexample`), `02_delta_partition.lean`
(`exactly_one_defect_class`, `cancellation_not_pointwise_zero`),
`07_dashboard_insufficiency.lean` (`local_pass_count_does_not_determine_global_pass_count`),
`10_egd_zero_gate.lean` (`zero_mean_delta_does_not_force_zero_egd`),
`11_egd_decomposition.lean` (`egd_count_eq_ngd_plus_pgd`), `12_signed_defect_balance.lean`
(`global_minus_local_count_eq_pgd_minus_ngd`, `zero_signed_delta_iff_ngd_pgd_counts_balance`),
`13_two_rate_dashboard_insufficiency.lean` (`pass_rates_do_not_determine_defect_partition`),
`14_defect_moment_reconstruction.lean` (`egd_plus_delta_eq_twice_pgd_count`),
`15_ngd_exposure_decomposition.lean` (`ngd_count_le_local_pass_count`),
`16_diagnostic_quotient_sufficiency.lean` (`defect_packet_factors_through_diagnostic_dashboard_quotient`),
`18_defect_packet_one_bit_reconstruction.lean` (`defect_packet_plus_local_determines_global`),
`19_defect_kind_normal_form.lean` (`DefectKind`, `defectKind`, `defect_packet_eq_iff_defect_kind_eq`,
`defectKindWithLocal`, `defectKindWithGlobal`; the closer source of `kindOf` and the packet iffs),
`20_bool_dashboard_minimality.lean` (`bool_dashboard_cannot_be_exact_diagnostic_dashboard`),
`21_carrier_kernel_quotient.lean` (`green_mixed_forces_negative_defect`,
`green_mixed_strict_pass_gap`, `sample_green_mixed_forces_ngd`),
`22_detector_adequacy.lean` (`global_failure_count_eq_ngd_add_lrgr`,
`ngd_strictly_below_global_failure_iff_lrgr_positive`); and, from
`papers/020_lggr_ii_organizational_gluing/lean4/`, `03_non_additivity.lean`
(`three_binary_defects_sum_can_leave_binary_range`) and `05_detector_adequacy.lean`
(`zero_defect_does_not_imply_all_pass`, `aligned_local_product_forces_zero_defect`,
`aligned_validator_proxy_collapsing_detector`). This module is a Lean 4.33 core-only
reconstruction, not a copy: the legacy files depend on a Primitive-Difference import and
several of their proofs use `simp` or `Classical.choice`; the proofs here are new and constructive.

Layer: formal distinction (a three-valued defect `delta = eg - e1*e2` between a global
verdict and the product of two local verdicts) with structural countermodels (finite
dashboards that cannot see the defect). It is not an operational specification and not a
performed witnessing, and it carries no reading about organisations, institutions or
any person.

Part A (Bool core). An `EvalTriple` is three Booleans `e1 e2 eg`; the local verdict is
`loc = e1 && e2`; the defect is `delta = b2i eg - b2i loc` in `Int`.
* `delta_trichotomy`, `exactly_one_defect_class`, `lggr_triple_delta`: `delta` is in
  {-1, 0, 1}; exactly one of the kinds NGD (-1), ZDR (0), PGD (+1) holds; the triple
  (1,1,0) has `delta = -1`.
* `global_minus_local_eq_sumDelta`, `sumDelta_eq_pgd_minus_ngd`,
  `sumDelta_zero_iff_balance`: on an arbitrary list, global passes minus local passes
  equals the sum of defects equals PGD count minus NGD count; the sum is 0 iff the NGD and
  PGD counts are equal.
* `defect_kinds_partition_length`, `egd_eq_ngd_add_pgd`, `egd_eq_length_sub_zdr`,
  `egd_zero_iff_all_zdr`, `egd_add_sumDelta`, `egd_sub_sumDelta`: the nonzero-defect count
  EGD equals NGD + PGD equals length - ZDR; EGD = 0 iff every triple is ZDR;
  EGD + sum = 2 PGD and EGD - sum = 2 NGD.
* `cancellation_countermodel`: one NGD and one PGD triple give sum 0, nonzero pointwise
  defects and EGD = 2.
* `ngd_le_local_passes`, `failures_eq_ngd_add_lrgr`, `ngd_lt_failures_iff_lrgr`: NGD is at
  most the local pass count; global failures = NGD + LRGR (locally red and globally red);
  NGD < failures iff some LRGR triple exists.
* `dashboard_local_count_countermodel`, `dashboard_rates_countermodel`: samples with equal
  local pass count and different global pass count; samples of equal length with equal
  local pass count, global pass count and defect sum but different EGD.
* `delta_determined_by_diag_class`, `kind_eq_iff_delta_eq`,
  `packet_with_local_iff_diag_class`, `packet_with_global_iff_diag_class`,
  `delta_not_determine_local`, `delta_not_determine_global`,
  `delta_plus_local_determines_global`, `delta_plus_global_determines_local`: the pair
  (local verdict, global verdict) determines `delta`; `delta` alone determines neither
  verdict; `delta` with either verdict determines the other; the packet (the defect kind)
  with a verdict has equal value exactly when the diagnostic class (loc, eg) is equal.
* `three_distinct_diag_classes`, `no_bool_key_exact`, `no_three_valued_key_exact`,
  `key4_exact`: Bool-key minimum, see below.
* `three_legal_defects_leave_range`, `three_ngd_sum_leaves_range`,
  `zero_defect_not_all_pass`, `delta_zero_iff_aligned`, `aligned_forces_zero_defects`,
  `copied_validator_collapses_with_passing_peer`, `copied_validator_failing_peer`: three
  legal defects can sum outside {-1,0,1}; `delta = 0` does not force both verdicts to pass;
  `delta = 0` exactly when the local product equals the global verdict (so an aligned
  local product gives `delta = 0` on every triple, a collapsing detector); a copied
  validator with a failing peer need not collapse.

Part B (carrier mixing). `Composed` pairs a trace of each factor; `jointCarrier` applies
two carrier maps `pi1`, `pi2`; the local evaluators are `e1 o pi1`, `e2 o pi2`.
* `green_mixed_forces_negative_defect`: two composed traces in one joint-carrier class,
  one locally green, with different global verdicts: one of them has `delta = -1`.
* `green_mixed_strict_pass_gap`: on that pair, global passes are strictly fewer than local
  passes.
* `sample_green_mixed_forces_ngd`: the same inside a list of recorded traces.
* Fixtures `mixed_needs_class`, `mixed_needs_mixing`, `demo_green_mixed`.

Minimum (Bool key). TASK: key the diagnostic classes (loc, eg) exactly, that is a key `f`
with `f x = f y` iff `x` and `y` have the same class. COMPARISON CLASS: keys valued in
`Bool`, then in `Fin 3`, then in `Fin 4`. COST MEASURE: number of key values. Conclusion:
2 values do not suffice (`no_bool_key_exact`, by pigeonhole on three representatives), 3
values do not suffice (`no_three_valued_key_exact`, four classes occur), 4 values do
(`key4_exact`, for the `Fin 4`-valued `key4`). No claim is made about keys outside this class.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Bool to Int embedding `b2i` (false = 0, true = 1); defects are `Int`.
* Chosen carrier: `EvalTriple` as a three-field record of Booleans, finite samples as
  `List EvalTriple`, counts by structural recursion (`cnt`, `sumDelta`).
* `DecidableEq` on `Bool`, `Int`, `Nat` and `Fin`, used through `decide`.
* Part B: `Composed Omega1 Omega2` as a record, carrier maps and Boolean verdict maps
  supplied as arguments; evaluators are the compositions `e o pi`.
* Comparison class for the minimum: keys into `Bool`, `Fin 3`, `Fin 4` only.

Restated.
* Legacy tier 20 argues with `OmegaCore.PrimitiveDifference` zero relations and says three
  pairwise distinct classes need a non-Bool key. Here the diagnostic class is the explicit
  pair (loc, eg) and the result is sharper: all four pairs occur, so 3 values do not
  suffice either and 4 do (`key4_exact`). The Bool statement is carried unchanged.
* The legacy factorisation through a residual quotient (tiers 16, 18) is stated here as
  equality of the explicit classifiers (`delta_determined_by_diag_class`,
  `packet_with_local_iff_diag_class`) with no quotient type; the packet is the defect
  kind.
* The legacy dashboard statements use named samples; here too, as fixtures over named
  lists, not general results. Legacy tier 07 and tier 13 conjuncts are all carried
  (equal length; different EGD, NGD, PGD and ZDR counts) on the samples chosen here.
* Part B: the legacy theorem is carried with every hypothesis used (same class, local
  green on one trace, different global verdicts), and is universe-polymorphic as in the
  legacy. `jointCarrier` equality is used to transport local greenness and to place the
  forced trace in the class; the carrier maps themselves are arbitrary. The strict gap is
  stated as global passes on the pair (as Int values) strictly below local passes on the
  pair.
* The legacy global-evaluator inputs of the real-weighted reading (evaluated mass) are not
  carried; only the finite counting form is.

Left out: the Primitive-Difference quotient packaging (`ResidualQuotient`, `classOf`), the
real-weighted strict mass inequality, the remaining legacy tiers not listed in the
assignment, and any reading about organisations.

Negative fixtures: `dashboard_local_count_countermodel` and `dashboard_rates_countermodel`
(counts do not determine the global count or the partition), `cancellation_countermodel`
(zero sum without zero EGD), `delta_not_determine_local`, `delta_not_determine_global`
(`delta` alone is not a verdict), `copied_validator_failing_peer` (the peer-passing
hypothesis of the collapse is needed), `mixed_needs_class` (without a shared joint class
no negative defect is forced), `mixed_needs_mixing` (with equal global verdicts none is
forced).
-/

namespace WitnessedDifference.EvaluatorGluingDefect

universe u v w z

/-! ## Part A: Bool core -/

/-- Bool to `Nat`. -/
def b2n : Bool → Nat
  | false => 0
  | true => 1

/-- Bool to `Int`. -/
def b2i : Bool → Int
  | false => 0
  | true => 1

/-- The defect of local verdicts `a`, `b` against a global verdict `g`. -/
def dl (a b g : Bool) : Int := b2i g - b2i (a && b)

/-- Two local verdicts and one global verdict. -/
structure EvalTriple where
  e1 : Bool
  e2 : Bool
  eg : Bool

/-- The local verdict: the product of the two local verdicts. -/
def loc (t : EvalTriple) : Bool := t.e1 && t.e2

/-- The gluing defect `eg - e1*e2`. -/
def delta (t : EvalTriple) : Int := dl t.e1 t.e2 t.eg

/-- Locally green, globally red. -/
def ngd (t : EvalTriple) : Bool := loc t && !t.eg
/-- Locally red, globally green. -/
def pgd (t : EvalTriple) : Bool := !loc t && t.eg
/-- Zero defect: local product equals the global verdict. -/
def zdr (t : EvalTriple) : Bool := loc t == t.eg
/-- Locally red and globally red. -/
def lrgr (t : EvalTriple) : Bool := !loc t && !t.eg
/-- Global failure. -/
def gfail (t : EvalTriple) : Bool := !t.eg
/-- Global pass. -/
def gpass (t : EvalTriple) : Bool := t.eg
/-- Nonzero defect. -/
def nz (t : EvalTriple) : Bool := decide (delta t ≠ 0)

/-- Number of triples of a list satisfying a Boolean test. -/
def cnt (p : EvalTriple → Bool) : List EvalTriple → Nat
  | [] => 0
  | t :: l => b2n (p t) + cnt p l

/-- Sum of defects over a list. -/
def sumDelta : List EvalTriple → Int
  | [] => 0
  | t :: l => delta t + sumDelta l

/-- The nonzero-defect count EGD. -/
def egd (l : List EvalTriple) : Nat := cnt nz l

/-- A zero integer product defect at every source element supplies the product decoder. -/
theorem universal_zero_defect_factors {X : Type u} (E1 E2 EG : X → Int)
    (h : ∀ x, EG x - E1 x * E2 x = 0) :
    Aleph.Obstruction.Factors (fun x => (E1 x, E2 x)) EG :=
  ⟨fun p => p.1 * p.2, fun x => (Int.sub_eq_zero.mp (h x)).symm⟩

/-- On a singleton, the constant decoder recovers the verdict despite nonzero product defect. -/
theorem singleton_factors_despite_defect :
    Aleph.Obstruction.Factors (fun _ : Unit => ((1 : Int), (1 : Int))) (fun _ => (0 : Int)) ∧
    (0 : Int) - 1 * 1 ≠ 0 :=
  ⟨⟨fun _ => 0, fun _ => rfl⟩, by decide⟩

/-- An arbitrary integer list has zero absolute mass exactly when every entry is zero. -/
theorem abs_mass_zero_iff (l : List Int) :
    (l.map Int.natAbs).sum = 0 ↔ ∀ d ∈ l, d = 0 := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff,
      Int.natAbs_eq_zero, ih, List.forall_mem_cons]

/-- For Boolean verdicts, each nonzero defect contributes exactly one unit of mass. -/
theorem abs_delta_mass_eq_egd (l : List EvalTriple) :
    ((l.map delta).map Int.natAbs).sum = egd l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h : (delta t).natAbs = b2n (nz t) := by
      rcases t with ⟨a, b, g⟩
      cases a <;> cases b <;> cases g <;> decide
    change (delta t).natAbs + ((l.map delta).map Int.natAbs).sum = b2n (nz t) + egd l
    rw [h, ih]

#print axioms universal_zero_defect_factors
#print axioms singleton_factors_despite_defect
#print axioms abs_mass_zero_iff
#print axioms abs_delta_mass_eq_egd

theorem delta_trichotomy (t : EvalTriple) :
    delta t = -1 ∨ delta t = 0 ∨ delta t = 1 := by
  rcases t with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem exactly_one_defect_class (t : EvalTriple) :
    (ngd t = true ∧ zdr t = false ∧ pgd t = false ∧ delta t = -1) ∨
    (ngd t = false ∧ zdr t = true ∧ pgd t = false ∧ delta t = 0) ∨
    (ngd t = false ∧ zdr t = false ∧ pgd t = true ∧ delta t = 1) := by
  rcases t with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem lggr_triple_delta : delta ⟨true, true, false⟩ = -1 := by decide

theorem delta_eq_global_minus_local (t : EvalTriple) :
    delta t = (b2n t.eg : Int) - b2n (loc t) := by
  rcases t with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem delta_eq_pgd_minus_ngd (t : EvalTriple) :
    delta t = (b2n (pgd t) : Int) - b2n (ngd t) := by
  rcases t with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem kinds_partition_triple (t : EvalTriple) :
    b2n (zdr t) + b2n (ngd t) + b2n (pgd t) = 1 := by
  rcases t with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem nz_eq_ngd_add_pgd (t : EvalTriple) :
    b2n (nz t) = b2n (ngd t) + b2n (pgd t) := by
  rcases t with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem ngd_le_loc_triple (t : EvalTriple) : b2n (ngd t) ≤ b2n (loc t) := by
  rcases t with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem fail_eq_ngd_add_lrgr_triple (t : EvalTriple) :
    b2n (gfail t) = b2n (ngd t) + b2n (lrgr t) := by
  rcases t with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem delta_eq_zero_iff_zdr (t : EvalTriple) : delta t = 0 ↔ zdr t = true := by
  rcases t with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-! ### Count-gap identity and moments over arbitrary lists -/

theorem global_minus_local_eq_sumDelta (l : List EvalTriple) :
    (cnt gpass l : Int) - cnt loc l = sumDelta l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h := delta_eq_global_minus_local t
    simp only [cnt, sumDelta, gpass]
    omega

theorem sumDelta_eq_pgd_minus_ngd (l : List EvalTriple) :
    sumDelta l = (cnt pgd l : Int) - cnt ngd l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h := delta_eq_pgd_minus_ngd t
    simp only [cnt, sumDelta]
    omega

theorem sumDelta_zero_iff_balance (l : List EvalTriple) :
    sumDelta l = 0 ↔ cnt ngd l = cnt pgd l := by
  have h := sumDelta_eq_pgd_minus_ngd l
  constructor
  · intro h0
    omega
  · intro h0
    omega

theorem defect_kinds_partition_length (l : List EvalTriple) :
    cnt zdr l + cnt ngd l + cnt pgd l = l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h := kinds_partition_triple t
    simp only [cnt, List.length_cons]
    omega

theorem egd_eq_ngd_add_pgd (l : List EvalTriple) :
    egd l = cnt ngd l + cnt pgd l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h := nz_eq_ngd_add_pgd t
    unfold egd at ih ⊢
    simp only [cnt]
    omega

theorem egd_eq_length_sub_zdr (l : List EvalTriple) :
    egd l = l.length - cnt zdr l := by
  have h1 := egd_eq_ngd_add_pgd l
  have h2 := defect_kinds_partition_length l
  omega

theorem egd_zero_iff_all_zdr (l : List EvalTriple) :
    egd l = 0 ↔ ∀ t, t ∈ l → zdr t = true := by
  induction l with
  | nil =>
    exact ⟨fun _ _ h => absurd h (by intro h; cases h), fun _ => rfl⟩
  | cons t l ih =>
    have hk := kinds_partition_triple t
    have hn := nz_eq_ngd_add_pgd t
    have hd := delta_eq_zero_iff_zdr t
    constructor
    · intro h0
      have h0' : b2n (nz t) + egd l = 0 := h0
      have hz : zdr t = true := by
        have : b2n (nz t) = 0 := by omega
        revert this hd
        rcases t with ⟨a, b, c⟩
        cases a <;> cases b <;> cases c <;> decide
      intro s hs
      cases hs with
      | head => exact hz
      | tail _ hs' => exact ih.1 (by omega) s hs'
    · intro hall
      have hz : zdr t = true := hall t (List.Mem.head _)
      have h1 : b2n (nz t) = 0 := by
        revert hz
        rcases t with ⟨a, b, c⟩
        cases a <;> cases b <;> cases c <;> decide
      have h2 : egd l = 0 := ih.2 (fun s hs => hall s (List.Mem.tail _ hs))
      show b2n (nz t) + egd l = 0
      omega

theorem egd_add_sumDelta (l : List EvalTriple) :
    (egd l : Int) + sumDelta l = 2 * cnt pgd l := by
  have h1 := egd_eq_ngd_add_pgd l
  have h2 := sumDelta_eq_pgd_minus_ngd l
  omega

theorem egd_sub_sumDelta (l : List EvalTriple) :
    (egd l : Int) - sumDelta l = 2 * cnt ngd l := by
  have h1 := egd_eq_ngd_add_pgd l
  have h2 := sumDelta_eq_pgd_minus_ngd l
  omega

/-! ### Cancellation, NGD bounds -/

/-- One NGD and one PGD triple. -/
def cancelSample : List EvalTriple := [⟨true, true, false⟩, ⟨false, false, true⟩]

theorem cancellation_countermodel :
    sumDelta cancelSample = 0 ∧ (∀ t, t ∈ cancelSample → delta t ≠ 0) ∧ egd cancelSample = 2 := by
  refine ⟨by decide, ?_, by decide⟩
  intro t ht
  cases ht with
  | head => decide
  | tail _ h =>
    cases h with
    | head => decide
    | tail _ h => cases h

theorem ngd_le_local_passes (l : List EvalTriple) : cnt ngd l ≤ cnt loc l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons t l ih =>
    have h := ngd_le_loc_triple t
    simp only [cnt]
    omega

theorem failures_eq_ngd_add_lrgr (l : List EvalTriple) :
    cnt gfail l = cnt ngd l + cnt lrgr l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h := fail_eq_ngd_add_lrgr_triple t
    simp only [cnt]
    omega

theorem cnt_pos_iff (p : EvalTriple → Bool) (l : List EvalTriple) :
    0 < cnt p l ↔ ∃ t, t ∈ l ∧ p t = true := by
  induction l with
  | nil =>
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun ⟨_, h, _⟩ => by cases h⟩
  | cons t l ih =>
    constructor
    · intro h
      have h' : 0 < b2n (p t) + cnt p l := h
      cases hp : p t with
      | true => exact ⟨t, List.Mem.head _, hp⟩
      | false =>
        have h2 : 0 < cnt p l := by
          have hb : b2n false = 0 := rfl
          rw [hp] at h'
          omega
        obtain ⟨s, hs, hps⟩ := ih.1 h2
        exact ⟨s, List.Mem.tail _ hs, hps⟩
    · rintro ⟨s, hs, hps⟩
      show 0 < b2n (p t) + cnt p l
      cases hs with
      | head => rw [hps]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right _ _)
      | tail _ hs' =>
        have := ih.2 ⟨s, hs', hps⟩
        omega

theorem ngd_lt_failures_iff_lrgr (l : List EvalTriple) :
    cnt ngd l < cnt gfail l ↔ ∃ t, t ∈ l ∧ lrgr t = true := by
  have h := failures_eq_ngd_add_lrgr l
  have hp := cnt_pos_iff lrgr l
  constructor
  · intro hlt
    exact hp.1 (by omega)
  · intro hex
    have := hp.2 hex
    omega

/-! ### Dashboards that cannot see the defect (named samples) -/

def sampleA : List EvalTriple := [⟨true, true, true⟩, ⟨true, true, false⟩]
def sampleB : List EvalTriple := [⟨true, true, true⟩, ⟨true, true, true⟩]
/-- One NGD and one PGD triple, as in `cancelSample`. -/
def sampleC : List EvalTriple := cancelSample
def sampleD : List EvalTriple := [⟨true, true, true⟩, ⟨false, false, false⟩]

theorem dashboard_local_count_countermodel :
    sampleA.length = sampleB.length ∧ cnt loc sampleA = cnt loc sampleB ∧ cnt gpass sampleA ≠ cnt gpass sampleB := by
  decide

theorem dashboard_rates_countermodel :
    sampleC.length = sampleD.length ∧ cnt loc sampleC = cnt loc sampleD ∧
    cnt gpass sampleC = cnt gpass sampleD ∧ sumDelta sampleC = sumDelta sampleD ∧
    egd sampleC ≠ egd sampleD ∧ cnt ngd sampleC ≠ cnt ngd sampleD ∧
    cnt pgd sampleC ≠ cnt pgd sampleD ∧ cnt zdr sampleC ≠ cnt zdr sampleD := by
  decide

/-! ### Diagnostic packet -/

/-- The three defect kinds. -/
inductive DefectKind where
  | negative
  | zero
  | positive
  deriving DecidableEq

/-- The defect kind as a value. -/
def kindOf (t : EvalTriple) : DefectKind :=
  if delta t = -1 then DefectKind.negative
  else if delta t = 0 then DefectKind.zero else DefectKind.positive

/-- The diagnostic class: local verdict and global verdict. -/
def diagClass (t : EvalTriple) : Bool × Bool := (loc t, t.eg)

theorem delta_determined_by_diag_class {x y : EvalTriple}
    (h : diagClass x = diagClass y) : delta x = delta y := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨a', b', c'⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

theorem kind_eq_iff_delta_eq (x y : EvalTriple) :
    kindOf x = kindOf y ↔ delta x = delta y := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨a', b', c'⟩
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

theorem packet_with_local_iff_diag_class (x y : EvalTriple) :
    (kindOf x = kindOf y ∧ loc x = loc y) ↔ diagClass x = diagClass y := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨a', b', c'⟩
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

theorem packet_with_global_iff_diag_class (x y : EvalTriple) :
    (kindOf x = kindOf y ∧ x.eg = y.eg) ↔ diagClass x = diagClass y := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨a', b', c'⟩
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

theorem delta_not_determine_local :
    ∃ x y : EvalTriple, delta x = delta y ∧ loc x ≠ loc y :=
  ⟨⟨true, true, true⟩, ⟨false, false, false⟩, by decide, by decide⟩

theorem delta_not_determine_global :
    ∃ x y : EvalTriple, delta x = delta y ∧ x.eg ≠ y.eg :=
  ⟨⟨true, true, true⟩, ⟨false, false, false⟩, by decide, by decide⟩

theorem delta_plus_local_determines_global {x y : EvalTriple}
    (hd : delta x = delta y) (hl : loc x = loc y) : x.eg = y.eg := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨a', b', c'⟩
  revert hd hl
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

theorem delta_plus_global_determines_local {x y : EvalTriple}
    (hd : delta x = delta y) (hg : x.eg = y.eg) : loc x = loc y := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨a', b', c'⟩
  revert hd hg
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

/-! ### Key minimum -/

def tAllGreen : EvalTriple := ⟨true, true, true⟩
def tLggr : EvalTriple := ⟨true, true, false⟩
def tRed : EvalTriple := ⟨false, false, false⟩
def tPgd : EvalTriple := ⟨false, false, true⟩

theorem three_distinct_diag_classes :
    diagClass tAllGreen ≠ diagClass tLggr ∧ diagClass tAllGreen ≠ diagClass tRed ∧
    diagClass tLggr ≠ diagClass tRed := by
  decide

theorem pigeon_three (x y z : Bool) : x = y ∨ x = z ∨ y = z := by
  cases x <;> cases y <;> cases z <;> decide

theorem no_bool_key_exact :
    ¬ ∃ f : EvalTriple → Bool, ∀ x y, (f x = f y ↔ diagClass x = diagClass y) := by
  intro ⟨f, hf⟩
  obtain ⟨h1, h2, h3⟩ := three_distinct_diag_classes
  rcases pigeon_three (f tAllGreen) (f tLggr) (f tRed) with h | h | h
  · exact h1 ((hf _ _).1 h)
  · exact h2 ((hf _ _).1 h)
  · exact h3 ((hf _ _).1 h)

theorem pigeon_four (a b c d : Fin 3) :
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  revert a b c d
  decide

theorem four_distinct_diag_classes :
    diagClass tAllGreen ≠ diagClass tLggr ∧ diagClass tAllGreen ≠ diagClass tRed ∧
    diagClass tAllGreen ≠ diagClass tPgd ∧ diagClass tLggr ≠ diagClass tRed ∧
    diagClass tLggr ≠ diagClass tPgd ∧ diagClass tRed ≠ diagClass tPgd := by
  decide

theorem no_three_valued_key_exact :
    ¬ ∃ f : EvalTriple → Fin 3, ∀ x y, (f x = f y ↔ diagClass x = diagClass y) := by
  intro ⟨f, hf⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := four_distinct_diag_classes
  rcases pigeon_four (f tAllGreen) (f tLggr) (f tRed) (f tPgd) with h | h | h | h | h | h
  · exact h1 ((hf _ _).1 h)
  · exact h2 ((hf _ _).1 h)
  · exact h3 ((hf _ _).1 h)
  · exact h4 ((hf _ _).1 h)
  · exact h5 ((hf _ _).1 h)
  · exact h6 ((hf _ _).1 h)

/-- A key with four values. -/
def key4 (t : EvalTriple) : Fin 4 :=
  match loc t, t.eg with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

theorem key4_exact (x y : EvalTriple) :
    key4 x = key4 y ↔ diagClass x = diagClass y := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨a', b', c'⟩
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

/-! ### LGGR-II -/

theorem three_legal_defects_leave_range :
    ∃ d1 d2 d3 : Int, (d1 = -1 ∨ d1 = 0 ∨ d1 = 1) ∧ (d2 = -1 ∨ d2 = 0 ∨ d2 = 1) ∧
      (d3 = -1 ∨ d3 = 0 ∨ d3 = 1) ∧ ¬ (d1 + d2 + d3 = -1 ∨ d1 + d2 + d3 = 0 ∨ d1 + d2 + d3 = 1) :=
  ⟨-1, -1, -1, by decide, by decide, by decide, by decide⟩

theorem three_ngd_sum_leaves_range :
    sumDelta [tLggr, tLggr, tLggr] = -3 := by decide

theorem zero_defect_not_all_pass :
    ∃ t : EvalTriple, delta t = 0 ∧ ¬ (t.eg = true ∧ loc t = true) :=
  ⟨tRed, by decide, by decide⟩

theorem delta_zero_iff_aligned (t : EvalTriple) : delta t = 0 ↔ loc t = t.eg := by
  rcases t with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem aligned_forces_zero_defects (l : List EvalTriple)
    (h : ∀ t, t ∈ l → loc t = t.eg) : (∀ t, t ∈ l → delta t = 0) ∧ sumDelta l = 0 := by
  induction l with
  | nil => exact ⟨(fun _ h => by cases h), rfl⟩
  | cons t l ih =>
    have hl := ih (fun s hs => h s (List.Mem.tail _ hs))
    have ht : delta t = 0 := (delta_zero_iff_aligned t).2 (h t (List.Mem.head _))
    refine ⟨?_, ?_⟩
    · intro s hs
      cases hs with
      | head => exact ht
      | tail _ hs' => exact hl.1 s hs'
    · show delta t + sumDelta l = 0
      rw [ht, hl.2]
      decide

theorem copied_validator_collapses_with_passing_peer (v : Bool) :
    delta ⟨v, true, v⟩ = 0 := by
  cases v <;> decide

theorem copied_validator_failing_peer :
    delta ⟨true, false, true⟩ = 1 := by decide

/-! ## Part B: carrier mixing -/

/-- A composed trace: one trace of each factor. -/
structure Composed (Ω₁ : Type u) (Ω₂ : Type v) where
  g1 : Ω₁
  g2 : Ω₂

/-- The joint carrier of a composed trace. -/
def jointCarrier {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z} (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) :
    Composed Ω₁ Ω₂ → P₁ × P₂ :=
  fun c => (π₁ c.g1, π₂ c.g2)

/-- Both carrier-local evaluators `e1 o pi1` and `e2 o pi2` pass. -/
def LocallyGreen {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z} (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂)
    (e₁ : P₁ → Bool) (e₂ : P₂ → Bool) (c : Composed Ω₁ Ω₂) : Prop :=
  e₁ (π₁ c.g1) = true ∧ e₂ (π₂ c.g2) = true

/-- The gluing defect of a composed trace against a global evaluator. -/
def deltaC {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z} (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂)
    (e₁ : P₁ → Bool) (e₂ : P₂ → Bool) (Eg : Composed Ω₁ Ω₂ → Bool)
    (c : Composed Ω₁ Ω₂) : Int :=
  dl (e₁ (π₁ c.g1)) (e₂ (π₂ c.g2)) (Eg c)

/-- The local product as an `Int`. -/
def localC {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z} (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂)
    (e₁ : P₁ → Bool) (e₂ : P₂ → Bool) (c : Composed Ω₁ Ω₂) : Int :=
  b2i (e₁ (π₁ c.g1) && e₂ (π₂ c.g2))

theorem locally_green_class_transport {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c) : LocallyGreen π₁ π₂ e₁ e₂ c' := by
  have h1 : π₁ c.g1 = π₁ c'.g1 := congrArg Prod.fst hclass
  have h2 : π₂ c.g2 = π₂ c'.g2 := congrArg Prod.snd hclass
  exact ⟨h1 ▸ hgreen.1, h2 ▸ hgreen.2⟩

theorem delta_green_red {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool) {c : Composed Ω₁ Ω₂}
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c) (hred : Eg c = false) :
    deltaC π₁ π₂ e₁ e₂ Eg c = -1 := by
  obtain ⟨h1, h2⟩ := hgreen
  unfold deltaC
  rw [h1, h2, hred]
  decide

theorem green_mixed_forces_negative_defect {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool) {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c) (hmix : Eg c ≠ Eg c') :
    ∃ d : Composed Ω₁ Ω₂, (d = c ∨ d = c') ∧
      jointCarrier π₁ π₂ d = jointCarrier π₁ π₂ c ∧
      deltaC π₁ π₂ e₁ e₂ Eg d = -1 := by
  have hgreen' := locally_green_class_transport π₁ π₂ e₁ e₂ hclass hgreen
  cases hc : Eg c with
  | false => exact ⟨c, Or.inl rfl, rfl, delta_green_red π₁ π₂ e₁ e₂ Eg hgreen hc⟩
  | true =>
    have hc' : Eg c' = false := by
      cases h : Eg c' with
      | false => rfl
      | true => exact absurd (hc.trans h.symm) hmix
    exact ⟨c', Or.inr rfl, hclass.symm, delta_green_red π₁ π₂ e₁ e₂ Eg hgreen' hc'⟩

theorem green_mixed_strict_pass_gap {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool) {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c) (hmix : Eg c ≠ Eg c') :
    b2i (Eg c) + b2i (Eg c') <
      localC π₁ π₂ e₁ e₂ c + localC π₁ π₂ e₁ e₂ c' := by
  obtain ⟨g1, g2⟩ := hgreen
  obtain ⟨g1', g2'⟩ := locally_green_class_transport π₁ π₂ e₁ e₂ hclass ⟨g1, g2⟩
  unfold localC
  rw [g1, g2, g1', g2']
  revert hmix
  cases Eg c <;> cases Eg c' <;> decide

theorem sample_green_mixed_forces_ngd {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool) (sample : List (Composed Ω₁ Ω₂))
    {c c' : Composed Ω₁ Ω₂} (hc : c ∈ sample) (hc' : c' ∈ sample)
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c) (hmix : Eg c ≠ Eg c') :
    ∃ d : Composed Ω₁ Ω₂, d ∈ sample ∧ deltaC π₁ π₂ e₁ e₂ Eg d = -1 := by
  obtain ⟨d, hd, _, hdelta⟩ := green_mixed_forces_negative_defect π₁ π₂ e₁ e₂ Eg hclass hgreen hmix
  rcases hd with h | h
  · exact ⟨d, h ▸ hc, hdelta⟩
  · exact ⟨d, h ▸ hc', hdelta⟩

/-- Fixture: carriers of Bool traces collapsed to a point, local evaluators always pass. -/
def pt (_ : Bool) : Unit := ()
def allPass (_ : Unit) : Bool := true

theorem mixed_needs_class :
    let c : Composed Bool Bool := ⟨true, true⟩
    let c' : Composed Bool Bool := ⟨false, false⟩
    let Eg : Composed Bool Bool → Bool := fun x => x.g1
    LocallyGreen (fun b : Bool => b) (fun b : Bool => b) (fun b => b) (fun b => b) c ∧
    Eg c ≠ Eg c' ∧
    jointCarrier (fun b : Bool => b) (fun b : Bool => b) c ≠
      jointCarrier (fun b : Bool => b) (fun b : Bool => b) c' ∧
    (∀ d : Composed Bool Bool, (d = c ∨ d = c') →
      deltaC (fun b : Bool => b) (fun b : Bool => b) (fun b => b) (fun b => b) Eg d ≠ -1) := by
  intro c c' Eg
  refine ⟨⟨rfl, rfl⟩, by decide, ?_, ?_⟩
  · intro h
    have := congrArg Prod.fst h
    exact absurd this (by decide)
  · intro d hd
    rcases hd with h | h <;> subst h <;> decide

theorem mixed_needs_mixing :
    (∀ d : Composed Bool Bool,
      deltaC pt pt allPass allPass (fun _ => true) d ≠ -1) := by
  intro d
  show dl true true true ≠ -1
  decide

/-- Anti-vacuity: the hypotheses of the main theorem are satisfiable and the forced
trace exists. -/
theorem demo_green_mixed :
    ∃ d : Composed Bool Bool,
      deltaC pt pt allPass allPass (fun x : Composed Bool Bool => x.g1) d = -1 :=
  let c : Composed Bool Bool := ⟨true, true⟩
  let c' : Composed Bool Bool := ⟨false, true⟩
  have h := green_mixed_forces_negative_defect pt pt allPass allPass
    (fun x : Composed Bool Bool => x.g1) (c := c) (c' := c') rfl ⟨rfl, rfl⟩ (by decide)
  match h with
  | ⟨d, _, _, hd⟩ => ⟨d, hd⟩

end WitnessedDifference.EvaluatorGluingDefect
