import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.Lines

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves Filter Topology NumberField Real
open Grand (HasField Fld frank)
open Grand.Limit (Divisors units)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Near (Meet Glues hilbertOf IsSquare)
open GaussianFoundations.Ideles (Place)

variable {P : Type} [Divisors P] {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d]

variable (P n) in
structure Factor where
  pr : P → Pair n
  a : ℂ
  ζ : ℝ → Exact.Class P
  υ : P → ℝ

variable (P n) in
structure FactorListData where
  V : ℝ → P → ℝ
  factors : List (Factor P n)
  spare : List (P → ℝ)

theorem points_smul {T : Sheaves P} {a χ} {c : ℝ} (test : T.IsTest (fun _ => True) a χ) (pos : 0 ≤ c) {l : List (P → ℝ)} (div : ∀ υ ∈ l, υ ⊔ 0 ∈ T.Div) :
    T.op (points (l.map (c • ·))) χ = c ^ l.length • T.op (points l) χ := by
  induction l with
  | nil => simp
  | cons υ l i =>
    obtain ⟨div, rest⟩ := List.forall_mem_cons.1 div
    ext M
    have cons (υ : P → ℝ) (l) : points (υ :: l) = .X (υ ⊔ 0) * points l := rfl
    rw [List.map_cons, cons, cons, op_mul, op_mul, i rest, map_smul, Pi.smul_apply, show c • υ ⊔ 0 = c • (υ ⊔ 0) by ext; simp [mul_max_of_nonneg _ _ pos],
      thick_top.op_X_smul (thick_top.exists_op test _).choose_spec trivial div]
    exact (mul_assoc ..).symm

namespace FactorListData
variable (K : FactorListData P n)

def lines : List (P → ℝ) := K.factors.map (·.υ) ++ K.spare

def forms : List ((P → Pair n) × ℂ) := K.factors.map fun x => (x.pr, x.a)

def classes (s : ℝ) : List (Exact.Class P × (P → ℝ)) := K.factors.map fun x => (x.ζ s, exp s • x.υ)

variable (d) in
def test (s : ℝ) (D : P → ℝ) (H : (convex P).Convex) : (Deg H → ℝ) →ₗ[ℝ] ℝ :=
  exp (-s) ^ K.lines.length • lineTest (K.V s) D d H (K.classes s) (K.spare.map (exp s • ·))

variable (N) in
structure IsTrue (φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ) (pr : P → Pair n) (ρ : ℝ → ℝ) : Prop where
  rank : 3 ≤ frank n
  tame : Cusp.IsTame N φ
  family : Infinity.True.IsFamily pr
  cutoff : IsCutoff 0 ρ
  div (s) : K.V s ∈ (whole P).Div
  unit : ∀ υ ∈ K.lines, υ ∈ units P
  each : ∀ x ∈ K.factors, IsSquare pr x.pr ∧ ∀ s, Extends x.pr (K.V s) (x.ζ s) (weightOf N (x.a • φ) (cutoffAt n ρ s)) (-s)

variable [IsGauss (Fld n)] {K} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {pr : P → Pair n} {ρ : ℝ → ℝ} {𝔭 : Place (Fld n)} {S : Finset (Place (Fld n))} {G D : P → ℝ} {c s : ℝ}
  (h : K.IsTrue N φ pr ρ)
include h

theorem IsTrue.lifts (good : ↑N ∉ 𝔭.asIdeal) (s) : Lifts (K.V s) (special pr 𝔭) d (K.classes s) (weightTestProduct N φ K.forms (special pr 𝔭) (cutoffAt n ρ s)) := by
  have all (x i) := And.intro (h.each x i) (h.unit _ (List.mem_append_left _ (List.mem_map_of_mem i)))
  unfold classes forms
  generalize K.factors = l at all
  induction l with
  | nil => exact lifts_nil
  | cons x l i =>
    obtain ⟨⟨⟨sq, e⟩, unit⟩, rest⟩ := List.forall_mem_cons.1 all
    have z := sq.special_eq ▸ isSpecial sq.snd (Nat.le_of_succ_le h.rank) good
    have w := (h.cutoff.cutoffAt (n := n) s).isShort (tame_smul h.tame x.a)
    exact (i rest).cons (Near.computes h.rank (e s) z w) ((e s).exists_sum z.1).1 (z.isLocal w) z.1.div (h.div s) (Submodule.smul_mem _ _ unit)

variable (meet : Meet G D c pr S) (le : D ≤ K.V s ⊔ 0) (good : ∀ 𝔭 ∈ S, ↑N ∉ 𝔭.asIdeal)
include meet le good

theorem IsTrue.test_eq : ∀ᶠ T in theories P d, ∀ ⦃H a χ M u⦄, T.Div = Deg H → T.IsTest (fun _ => True) a χ → T.LiesOn G M →
    Glues pr T S (fun 𝔭 => weightTestProduct N φ K.forms (special pr 𝔭) (cutoffAt n ρ s) T (T.op (points K.lines) χ)) u → K.test d s D H (hilbertOf H χ M) = T.res D u M := by
  have e : (K.classes s).map (·.2) ++ K.spare.map (exp s • ·) = K.lines.map (exp s • ·) := by simp [classes, lines]
  filter_upwards [lineTest_eq (d := d) meet le (h.div s) (e ▸ List.forall_mem_map.2 fun υ i => Submodule.smul_mem _ _ (h.unit υ i)) fun 𝔭 i => h.lifts (good 𝔭 i) s,
    eventually_theories_of_rich ((eventually_all_finite K.lines.finite_toSet).2 fun υ i => Space.eventually_div (unit_div (h.unit υ i)))] with T eq div H a χ M u all test on glue
  rw [← eq (u := u) all (test.smul (exp (-s) ^ K.lines.length)) on
    (by rwa [e, map_smul, points_smul test (exp_pos s).le div, smul_smul, ← mul_pow, ← exp_add, neg_add_cancel, exp_zero, one_pow, one_smul])]
  exact (map_smul (lineTest ..) ..).symm

theorem IsTrue.test_eq_class {ζ : Exact.Class P} {m} (valid : ζ.IsValid m)
    (same : ∀ 𝔭 ∈ S, Near.Computes d (K.V s) (special pr 𝔭) ζ (weightTestProduct N φ K.forms (special pr 𝔭) (cutoffAt n ρ s))) :
    ∀ᶠ T in theories P d, ∀ ⦃H a χ M⦄, T.Div = Deg H → T.IsTest (fun _ => True) a χ → T.LiesOn G M →
      K.test d s D H (hilbertOf H χ M) = hilbertTest H d ζ D (derive H (Cox.const d 0) (points K.lines) (hilbertOf H χ M)) := by
  filter_upwards [h.test_eq meet le good, meet.tendsto valid same le, eventually_theories_of_rich (Near.degree_eq valid meet.div meet.nonneg), eventually_theories_of_rich (Near.exists_glues h.family S),
    eventually_true, S.eventually_all.2 fun 𝔭 i => (h.lifts (d := d) (good 𝔭 i) s).1.bound] with T eq lim deg glue true bound H a χ M all test on
  obtain ⟨b, t⟩ := thick_top.exists_op test (points K.lines)
  obtain ⟨u, g⟩ := glue _ fun 𝔭 i => ((bound 𝔭 i).choose_spec (t.mono (by simp))).1
  erw [eq all test on g, ← true.const_eq, derive_eq all, hilbertTest_eq all true.const_eq]
  exact ((lim (t.1.mono (by simp)) (fun _ _ => ⟨_, t.mono (by simp)⟩) g M on).congr (deg thick_top t.1 trivial)).mono_left Nat.hyperfilter_le_atTop

end FactorListData
end FormsAsCovers.Summit.Fibres
