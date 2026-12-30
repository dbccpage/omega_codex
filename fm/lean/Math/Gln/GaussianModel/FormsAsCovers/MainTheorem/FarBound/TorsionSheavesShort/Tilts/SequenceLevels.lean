import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SequenceReduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryAnnihilator
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Slopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.CornerModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.RegularQuotients

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Finset Main Joint
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Summit.Far.Line (pole)

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : Fibres.FactorWithLines C.pr C.total X}
  (R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det)
  {H : (convex P).Convex} {Z : P → ℝ} {γ : ℝ}
local notation "mid" => middle R.along.toProduct

theorem pole_mem (e) : pole R.along.υ e ∈ R.map.base.cone := by
  have each := (R.lines e.1).1
  refine R.mem_cone.2 ⟨.sup ?_ (by simpa using each 0), le_sup_right⟩
  cases e.2; exacts [by simpa using each (-1), by simpa using each 1]

theorem sum_pole (υ : ι → P → ℝ) : ∑ e, pole υ e = ∑ i, |υ i| := by
  rw [Fintype.sum_prod_type]; exact sum_congr rfl fun i _ => (Fintype.sum_bool _).trans (posPart_add_negPart (υ i))

variable (H) in
def polarisationWithoutLines : (convex P₀).Convex := ⟨H.1 ∘ R.along.lines.zero, R.along.convex H.2⟩

def levels (large : Diagonal.IsLarge H.1) (half : IsConvex ((2 : ℝ) • H.1 - H.1 ∘ mid)) (mem : ∀ e, pole R.along.υ e ∈ Deg H) : Line.Levels R.along.lines (polarisationWithoutLines R H) H where
  fits := ⟨((convex P₀).polar (polarisationWithoutLines R H)).2,
    ⟨2, Divisors.add_mem (Divisors.smul_mem zero_le_two H.2) (R.along.hom.isPull.convex (polarisationWithoutLines R H).2), half⟩, mem⟩
  h := (convex P).polar H
  kill := ∅
  ample := .polar
  nonneg := large.nonneg
  large D := (Subquotient₃.exists_above large D).imp fun _ => And.right

theorem isMiddle (large : Diagonal.IsLarge H.1) (half : IsConvex ((2 : ℝ) • H.1 - H.1 ∘ mid)) (le : H.1 ∘ mid ≤ (2 : ℝ) • H.1) :
    Subquotient₃.IsMiddle R.map.base H.1 R.along.toLined (polarisationWithoutLines R H) (polarisationWithoutLines R H) 2 := by
  let f := R.along.lines
  refine ⟨large.imp fun c k => ⟨k.1, fun p => le_trans ?_ (k.2 (f.zero p))⟩, ⟨(polarisationWithoutLines R H).2, (polarisationWithoutLines R H).2⟩, ⟨∑ e, |f.slope H.1 e|, by positivity, fun p => ?_⟩,
    by convert ends_mem R; ext; simp [Lined.up], le, le, half⟩
  · rw [R.along.major, show R.along.fst (f.zero p) = p from f.fst_zero p]; exact le_add_of_nonneg_right (by positivity)
  have key (υ : ι → P → ℝ) (same : ∀ i, |υ i| = |R.along.υ i|) {q r} (a : f.fst r = f.fst q) (b : ∀ i, f.υ i r = f.υ i q + υ i p) : H.1 r - H.1 q ≤ R.along.up 0 (∑ e, |f.slope H.1 e|) p := by
    have pos e : 0 ≤ pole υ e p := le_sup_right
    refine sub_le_iff_le_add'.2 ((R.along.toProduct.le_slope H.2 pos a fun i => (b i).trans (by rw [add_sub_assoc]; exact congrArg _ (posPart_sub_negPart (υ i p)).symm)).trans (add_le_add le_rfl ?_))
    have := congrFun (sum_pole υ) p
    simp only [same, Finset.sum_apply, Pi.abs_apply] at this
    simp only [Lined.up, Pi.add_apply, Function.comp_apply, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul]
    rw [← this, mul_sum]
    exact sum_le_sum fun e m => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (single_le_sum (f := (|f.slope H.1 ·|)) (fun _ _ => abs_nonneg _) m)) (pos e)
  exact abs_sub_le_iff.2 ⟨key f.υ (fun _ => rfl) (f.fst_zero _).symm fun _ => by rw [f.υ_zero, zero_add], key (-f.υ) (fun _ => abs_neg _) (f.fst_zero _) fun i => (f.υ_zero i _).trans (add_neg_cancel _).symm⟩

variable (Z γ) in
def cornerDeg (N j : ℕ) (s : ι → Bool) : P → ℝ := (N + 1 + j : ℝ) • Z + (N * γ) • ∑ i, |R.along.υ i| - ∑ i, (bif s i then γ / 2 else 0) • pole R.along.υ (i, true)

theorem cornerDeg_mem (pos : 0 ≤ γ) (mem : Z - γ • ∑ i, |R.along.υ i| ∈ R.map.base.cone) {N j K : ℕ} (far : 2 * N + 1 + j ≤ K) (s) :
    cornerDeg R Z γ N j s ∈ R.map.base.cone ∧ (K : ℝ) • Z - cornerDeg R Z γ N j s ∈ R.map.base.cone := by
  let B := R.map.base.cone; rify at far
  have whole : Z ∈ B := by simpa only [sub_add_cancel] using add_mem mem (B.smul_mem pos (ends_mem R))
  have half i : (bif s i then γ / 2 else 0) ∈ Set.Icc 0 γ := by cases s i <;> constructor <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
  constructor
  · convert add_mem (add_mem (B.smul_mem (N + j).cast_nonneg whole) mem) (B.sum_mem (t := univ) fun i _ =>
      add_mem (B.smul_mem (sub_nonneg.2 (half i).2) (pole_mem R (i, true))) (B.smul_mem pos (pole_mem R (i, false)))) |>
        (add_mem · (B.smul_mem (mul_nonneg N.cast_nonneg pos) (ends_mem R))) using 1
    simp only [cornerDeg, ← sum_pole, Fintype.sum_prod_type, Fintype.sum_bool, sub_smul, sum_add_distrib, sum_sub_distrib, ← smul_sum]; module
  convert add_mem (add_mem (B.smul_mem (sub_nonneg.2 far) whole) (B.smul_mem N.cast_nonneg mem)) (B.sum_mem (t := univ) fun i _ => B.smul_mem (half i).1 (pole_mem R (i, true))) using 1
  unfold cornerDeg; module

theorem coe_corner {h H₀} (q : R.along.lines.Fits H₀ h) {x : ℝ} {n' : ℕ} (eq : h.1 = H.1 + x • Z) (broad : 4 ^ n' = γ * x) (a : Deg H₀) (N j : ℕ) (s) :
    (q.up a + Line.Product.back q (Line.vertex (4 ^ n' / 2) s) + ((N + 1 + j) • (convex P).polar h + N • (4 ^ n' : ℝ) • q.ends) : Deg h).1 =
      a.1 ∘ R.along.fst + ((N + 1 + j : ℕ) : ℝ) • H.1 + x • cornerDeg R Z γ N j s := by
  have ends : q.ends.1 = ∑ i, |R.along.υ i| := (Submodule.coe_sum ..).trans (sum_pole _)
  have back : (Line.Product.back q (Line.vertex (4 ^ n' / 2) s)).1 = -(x • ∑ i, (bif s i then γ / 2 else 0) • pole R.along.υ (i, true)) := by
    rw [Line.Product.back, Submodule.coe_neg, Submodule.coe_sum, smul_sum]
    refine congrArg _ (sum_congr rfl fun i _ => .trans (congrArg (· • pole R.along.υ (i, true)) ?_) (mul_smul ..))
    unfold Line.vertex; cases s i <;> simp [broad]; ring
  change a.1 ∘ R.along.fst + (Line.Product.back q _).1 + ((N + 1 + j) • h.1 + N • (4 ^ n' : ℝ) • q.ends.1) = _
  rw [ends, back, eq, broad, cornerDeg]; module

end FormsAsCovers.Summit.Far.Short
