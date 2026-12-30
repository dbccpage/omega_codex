import Gln.GaussianModel.Foundations.Places.QuotientProducts
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.VanishingDepth
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.Reductions
import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.SquareRules

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Places Lin.Sub Host Filter Topology MeasureTheory Real Set
open Integers (placesOver)
variable {W : Lin} [World W] {ι : Type} {X Y V : W.Sub Unit} {a : ℝ}

namespace Sec

theorem exists_excess_inf_eq (T : W.Sub Unit) (s : Finset ι) (X : ι → W.Sub Unit) : ∃ A B : W.Sub (Option s × Unit), ∀ R : Reduced W,
    exc (R.red T) (s.inf fun i => R.red (X i)) = rk T - 1 + exc (R.spec A) (R.spec B) := by
  refine ⟨.map (.pull Prod.snd) ⊤, pi fun i => i.elim T (X ·), fun R => ?_⟩
  have e : (R.spec (pi fun i : Option s => i.elim T (X ·))).comap (.pull Prod.snd) = R.red T ⊓ s.inf fun i => R.red (X i) := by
    rw [Lax.map_pi]; ext x; simp [Option.forall, Reduced.red]
  have := congrArg rk e
  rw [rk_comap, Nat.card_unique, Nat.cast_one] at this
  rw [R.spec_map _ (Class.top _), Lax.map_top, excess_eq_rank_sub_rank_inf₂ (R.red T), ← this, Reduced.red, Flag.Map.ofSpec_apply, R.spec.rk_eq]
  ring

theorem excess_reduction_le (R : Reduced W) (X Y : W.Sub Unit) : exc (R.red X) (R.red Y) ≤ exc X Y := R.spec.excess_spec_le X Y

variable [Sheaves W] [Places W] {v : W.Place} {D : PrimeDivisors W Nat.Primes} {p : Nat.Primes}

theorem excess_fibre [Finite ι] (A B : W.Sub ι) : exc ((fibreAt v).spec A) ((fibreAt v).spec B) = exc (val v A) (val v B) :=
  (toFull v).excess_hom_eq ..

theorem excess_fibreAt_inf_eq (T : W.Sub Unit) (s : Finset ι) (X : ι → W.Sub Unit) :
    exc ((fibreAt v).red T) (s.inf fun i => (fibreAt v).red (X i)) = exc (val v T) (s.inf fun i => val v (X i)) := by
  rw [← (toFull v).excess_hom_eq, Hom.map_finsetInf]; rfl

theorem continuous_excess_val_inf (T : W.Sub Unit) (s : Finset ι) (X : ι → W.Sub Unit) :
    Continuous fun v => exc (val v T) (s.inf fun i => val v (X i)) := by
  obtain ⟨A, B, e⟩ := exists_excess_inf_eq T s X
  simp only [← excess_fibreAt_inf_eq, e, excess_fibre]; fun_prop

theorem excess_val_inf_le_deepAt (r : RegularPlace v) (pos : 0 < a) (T : W.Sub Unit) (s : Finset ι) (X : ι → W.Sub Unit) :
    exc (val v T) (s.inf fun i => val v (X i)) ≤ exc ((deepAt v a).red T) (s.inf fun i => (deepAt v a).red (X i)) := by
  obtain ⟨A, B, e⟩ := exists_excess_inf_eq T s X
  rw [← excess_fibreAt_inf_eq, e, e, excess_fibre, add_le_add_iff_left]
  change _ ≤ exc (redAt v a A) (redAt v a B)
  simpa [exc] using r.rk_val_sup_le pos A B

theorem val_le (o : LiesOver D p v) (pos : 0 < a) (h : ReductionLE v (a * D.ord p v) X Y) : val v X ≤ val v Y := by
  have := o.regular.rk_val_sup_le (mul_pos pos o.pos) X Y
  rw [sup_eq_right.2 (h.le o.regular (mul_pos pos o.pos))] at this
  exact excess_eq_zero₂.1 (le_antisymm (by simpa [exc] using this) (exc_nonneg ..))

theorem isClosed_val_le (X Y : W.Sub Unit) : IsClosed {v | val v X ≤ val v Y} := by
  simpa only [excess_eq_zero₂] using isClosed_eq (continuous_exc_val_val X Y) (continuous_const (y := 0))

variable (D p) in
theorem ae_closed {β : Type} [Countable β] {g : W.Place → β} (m : ∀ b, MeasurableSet {v | g v = b}) : ∀ᵐ v ∂placesOver D p,
    ∀ {E : Set W.Place}, IsClosed E → (∀ᵐ w ∂placesOver D p, g w = g v → w ∈ E) → v ∈ E := by
  have (b : β) := ae_forall_of_isClosed (α := {E // IsClosed E ∧ ∀ᵐ w ∂placesOver D p, g w = b → w ∈ E}) (P := fun E v => v ∈ E.1)
    (s := {v | 0 < D.ord p v} ∩ {v | g v = b}) ((measurableSet_lt measurable_const (measurable_order _)).inter (m b)) (·.2.1)
    fun E => (Values.ae_placesOver.1 E.2.2).mono fun _ h k => h k.1 k.2
  exact Values.ae_placesOver.2 ((ae_all_iff.2 this).mono fun v h pos E c k => h _ ⟨pos, rfl⟩ ⟨E, c, k⟩)

end Sec

namespace Square
open Sec
variable [Sheaves W] [Places W] {D : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells D G} (Q : Square K)
  {p : Nat.Primes} {B : Strip G} (g : Q.Good p)
include g

theorem ord_zero : Q.ord p 0 = ⊤ := eq_of_le_of_rk_le le_top (by simp [Q.rk_ord g 0])

theorem rk_ker_one (ok : B.Ok) (le : B.h ≤ 2) : rk (Q.ker B) = 1 - B.mass := by
  have : B.mass ≤ 1 :=
    div_le_one_of_le₀ (le_trans (by nlinarith [ok.short, ok.nonneg]) (Nat.one_le_cast.2 Fintype.card_pos)) (Nat.cast_nonneg _)
  simpa [Q.ord_zero g] using Q.rk_ker (s := {()}) (B := fun _ => B) g ⟨fun _ _ => ok, by simp⟩ le_rfl (by simpa)

theorem rk_ker_of_le (ok : B.Ok) (le : B.h * log p.val ≤ 1) : rk (Q.ker B) = 1 - B.mass := Q.rk_ker_one g ok <| by
  nlinarith [log_two_gt_d9, log_le_log two_pos (y := p.val) (mod_cast p.2.two_le), ok.nonneg]

theorem val_le_ker {v : W.Place} (ok : B.Ok) (le : B.h * log p.val ≤ 1) (sub : Y ≤ V)
    (h : ∀ t ∈ Ioo 0 B.h, val v Y ≤ val v (Q.ker {B with h := t} ⊓ V)) : val v Y ≤ val v (Q.ker B ⊓ V) := by
  obtain z | pos := ok.nonneg.eq_or_lt
  · exact (val v).mono (le_inf (le_top.trans (eq_of_le_of_rk_le le_top (by simp [Q.rk_ker_of_le g ok le, Strip.mass, ← z])).ge) sub)
  refine excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))
  refine ge_of_tendsto (x := 𝓝[<] B.h) (f := fun t => B.mass - Strip.mass {B with h := t})
    ((Continuous.tendsto' (by unfold Strip.mass; fun_prop) B.h 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT pos] with t m
  have ok' : Strip.Ok {B with h := t} := ⟨ok.le, ok.short, m.1.le⟩
  refine (excess_mono₃ (h t m) le_rfl).trans (((val v).excess_spec_le ..).trans ((excess_inf_right_le ..).trans ?_))
  rw [excess_of_ge₂ (Q.ker_anti ok ok' rfl le_rfl le_rfl m.2.le), Q.rk_ker_of_le g ok le,
    Q.rk_ker_of_le g ok' ((mul_le_mul_of_nonneg_right m.2.le (log_natCast_nonneg _)).trans le)]
  linarith

theorem ae_vanish : ∀ᵐ v ∂placesOver D p, ∀ {B : Strip G} {a}, B.Ok → 0 ≤ a → a + B.h * log p.val ≤ 1 →
    val v (Q.ord p (a + B.h * log p.val)) ≤ val v (Q.ker B ⊓ Q.ord p a) := by
  filter_upwards [ae_closed D p (Q.measurableSet_frob · g)] with v h B a ok a0 le
  have P : 0 < log p.val := log_pos (mod_cast p.2.one_lt)
  have l := le_add_of_nonneg_right (a := a) (mul_nonneg ok.nonneg P.le)
  refine Q.val_le_ker g ok (by linarith) (Q.anti_ord g ⟨a0, l.trans le⟩ ⟨a0.trans l, le⟩ l) fun t m => h (isClosed_val_le ..) ?_
  obtain ⟨Δ, d, lt⟩ := exists_between (mul_pos (a := a + B.h * log p.val - a - t * log p.val) (by nlinarith [m.2]) (exp_pos B.lo))
  filter_upwards [Q.vanish (B := {B with h := t}) g ⟨ok.le, ok.short, m.1.le⟩ a0 l le d lt, ae_liesOver D p] with w k o _ using val_le o d k

theorem ae_onto : ∀ᵐ v ∂placesOver D p, ∀ {ι : Type} {s : Finset ι} {B : ι → Strip G} {a ξ : ℝ}, Strip.Family s B → a ∈ Icc 0 1 →
    (∀ i ∈ s, ξ ≤ (B i).lo ∧ (B i).hi ≤ ξ + log p.val ∧ a + (B i).h * log p.val ≤ 1) →
    ∑ i ∈ s, (B i).mass ≤ exc (val v (Q.ord p a)) (s.inf fun i => val v (Q.ker (B i) ⊓ Q.ord p a)) :=
  (ae_closed D p (Q.measurableSet_frob · g)).mono fun _ h _ _ _ _ _ f m k =>
    h (isClosed_le continuous_const (continuous_excess_val_inf ..)) ((Q.onto g f m k).mono fun _ h _ => h)

theorem ae_cross : ∀ᵐ v ∂placesOver D p, ∀ {B : Strip G} {a}, B.Ok → 0 ≤ a → a + B.h * log p.val ≤ 1 →
    val v (Q.ker ⟨B.lo + log p.val, B.hi + log p.val, B.h, Q.frob p v B.σ⟩ ⊓ Q.ord p a) = val v (Q.ker B ⊓ Q.ord p a) :=
  (ae_closed D p (Q.measurableSet_frob · g)).mono fun v h B _ ok a0 le => le_antisymm_iff.2 <|
    h ((isClosed_val_le ..).inter (isClosed_val_le ..)) ((Q.cross (Q.frob p v B.σ) g ok a0 le).mono fun _ k e => le_antisymm_iff.1 (k (by rw [e])))

omit g in
theorem ae_curve (s : K.Split p) : ∀ᵐ v ∂placesOver D p, ∀ {B : Strip G} {γ a}, B.Ok → a ∈ Ioo 0 1 → B.h * log p.val < a →
    K.cell p v = γ * B.σ → val v (Q.curve p γ a) ≤ val v (Q.ker B) := by
  filter_upwards [ae_closed D p fun γ => (K.isPart γ s).measurableSet] with v h B γ a ok m lt e
  obtain ⟨Δ, d, lt⟩ := exists_between (mul_pos (sub_pos.2 lt) (exp_pos B.lo))
  refine h (isClosed_val_le ..) ?_
  filter_upwards [Q.curve_vanish γ s ok m d lt, ae_liesOver D p] with w k o c using val_le o d (k (c.trans e))

end Square
end FiniteCoverTheory.DivisibilityMarkings.Av
