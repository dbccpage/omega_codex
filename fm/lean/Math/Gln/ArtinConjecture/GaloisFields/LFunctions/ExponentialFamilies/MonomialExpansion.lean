import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.Selection
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialIntegralShiftProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.A9

variable {h : ℕ}
abbrev Pt (h : ℕ) := ℂ × (Fin h → ℂ) × ℂ

def E (w : LineParameters h) (s : Pt h) : ℂ :=
  exp (-((w.1 : ℂ) * s.1) - ∑ k, (w.2.1 k : ℂ) * s.2.1 k - (w.2.2 : ℂ) * s.2.2)

def ln (c t : LineParameters h) : Pt h := ((c.1 : ℂ) + t.1 * I, fun k => (c.2.1 k : ℂ) + t.2.1 k * I, (c.2.2 : ℂ) + t.2.2 * I)

def ex (w c : LineParameters h) : ℝ := -(w.1 * c.1) - ∑ k, w.2.1 k * c.2.1 k - w.2.2 * c.2.2

theorem E_add (w w' : LineParameters h) (s : Pt h) : E (w + w') s = E w s * E w' s := by
  simp only [E, ← exp_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  congr 1
  push_cast
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem E_zero (s : Pt h) : E 0 s = 1 := by simp [E]

theorem E_sum {ι : Type} (u : Finset ι) (w : ι → LineParameters h) (s : Pt h) : E (∑ x ∈ u, w x) s = ∏ x ∈ u, E (w x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [E_zero]
  | insert a u ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, E_add, ih]

theorem ex_add (w w' c : LineParameters h) : ex (w + w') c = ex w c + ex w' c := by
  simp only [ex, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem norm_E (w c t : LineParameters h) : ‖E w (ln c t)‖ = Real.exp (ex w c) := by
  rw [E, Complex.norm_exp]
  congr 1
  simp [ln, ex, Complex.mul_re]

def IsSummableExponentialFamily (F : Pt h → ℂ) (R : Set (LineParameters h)) (Q : LineParameters h → Prop) : Prop :=
  ∃ (N : Type) (_ : Countable N) (cf : N → ℂ) (fr : N → LineParameters h), (∀ n, Q (fr n)) ∧
    ∀ c ∈ R, Summable (fun n => ‖cf n‖ * Real.exp (ex (fr n) c)) ∧
      ∀ t, F (ln c t) = ∑' n, cf n * E (fr n) (ln c t)

theorem mul_rep {N N' : Type} {cf : N → ℂ} {fr : N → LineParameters h} {cf' : N' → ℂ} {fr' : N' → LineParameters h} {c : LineParameters h}
    (s1 : Summable (fun n => ‖cf n‖ * Real.exp (ex (fr n) c)))
    (s2 : Summable (fun n => ‖cf' n‖ * Real.exp (ex (fr' n) c))) :
    Summable (fun n : N × N' => ‖cf n.1 * cf' n.2‖ * Real.exp (ex (fr n.1 + fr' n.2) c)) ∧
    ∀ t, (∑' n, cf n * E (fr n) (ln c t)) * (∑' n, cf' n * E (fr' n) (ln c t)) =
      ∑' n : N × N', cf n.1 * cf' n.2 * E (fr n.1 + fr' n.2) (ln c t) := by
  have key : ∀ n : N × N', ‖cf n.1 * cf' n.2‖ * Real.exp (ex (fr n.1 + fr' n.2) c) =
      (‖cf n.1‖ * Real.exp (ex (fr n.1) c)) * (‖cf' n.2‖ * Real.exp (ex (fr' n.2) c)) := fun n => by
    rw [norm_mul, ex_add, Real.exp_add]; ring
  refine ⟨?_, fun t => ?_⟩
  · simp_rw [key]
    exact s1.mul_of_nonneg s2 (fun _ => by positivity) (fun _ => by positivity)
  · have n1 : Summable fun n => ‖cf n * E (fr n) (ln c t)‖ := by simpa [norm_mul, norm_E] using s1
    have n2 : Summable fun n => ‖cf' n * E (fr' n) (ln c t)‖ := by simpa [norm_mul, norm_E] using s2
    rw [tsum_mul_tsum_of_summable_norm n1 n2]
    congr 1
    funext n
    rw [E_add]
    ring

theorem IsSummableExponentialFamily.mul {F G : Pt h → ℂ} {R : Set (LineParameters h)} {Q Q' Q'' : LineParameters h → Prop} (hF : IsSummableExponentialFamily F R Q) (hG : IsSummableExponentialFamily G R Q')
    (hQ : ∀ a b, Q a → Q' b → Q'' (a + b)) : IsSummableExponentialFamily (fun s => F s * G s) R Q'' := by
  obtain ⟨N, _, cf, fr, hq, hs⟩ := hF
  obtain ⟨N', _, cf', fr', hq', hs'⟩ := hG
  refine ⟨N × N', inferInstance, fun n => cf n.1 * cf' n.2, fun n => fr n.1 + fr' n.2,
    fun n => hQ _ _ (hq _) (hq' _), fun c hc => ?_⟩
  obtain ⟨s1, e1⟩ := hs c hc
  obtain ⟨s2, e2⟩ := hs' c hc
  obtain ⟨m1, m2⟩ := mul_rep s1 s2
  exact ⟨m1, fun t => by show F (ln c t) * G (ln c t) = _; rw [e1, e2, m2]⟩

theorem IsSummableExponentialFamily.fin {N : Type} [Fintype N] (cf : N → ℂ) (fr : N → LineParameters h) (R : Set (LineParameters h)) {Q : LineParameters h → Prop}
    (hq : ∀ n, Q (fr n)) : IsSummableExponentialFamily (fun s => ∑ n, cf n * E (fr n) s) R Q :=
  ⟨N, inferInstance, cf, fr, hq, fun _ _ => ⟨Summable.of_finite, fun _ => (tsum_fintype _).symm⟩⟩

theorem IsSummableExponentialFamily.congr {F G : Pt h → ℂ} {R : Set (LineParameters h)} {Q : LineParameters h → Prop} (hF : IsSummableExponentialFamily F R Q) (e : ∀ s, G s = F s) :
    IsSummableExponentialFamily G R Q := by
  have : G = F := funext e
  rw [this]; exact hF

theorem IsSummableExponentialFamily.weak {F : Pt h → ℂ} {R : Set (LineParameters h)} {Q Q' : LineParameters h → Prop} (hF : IsSummableExponentialFamily F R Q) (e : ∀ w, Q w → Q' w) :
    IsSummableExponentialFamily F R Q' := by
  obtain ⟨N, hN, cf, fr, hq, hs⟩ := hF
  exact ⟨N, hN, cf, fr, fun n => e _ (hq n), hs⟩

theorem IsSummableExponentialFamily.one (R : Set (LineParameters h)) : IsSummableExponentialFamily (fun _ => 1) R (fun w => w = 0) :=
  (IsSummableExponentialFamily.fin (N := Unit) (fun _ => (1 : ℂ)) (fun _ => (0 : LineParameters h)) R (Q := fun w => w = 0) (fun _ => rfl)).congr
    fun s => by simp [E_zero]

theorem IsSummableExponentialFamily.prod {ι : Type} (u : Finset ι) {F : ι → Pt h → ℂ} {R : Set (LineParameters h)} {Q : LineParameters h → Prop} (h0 : Q 0)
    (hadd : ∀ a b, Q a → Q b → Q (a + b)) (hF : ∀ x ∈ u, IsSummableExponentialFamily (F x) R Q) : IsSummableExponentialFamily (fun s => ∏ x ∈ u, F x s) R Q := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ((IsSummableExponentialFamily.one R).weak fun w e => e ▸ h0).congr fun s => by simp
  | insert a u ha ih =>
    refine ((hF a (Finset.mem_insert_self _ _)).mul (ih fun x hx => hF x (Finset.mem_insert_of_mem hx)) hadd).congr
      fun s => ?_
    rw [Finset.prod_insert ha]

abbrev MonomialFactorIndex {B : Places} (μ : B.P →₀ ℕ) := ↥(μ.support.sigma fun p => Finset.range (μ p))

theorem sum_monomialFactorIndex {B : Places} {M : Type} [AddCommMonoid M] (μ : B.P →₀ ℕ) (f : B.P → M) :
    ∑ x : MonomialFactorIndex μ, f x.1.1 = ∑ p ∈ μ.support, μ p • f p := by
  rw [Finset.sum_coe_sort (μ.support.sigma fun p => Finset.range (μ p)) (fun x => f x.1), Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  show ∑ _s ∈ Finset.range (μ p), f p = _
  rw [Finset.sum_const, Finset.card_range]

theorem prod_monomialFactorIndex {B : Places} {M : Type} [CommMonoid M] (μ : B.P →₀ ℕ) (f : B.P → M) :
    ∏ x : MonomialFactorIndex μ, f x.1.1 = ∏ p ∈ μ.support, f p ^ μ p := by
  rw [Finset.prod_coe_sort (μ.support.sigma fun p => Finset.range (μ p)) (fun x => f x.1), Finset.prod_sigma]
  refine Finset.prod_congr rfl fun p _ => ?_
  show ∏ _s ∈ Finset.range (μ p), f p = _
  rw [Finset.prod_const, Finset.card_range]

theorem mono_exp {B : Places} {I₀ : Type} [Fintype I₀] (a : B.P → Pt h → ℂ) (cf : B.P → I₀ → ℂ)
    (fr : B.P → I₀ → LineParameters h) (ha : ∀ p s, a p s = ∑ r, cf p r * E (fr p r) s) (μ : B.P →₀ ℕ) (s : Pt h) :
    mono (fun p => a p s) μ = ∑ g : MonomialFactorIndex μ → I₀, (∏ x, cf x.1.1 (g x)) * E (∑ x, fr x.1.1 (g x)) s := by
  have e1 : mono (fun p => a p s) μ = ∏ x : MonomialFactorIndex μ, a x.1.1 s := by
    rw [prod_monomialFactorIndex μ (fun p => a p s)]; rfl
  rw [e1]
  simp_rw [ha]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr (by simp) fun g _ => ?_
  rw [E_sum, ← Finset.prod_mul_distrib]

end ArtinGaloisProofs.MonomialIntegralShiftProof
