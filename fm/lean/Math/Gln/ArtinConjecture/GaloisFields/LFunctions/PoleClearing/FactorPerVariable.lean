import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.DirichletSeries
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

def fac {h m : ℕ} (A : Finset (Fin h)) (g : Fin h → ℂ → ℂ) (bt G : Fin h → Fin m → ℂ → ℂ) (k : Fin h) (ζ : ℂ) : ℂ :=
  exp (g k ζ) * ∏ j, (if k ∈ A then G k j ζ else exp (bt k j ζ))

theorem re_bounds_of_mem_region {h : ℕ} {A : Finset (Fin h)} {a b : ℝ} {z : Fin h → ℂ} (hz : z ∈ StripLineRegion A a b) (k : Fin h) :
    (k ∈ A → a ≤ (z k).re ∧ (z k).re ≤ b) ∧ (k ∉ A → (z k).re = b) := by
  have := hz k
  constructor
  · intro hk; simpa [hk] using this
  · intro hk; simpa [hk] using this

theorem block {h m : ℕ} {a b : ℝ} (hab : a ≤ b) (A : Finset (Fin h)) (X : (Fin h → ℂ) → ℂ) (L0 : ℂ)
    (g : Fin h → ℂ → ℂ) (bt G : Fin h → Fin m → ℂ → ℂ) (Q : Fin m → ℂ[X])
    (M C0 : ℝ) (Mg : Fin h → ℝ) (Mb : Fin h → Fin m → ℝ) (hC0 : 0 ≤ C0) (hMb : ∀ k j, 0 ≤ Mb k j)
    (hg : ∀ k, ContinuousOn (g k) {ζ | a ≤ ζ.re} ∧ DifferentiableOn ℂ (g k) (strip a b) ∧
      ∀ ζ : ℂ, a ≤ ζ.re → ‖g k ζ‖ ≤ Mg k)
    (hbt : ∀ k j, ContinuousOn (bt k j) {ζ | ζ.re = b} ∧ ∀ ζ : ℂ, ζ.re = b → ‖bt k j ζ‖ ≤ Mb k j)
    (hG : ∀ k j, ContinuousOn (G k j) {ζ | a ≤ ζ.re ∧ ζ.re ≤ b} ∧ DifferentiableOn ℂ (G k j) (strip a b) ∧
      (∀ ζ : ℂ, a ≤ ζ.re → ζ.re ≤ b → ‖G k j ζ‖ ≤ M * (1 + ‖ζ‖) ^ C0) ∧
      ∀ ζ : ℂ, ζ.re = b → G k j ζ = (Q j).eval (exp ζ) * exp (bt k j ζ))
    (hX : ∀ z : Fin h → ℂ, (∀ k, (z k).re = b) → X z = exp (L0 + ∑ k, (g k (z k) + ∑ j, bt k j (z k)))) :
    ∃ Xh : (Fin h → ℂ) → ℂ, ContinuousOn Xh (StripLineRegion A a b) ∧
      (∀ z ∈ StripLineRegion A a b, ‖Xh z‖ ≤ (Real.exp ‖L0‖ * ∏ k, (Real.exp (Mg k) * ∏ j, (max M 1 * Real.exp (Mb k j)))) *
        ∏ k, (1 + ‖z k‖) ^ (C0 * m)) ∧
      (∀ z ∈ StripLineRegion A a b, ∀ k ∈ A, DifferentiableOn ℂ (fun w => Xh (Function.update z k w)) (strip a b)) ∧
      ∀ z : Fin h → ℂ, (∀ k, (z k).re = b) → Xh z = X z * ∏ k ∈ A, (∏ j, Q j).eval (exp (z k)) := by
  refine ⟨fun z => exp L0 * ∏ k, fac A g bt G k (z k), ?_, ?_, ?_, ?_⟩
  · refine continuousOn_const.mul (continuousOn_finsetProd _ fun k _ => ?_)
    by_cases hk : k ∈ A
    · have hc : ContinuousOn (fac A g bt G k) {ζ : ℂ | a ≤ ζ.re ∧ ζ.re ≤ b} := by
        unfold fac
        refine ((hg k).1.mono fun ζ hζ => hζ.1).cexp.mul (continuousOn_finsetProd _ fun j _ => ?_)
        simpa [hk] using (hG k j).1
      exact hc.comp (continuous_apply k).continuousOn fun z hz => (re_bounds_of_mem_region hz k).1 hk
    · have hc : ContinuousOn (fac A g bt G k) {ζ : ℂ | ζ.re = b} := by
        unfold fac
        refine ((hg k).1.mono fun ζ (hζ : ζ.re = b) => (show a ≤ ζ.re by rw [hζ]; exact hab)).cexp.mul
          (continuousOn_finsetProd _ fun j _ => ?_)
        rw [show (fun ζ => if k ∈ A then G k j ζ else exp (bt k j ζ)) = fun ζ => exp (bt k j ζ) from
          funext fun ζ => if_neg hk]
        exact (hbt k j).1.cexp
      exact hc.comp (continuous_apply k).continuousOn fun z hz => (re_bounds_of_mem_region hz k).2 hk
  · intro z hz
    have hfk : ∀ k, ‖fac A g bt G k (z k)‖ ≤
        Real.exp (Mg k) * (∏ j, (max M 1 * Real.exp (Mb k j))) * ((1 + ‖z k‖) ^ C0) ^ m := by
      intro k
      have ha : a ≤ (z k).re := by
        by_cases hk : k ∈ A
        · exact ((re_bounds_of_mem_region hz k).1 hk).1
        · rw [(re_bounds_of_mem_region hz k).2 hk]; exact hab
      have h1 : (1:ℝ) ≤ (1 + ‖z k‖) ^ C0 := Real.one_le_rpow (by linarith [norm_nonneg (z k)]) hC0
      have hM1 : (1:ℝ) ≤ max M 1 := le_max_right _ _
      have hj : ∀ j, ‖(if k ∈ A then G k j (z k) else exp (bt k j (z k)))‖ ≤
          max M 1 * Real.exp (Mb k j) * (1 + ‖z k‖) ^ C0 := by
        intro j
        have e1 : 1 ≤ Real.exp (Mb k j) := Real.one_le_exp (hMb k j)
        by_cases hk : k ∈ A
        · rw [if_pos hk]
          refine ((hG k j).2.2.1 (z k) ((re_bounds_of_mem_region hz k).1 hk).1 ((re_bounds_of_mem_region hz k).1 hk).2).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          calc M ≤ max M 1 := le_max_left _ _
            _ ≤ max M 1 * Real.exp (Mb k j) := le_mul_of_one_le_right (by linarith) e1
        · rw [if_neg hk, Complex.norm_exp]
          have e2 : Real.exp (bt k j (z k)).re ≤ Real.exp (Mb k j) :=
            Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((hbt k j).2 _ ((re_bounds_of_mem_region hz k).2 hk)))
          calc Real.exp (bt k j (z k)).re ≤ Real.exp (Mb k j) := e2
            _ = 1 * Real.exp (Mb k j) * 1 := by ring
            _ ≤ max M 1 * Real.exp (Mb k j) * (1 + ‖z k‖) ^ C0 := by gcongr
      unfold fac
      rw [norm_mul, norm_prod, mul_assoc]
      refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun j _ => norm_nonneg _) (Real.exp_pos _).le
      · rw [Complex.norm_exp]; exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((hg k).2.2 _ ha))
      · calc ∏ j, ‖(if k ∈ A then G k j (z k) else exp (bt k j (z k)))‖
            ≤ ∏ j, (max M 1 * Real.exp (Mb k j) * (1 + ‖z k‖) ^ C0) :=
              Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hj j
          _ = (∏ j, (max M 1 * Real.exp (Mb k j))) * ((1 + ‖z k‖) ^ C0) ^ m := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [norm_mul, norm_prod, Complex.norm_exp]
    calc Real.exp L0.re * ∏ k, ‖fac A g bt G k (z k)‖
        ≤ Real.exp ‖L0‖ * ∏ k, (Real.exp (Mg k) * (∏ j, (max M 1 * Real.exp (Mb k j))) * ((1 + ‖z k‖) ^ C0) ^ m) :=
          mul_le_mul (Real.exp_le_exp.2 (Complex.re_le_norm _))
            (Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => hfk k)
            (Finset.prod_nonneg fun k _ => norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by
          rw [Finset.prod_mul_distrib, mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [Real.rpow_mul_natCast (by linarith [norm_nonneg (z k)])]
  · intro z hz k₀ hk₀
    refine DifferentiableOn.const_mul (DifferentiableOn.fun_finsetProd fun k _ => ?_) _
    by_cases hk : k = k₀
    · subst hk
      simp only [Function.update_self]
      unfold fac
      refine ((hg k).2.1).cexp.mul (DifferentiableOn.fun_finsetProd fun j _ => ?_)
      simpa [hk₀] using (hG k j).2.1
    · simp only [Function.update_of_ne hk]
      exact differentiableOn_const _
  · intro z hz
    show exp L0 * ∏ k, fac A g bt G k (z k) = _
    rw [hX z hz, Complex.exp_add, Complex.exp_sum]
    have key : ∀ k, fac A g bt G k (z k) = (exp (g k (z k) + ∑ j, bt k j (z k))) *
        (if k ∈ A then (∏ j, Q j).eval (exp (z k)) else 1) := by
      intro k
      unfold fac
      rw [Complex.exp_add, Complex.exp_sum]
      by_cases hk : k ∈ A
      · simp only [hk, if_true, Polynomial.eval_prod]
        rw [Finset.prod_congr rfl fun j _ => (hG k j).2.2.2 (z k) (hz k), Finset.prod_mul_distrib]; ring
      · simp only [hk, if_false, mul_one]
    rw [Finset.prod_congr rfl fun k _ => key k, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    ring

end ArtinGaloisProofs.BlockClearingProof
