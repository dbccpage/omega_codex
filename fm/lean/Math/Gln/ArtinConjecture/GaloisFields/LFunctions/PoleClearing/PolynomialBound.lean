import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.SecondBlock
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.IndependenceSymmetry
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

variable {B : Base}

theorem U_sq {W : TowerWithFamilies B} {c : Consts} (hW : W.Ax c) (x : B.P → ℂ) (ι : ℝ) (p : B.P) :
    U x ι p ^ 2 = ‖sh x ((ι / 2 : ℝ) : ℂ) p‖ ^ 2 := by
  unfold U sh
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by have := one_le_nm₃ hW p; omega)]
  simp

theorem summable_sq_and_tsum_sq_le {W : TowerWithFamilies B} {c : Consts} (hW : W.Ax c) (x : B.P → ℂ) (ι L : ℝ)
    (hs : Summable fun p => ‖sh x ((ι / 2 : ℝ) : ℂ) p‖ ^ 2) (hn : nsq (sh x ((ι / 2 : ℝ) : ℂ)) ≤ L)
    (y : B.P → ℂ) (hy : (∀ p, ‖y p‖ = ‖x p‖) ∨ ∀ p, ‖y p‖ = ‖x (bar p)‖) :
    Summable (fun p => U y ι p ^ 2) ∧ ∑' p, U y ι p ^ 2 ≤ L := by
  rcases hy with hy | hy
  · have e : (fun p => U y ι p ^ 2) = fun p => ‖sh x ((ι / 2 : ℝ) : ℂ) p‖ ^ 2 := by
      funext p; rw [← U_sq hW]; unfold U; rw [hy]
    rw [e]; exact ⟨hs, hn⟩
  · have e : (fun p => U y ι p ^ 2) = (fun p => ‖sh x ((ι / 2 : ℝ) : ℂ) p‖ ^ 2) ∘ placesBarEquiv B.toPlaces := by
      funext p
      simp only [Function.comp, placesBarEquiv, Equiv.coe_fn_mk]
      rw [← U_sq hW]; unfold U; rw [hy, (bar_bar_and_norm_bar_and_place_bar p).2.1]
    rw [e]
    refine ⟨(Equiv.summable_iff _).2 hs, ?_⟩
    calc ∑' p, ((fun p => ‖sh x ((ι / 2 : ℝ) : ℂ) p‖ ^ 2) ∘ placesBarEquiv B.toPlaces) p
        = ∑' p, (fun p => ‖sh x ((ι / 2 : ℝ) : ℂ) p‖ ^ 2) (placesBarEquiv B.toPlaces p) := rfl
      _ = ∑' p, ‖sh x ((ι / 2 : ℝ) : ℂ) p‖ ^ 2 :=
          Equiv.tsum_eq (placesBarEquiv B.toPlaces) (fun p => ‖sh x ((ι / 2 : ℝ) : ℂ) p‖ ^ 2)
      _ ≤ L := hn

theorem summable_source_norm_sq {W : TowerWithFamilies B} {c : Consts} (hW : W.Ax c) (x : B.P → ℂ)
    (hx : x = W.φ ∨ ∃ π, B.rank π ≤ c.R ∧ x = W.dat π) (r : ℝ) (hr : 0 < r) :
    Summable fun p => ‖sh x (r : ℂ) p‖ ^ 2 := by
  rcases hx with rfl | ⟨π, hπ, rfl⟩
  · have hb := (ArtinGaloisProofs.ClearingLinearPolynomial.baseOK_of_ax c W hW).2.2.2 none (Or.inr rfl) r hr
    refine Summable.of_nonneg_of_le (fun p => sq_nonneg _) (fun p => ?_) hb
    have : ‖sh W.φ (r : ℂ) p‖ ≤ ‖sh (dt B none) (r : ℂ) p‖ := by
      unfold sh TowerWithFamilies.φ off dt
      split_ifs <;> simp; positivity
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  · exact hW.a4.summ π hπ r hr

theorem norm_sc (q : ℂ[X]) (σ : ℂ) :
    ‖(q.leadingCoeff * exp (-σ) ^ q.natDegree)⁻¹‖ = ‖q.leadingCoeff‖⁻¹ * Real.exp (σ.re * q.natDegree) := by
  rw [norm_inv, norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re, mul_inv, ← Real.exp_nat_mul,
    ← Real.exp_neg]
  congr 2; ring

theorem P_bd (q : ℂ[X]) {m : ℕ} (σ : Fin m → ℂ) (w : ℂ) (b : ℝ) (hw : w.re ≤ b) (hσ : ∀ j, b - (σ j).re ≤ 1)
    (hσ2 : ∀ j, (σ j).re ≤ 2) :
    ‖(∏ j, MonicRescaling q (exp (-σ j))).eval (exp w)‖ ≤
      (‖q.leadingCoeff‖⁻¹ * Real.exp (2 * q.natDegree) *
        ((∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖) * 3 ^ q.natDegree)) ^ m := by
  rw [eval_prod, norm_prod]
  refine le_trans (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_) (le_of_eq (by simp :
    ∏ _j : Fin m, (‖q.leadingCoeff‖⁻¹ * Real.exp (2 * q.natDegree) *
        ((∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖) * 3 ^ q.natDegree)) = _))
  rw [rescaledMonic_eval, norm_mul, norm_sc]
  have hx : ‖exp (-σ j) * exp w‖ ≤ 3 := by
    rw [← Complex.exp_add, Complex.norm_exp]
    have : (-σ j + w).re ≤ 1 := by simp; linarith [hσ j]
    calc Real.exp (-σ j + w).re ≤ Real.exp 1 := Real.exp_le_exp.2 this
      _ ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
  refine mul_le_mul ?_ (eval_bd q (by norm_num) hx) (norm_nonneg _) (by positivity)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have := hσ2 j
  nlinarith [(Nat.cast_nonneg q.natDegree : (0:ℝ) ≤ q.natDegree)]

end ArtinGaloisProofs.BlockClearingProof
