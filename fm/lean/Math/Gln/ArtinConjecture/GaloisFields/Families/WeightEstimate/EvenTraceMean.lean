import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.OddTraceMean
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.BaseChangeLemmaOfInputs

def TorusC : Prop := ∀ (n m : ℕ), 2 ≤ m → Even m → 2 * m ≤ n →
  ArtinGalois.AutomorphicAnalyticInputs.torusMean (fun x : Fin n → ℂ => (1 + ∑ j, (x j ^ m + (x j)⁻¹ ^ m)) * ((‖ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp 0 x‖ ^ 2 : ℝ) : ℂ)) = 0

theorem tSp_pow_sum (n m : ℕ) (x : Fin n → ℂ) :
    ∑ a : Fin (2 * n + 1), (tSp x a) ^ m = 1 + ∑ j, (x j ^ m + (x j)⁻¹ ^ m) := by
  rw [Fin.sum_univ_succ]
  congr 1
  · simp [tSp]
  · have e : ∀ a : Fin (2 * n), tSp x a.succ = if h : a.val < n then x ⟨a.val, h⟩ else (x ⟨2 * n - 1 - a.val, by omega⟩)⁻¹ := by
      intro a
      unfold tSp
      simp only [Fin.val_succ]
      rw [dif_neg (by omega)]
      by_cases h : a.val < n
      · rw [dif_pos (by omega), dif_pos h]
        exact congrArg x (Fin.ext (by simp))
      · rw [dif_neg (by omega), dif_neg h]
        exact congrArg (fun y => (x y)⁻¹) (Fin.ext (by simp; omega))
    simp only [e]
    rw [Finset.sum_add_distrib]
    set G : Fin (2 * n) → ℂ := fun a => (if h : a.val < n then x ⟨a.val, h⟩ else (x ⟨2 * n - 1 - a.val, by omega⟩)⁻¹) ^ m
      with hG
    rw [← Equiv.sum_comp (finCongr (by ring : n + n = 2 * n)) G, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hG, finCongr_apply, Fin.val_cast, Fin.val_castAdd, dif_pos j.isLt]
    · rw [← Equiv.sum_comp (Fin.revPerm) (fun j => (x j)⁻¹ ^ m)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hG, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.revPerm_apply]
      rw [dif_neg (by omega)]
      refine congrArg (fun y => (x y)⁻¹ ^ m) (Fin.ext ?_)
      simp only [Fin.val_rev]
      omega


theorem diag_tSp_mem (n : ℕ) (sp : Prop) (hsp : ¬ sp) (x : Fin n → ℂ) (hx : ∀ j, ‖x j‖ = 1) :
    ∃ hU : Matrix.diagonal (tSp x) ∈ ArtinGalois.AW.OddUnitaryGroup n, (⟨Matrix.diagonal (tSp x), hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ grp n sp := by
  have hx0 : ∀ j, x j ≠ 0 := fun j h => by have := hx j; rw [h, norm_zero] at this; exact zero_ne_one this
  have hd : ∀ a, ‖tSp x a‖ = 1 := by
    intro a
    unfold tSp
    split_ifs
    · simp
    · exact hx _
    · rw [norm_inv, hx, inv_one]
  have hU : Matrix.diagonal (tSp x) ∈ ArtinGalois.AW.OddUnitaryGroup n := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext a
    rw [Pi.star_apply, show star (tSp x a) = conj (tSp x a) from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hd a]
    norm_num
  refine ⟨hU, ?_⟩
  show if sp then _ else _
  rw [if_neg hsp]
  refine ⟨?_, ?_⟩
  · ext i j
    show ((Matrix.diagonal (tSp x))ᵀ * DegenerateAlternatingMatrix n * Matrix.diagonal (tSp x)) i j = DegenerateAlternatingMatrix n i j
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    unfold DegenerateAlternatingMatrix
    simp only [Matrix.of_apply]
    by_cases h : i.val + j.val = 2 * n + 1
    · rw [if_pos h]
      have hprod : tSp x i * tSp x j = 1 := by
        unfold tSp
        have hi0 : i.val ≠ 0 := by have := j.isLt; omega
        have hj0 : j.val ≠ 0 := by have := i.isLt; omega
        rw [dif_neg hi0, dif_neg hj0]
        by_cases hi : i.val ≤ n
        · have hj : ¬ j.val ≤ n := by omega
          rw [dif_pos hi, dif_neg hj]
          have e : (⟨i.val - 1, by omega⟩ : Fin n) = ⟨2 * n - j.val, by omega⟩ := Fin.ext (by simp; omega)
          rw [e, mul_inv_cancel₀ (hx0 _)]
        · have hj : j.val ≤ n := by omega
          rw [dif_neg hi, dif_pos hj]
          have e : (⟨j.val - 1, by omega⟩ : Fin n) = ⟨2 * n - i.val, by omega⟩ := Fin.ext (by simp; omega)
          rw [e, inv_mul_cancel₀ (hx0 _)]
      calc tSp x i * (if i < j then (1 : ℂ) else -1) * tSp x j = (tSp x i * tSp x j) * (if i < j then 1 else -1) := by ring
        _ = _ := by rw [hprod, one_mul]
    · rw [if_neg h]; ring
  · ext a
    show (Matrix.diagonal (tSp x) *ᵥ (Pi.single (0 : Fin (2 * n + 1)) (1 : ℂ) : Fin (2 * n + 1) → ℂ)) a =
      (Pi.single (0 : Fin (2 * n + 1)) (1 : ℂ) : Fin (2 * n + 1) → ℂ) a
    rw [Matrix.mulVec_diagonal]
    by_cases ha : a = 0
    · subst ha; simp [tSp]
    · simp [ha]


theorem symplectic_even (hWS : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic) (hT : TorusC) (n : ℕ) (sp : Prop) (hsp : ¬ sp) (m : ℕ) (h2 : 2 ≤ m)
    (he : Even m) (h2m : 2 * m ≤ n) (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∫ g, ((g.val.val ^ m : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).trace ∂μ = 0 := by
  have hF : (fun g : grp n sp => ((g.val.val ^ m : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).trace) ∈ TracePolynomials n sp :=
    Algebra.subset_adjoin ⟨m, Or.inl rfl⟩
  rw [hWS n sp hsp μ inferInstance inferInstance _ hF]
  have key : ArtinGalois.AutomorphicAnalyticInputs.torusMean (fun x => (fun g : grp n sp => ((g.val.val ^ m : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)).trace)
        (ArtinGalois.PW.mkG n sp (Matrix.diagonal (tSp x))) * ((‖ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp 0 x‖ ^ 2 : ℝ) : ℂ)) =
      ArtinGalois.AutomorphicAnalyticInputs.torusMean (fun x : Fin n → ℂ => (1 + ∑ j, (x j ^ m + (x j)⁻¹ ^ m)) * ((‖ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp 0 x‖ ^ 2 : ℝ) : ℂ)) := by
    unfold ArtinGalois.AutomorphicAnalyticInputs.torusMean
    congr 1
    funext θ
    set x : Fin n → ℂ := fun i => Complex.exp (2 * Real.pi * Complex.I * θ i) with hxd
    have hx : ∀ j, ‖x j‖ = 1 := fun j => by
      simp only [hxd]
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (θ j : ℂ)) = ((2 * Real.pi * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    obtain ⟨hU, hG⟩ := diag_tSp_mem n sp hsp x hx
    have hmk : (ArtinGalois.PW.mkG n sp (Matrix.diagonal (tSp x))).val.val = Matrix.diagonal (tSp x) := by
      have h : ∃ hU : Matrix.diagonal (tSp x) ∈ ArtinGalois.AW.OddUnitaryGroup n, (⟨Matrix.diagonal (tSp x), hU⟩ : ArtinGalois.AW.OddUnitaryGroup n) ∈ grp n sp :=
        ⟨hU, hG⟩
      rw [ArtinGalois.PW.mkG, dif_pos h]
    show ((ArtinGalois.PW.mkG n sp (Matrix.diagonal (tSp x))).val.val ^ m).trace * _ = _
    rw [hmk, Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp only [Pi.pow_apply]
    rw [tSp_pow_sum]
  rw [key, hT n m h2 he h2m, mul_zero]

theorem trMean (hT : TorusC) : TrMean := by
  intro hWU hWS n sp m hm1 h2m μ hprob hinv
  by_cases hsp : sp
  · rw [if_pos hsp]; exact integral_trace_pow_eq_zero n sp hsp m hm1 (by omega) μ
  · rw [if_neg hsp]
    by_cases ho : Odd m
    · rw [if_pos ho]; exact integral_trace_pow_eq_one_of_odd n sp hsp m ho μ
    · rw [if_neg ho]
      have he : Even m := Nat.not_odd_iff_even.1 ho
      exact symplectic_even hWS hT n sp hsp m (by obtain ⟨k, hk⟩ := he; omega) he h2m μ

end ArtinGaloisProofs.TraceWeightEstimate
