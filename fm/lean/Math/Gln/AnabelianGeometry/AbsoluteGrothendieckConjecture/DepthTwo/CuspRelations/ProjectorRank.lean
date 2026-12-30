import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.ValueAtZero

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Matrix

theorem pj2_alg {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (P L : Matrix n n K) (hPP : P * P = P) (hL : IsUnit L.det) (h : (1 - P) * L = L * Pᵀ) :
    P.rank * 2 = Fintype.card n := by
  have e1 : (1 - P).rank = P.rank := by
    rw [← rank_mul_eq_left_of_isUnit_det L (1 - P) hL, h,
      rank_mul_eq_right_of_isUnit_det L Pᵀ hL, rank_transpose]
  have hk : LinearMap.range (Matrix.toLin' (1 - P)) = LinearMap.ker (Matrix.toLin' P) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        mul_sub, mul_one, hPP, sub_self, Matrix.zero_mulVec]
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
      refine ⟨v, ?_⟩
      rw [Matrix.toLin'_apply, Matrix.sub_mulVec, hv, Matrix.one_mulVec, sub_zero]
  have e2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' P)
  have h1 : Module.finrank K (LinearMap.range (Matrix.toLin' P)) = P.rank := rfl
  have h2 : Module.finrank K (LinearMap.range (Matrix.toLin' (1 - P))) = (1 - P).rank := rfl
  rw [hk] at h2
  rw [Module.finrank_fintype_fun_eq_card] at e2
  omega

theorem pj2_monoDet {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (s : n → K) (hs : ∀ i, s i ≠ 0) (π : Equiv.Perm n) :
    IsUnit (Matrix.of fun k j => if j = π k then s k else 0 : Matrix n n K).det := by
  apply Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun j m => if j = π m then (s m)⁻¹ else 0)
  ext k m
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (π k)]
  · by_cases hkm : k = m
    · subst hkm; simp [hs k]
    · have : π k ≠ π m := fun h => hkm (π.injective h)
      simp [hkm, this]
  · intro j _ hj; simp [hj]
  · simp

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem pj2_coeffMul {h : ℕ} (F G : MvPowerSeries (Fin h) ℂ_[p]) (i : Fin h) :
    coeff (Finsupp.single i 1) (F * G) =
      coeff 0 F * coeff (Finsupp.single i 1) G + coeff (Finsupp.single i 1) F * coeff 0 G := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

theorem pj2_L0 {h : ℕ} (a : Fin h) : coeff 0 (logOneAddXPadicComplex p a) = 0 := by
  show (if (0 : Fin h →₀ ℕ) = Finsupp.single a ((0 : Fin h →₀ ℕ) a) ∧ 0 < (0 : Fin h →₀ ℕ) a then
    (-1 : ℂ_[p]) ^ ((0 : Fin h →₀ ℕ) a + 1) / (((0 : Fin h →₀ ℕ) a : ℕ) : ℂ_[p]) else 0) = 0
  simp

theorem pj2_L1 {h : ℕ} (a i : Fin h) :
    coeff (Finsupp.single i 1) (logOneAddXPadicComplex p a) = if a = i then 1 else 0 := by
  show (if Finsupp.single i 1 = Finsupp.single a ((Finsupp.single i 1 : Fin h →₀ ℕ) a) ∧
      0 < (Finsupp.single i 1 : Fin h →₀ ℕ) a then
    (-1 : ℂ_[p]) ^ ((Finsupp.single i 1 : Fin h →₀ ℕ) a + 1) /
      (((Finsupp.single i 1 : Fin h →₀ ℕ) a : ℕ) : ℂ_[p]) else 0) = _
  by_cases hai : a = i
  · subst hai; simp
  · have : (Finsupp.single i 1 : Fin h →₀ ℕ) a = 0 := by
      rw [Finsupp.single_apply]; simp [Ne.symm hai]
    simp [this, hai]

theorem pj2_E1 {h : ℕ} (P : Matrix (Fin h) (Fin h) ℂ_[p]) (f : MvPowerSeries (Fin h) ℂ_[p])
    (i : Fin h) :
    coeff (Finsupp.single i 1) (logDerivation p P f) = ∑ j, P i j * coeff (Finsupp.single j 1) f := by
  unfold logDerivation
  simp only [map_sum, map_smul, smul_eq_mul, pj2_coeffMul, pj2_L0, pj2_L1,
    coeff_zero_invariantDerivation, zero_mul, zero_add, ite_mul, one_mul]
  simp [Finset.sum_ite_eq']

theorem pj2_core {g : ℕ} (c : ℂ_[p])
    (Th : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p])
    (hPP : senMatrixConstTerm p Th * senMatrixConstTerm p Th = senMatrixConstTerm p Th)
    (f : Fin (g * 2) → MvPowerSeries (Fin (g * 2)) ℂ_[p]) (s : Fin (g * 2) → ℂ_[p])
    (π : Equiv.Perm (Fin (g * 2))) (hs : ∀ i, s i ≠ 0) (h0 : ∀ i, coeff 0 (f i) = 0)
    (hlin : ∀ i m, coeff (Finsupp.single m 1) (f i) = if m = π i then s i else 0)
    (hB : oneSubSenMatrix p c Th *ᵥ f = fun i => logDerivation p (senMatrixConstTerm p Th) (f i)) :
    (senMatrixConstTerm p Th).rank = g := by
  set P := senMatrixConstTerm p Th with hPdef
  set L : Matrix (Fin (g * 2)) (Fin (g * 2)) ℂ_[p] :=
    Matrix.of fun k j => if j = π k then s k else 0 with hLdef
  have hA0 : ∀ k m, coeff 0 (oneSubSenMatrix p c Th k m) = (1 - P) k m := by
    intro k m
    have := congrFun (congrFun (oneSubSenMatrixAtZero_holds p (g * 2) (g * 2) c Th 0).1 k) m
    simpa [seriesMatrixEval, ev0_eq] using this
  have key : (1 - P) * L = L * Pᵀ := by
    ext k i
    have := congrArg (fun v => coeff (Finsupp.single i 1) (v k)) hB
    simp only [Matrix.mulVec, dotProduct, map_sum, pj2_coeffMul, h0, mul_zero, add_zero,
      hA0, pj2_E1, hlin] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hLdef, Matrix.of_apply]
    rw [this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have := pj2_alg P L hPP (pj2_monoDet s hs π) key
  rw [Fintype.card_fin] at this
  omega

theorem Proj2_of (h1 : senProjIdempotent p) (hA : foxDerivativeEigenvector p)
    (hB : eigenvectorLogDerivationEq p) : senProjRank p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e hp2 hHyp H a U hFox k Th hMat hDer
  obtain ⟨rh, s, q, π, hs, hval, hlin, heq⟩ := hA H0 V g gen ρ e hp2 hHyp H a U hFox
  have hPP := h1 H0 V g gen ρ e hp2 hHyp H a U hFox k Th hMat hDer
  have hBv := hB H0 V g gen ρ e hp2 hHyp H a U hFox k Th hMat hDer rh heq
  refine pj2_core p (sharpRootEpsilonSubOne p hp2 k) Th hPP (fun i => seriesToPadicComplex p (rh i)) s π hs ?_ hlin hBv
  intro i
  have h0 := hval 0 0 (fun m => by simp) i
  rw [show evalPadicIntSeries p 0 (rh i) = evalCpPowerSeries p 0 (seriesToPadicComplex p (rh i)) from rfl, ev0_eq] at h0
  simpa using h0

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
