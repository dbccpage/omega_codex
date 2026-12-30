import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.CongruenceJacobian
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

def GindikinOperatorAtOne {N d : ℕ} (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (s : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => ∫ y in PosDefHermitianCone N, GindikinIntegrandAtBase ξ (one N) s y a b

def IntOne : Prop := ∀ (N : ℕ), 0 < N → ∀ (k : Fin N → ℤ), StrictAnti k → ∀ (d : ℕ)
  (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ),
  (∃ ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ, (∀ g, ξ' g = (ξ g⁻¹)ᵀ) ∧ IsHighestWeightRep₂ (fun i => k i + i.val) ξ') →
  ∃ r : ℝ, ∀ s : ℂ, r < s.re → ∀ a b : Fin d, IntegrableOn (fun y => GindikinIntegrandAtBase ξ (one N) s y a b) (PosDefHermitianCone N)

def CommOne : Prop := ∀ (N d : ℕ) (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (s : ℂ),
  (∀ a b : Fin d, IntegrableOn (fun y => GindikinIntegrandAtBase ξ (one N) s y a b) (PosDefHermitianCone N)) →
  ∀ u : GL (Fin N) ℂ, u.val * u.valᴴ = 1 → ξ u * GindikinOperatorAtOne ξ s = GindikinOperatorAtOne ξ s * ξ u

def SchurU : Prop := ∀ (N d : ℕ) (w : Fin N → ℤ) (ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ), IsHighestWeightRep₂ w ξ' →
  ∀ M : Matrix (Fin d) (Fin d) ℂ, (∀ u : GL (Fin N) ℂ, u.val * u.valᴴ = 1 → ξ' u * M = M * ξ' u) →
  ∃ c : ℂ, M = c • (1 : Matrix (Fin d) (Fin d) ℂ)

def CoefOne : Prop := ∀ (N : ℕ), 0 < N → ∀ (k : Fin N → ℤ), StrictAnti k → ∀ (d : ℕ)
  (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ),
  (∃ ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ, (∀ g, ξ' g = (ξ g⁻¹)ᵀ) ∧ IsHighestWeightRep₂ (fun i => k i + i.val) ξ') →
  ArtinGalois.AutZ.ArchimedeanIntegralFormula → ∃ r : ℝ, ∀ s : ℂ, r < s.re → (∀ a b : Fin d, IntegrableOn (fun y => GindikinIntegrandAtBase ξ (one N) s y a b) (PosDefHermitianCone N)) →
  ∀ c : ℂ, GindikinOperatorAtOne ξ s = c • (1 : Matrix (Fin d) (Fin d) ℂ) →
  c = (2 * Real.pi * I) ^ (N * (N - 1) / 2) * ∏ i, Gamma (s + ((k i : ℤ) : ℂ))

theorem sigOne_of (hI : IntOne) (hC : CommOne) (hS : SchurU) (hF : CoefOne) : SigOne := by
  intro N hN k hk d ξ hw hKZ
  obtain ⟨r1, hr1⟩ := hI N hN k hk d ξ hw
  obtain ⟨r2, hr2⟩ := hF N hN k hk d ξ hw hKZ
  obtain ⟨ξ', hξ', hHW⟩ := hw
  refine ⟨max r1 r2, fun s hs a b => ?_⟩
  have hint := hr1 s (lt_of_le_of_lt (le_max_left _ _) hs)
  refine ⟨hint a b, ?_⟩
  have hcomm : ∀ u : GL (Fin N) ℂ, u.val * u.valᴴ = 1 → ξ' u * (GindikinOperatorAtOne ξ s)ᵀ = (GindikinOperatorAtOne ξ s)ᵀ * ξ' u := by
    intro u hu
    have hu' : (u⁻¹).val * (u⁻¹).valᴴ = 1 := by
      have h1 : u.valᴴ = u⁻¹.val := by
        rw [← mul_eq_one_comm] at hu
        calc u.valᴴ = u.valᴴ * (u.val * u⁻¹.val) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          _ = u⁻¹.val := by rw [← mul_assoc, hu, one_mul]
      rw [← h1, conjTranspose_conjTranspose, ← mul_eq_one_comm, hu]
    have := hC N d ξ s hint u⁻¹ hu'
    rw [hξ', ← transpose_mul, ← transpose_mul, this]
  obtain ⟨c, hc⟩ := hS N d _ ξ' hHW _ hcomm
  have hM : GindikinOperatorAtOne ξ s = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [← transpose_transpose (GindikinOperatorAtOne ξ s), hc, transpose_smul, transpose_one]
  have hval := hr2 s (lt_of_le_of_lt (le_max_right _ _) hs) hint c hM
  have := congrFun (congrFun hM a) b
  simp only [GindikinOperatorAtOne, of_apply, Matrix.smul_apply, smul_eq_mul] at this
  rw [this, ← hval]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, one_apply_ne hab]

theorem commOne_holds : CommOne := by
  intro N d ξ s hint u hu
  have hg : hm (one N) = u.val * u.valᴴ := by rw [hermitianMatrix_one, hu]
  have hud : u.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero
  have hns : Complex.normSq u.val.det = 1 := by
    have := congrArg Matrix.det hu
    rw [det_mul, det_conjTranspose, det_one, Complex.star_def, Complex.mul_conj] at this
    exact_mod_cast this
  have hmk : GeneralLinearGroup.mkOfDetNeZero u.val hud = u := Units.ext rfl
  have hU : IsUnit u.val := u.isUnit
  have hPD : ∀ y, un (u.val * hm y * u.valᴴ) ∈ PosDefHermitianCone N ↔ y ∈ PosDefHermitianCone N := fun y => by
    simp only [PosDefHermitianCone, Set.mem_ofPred_eq]
    rw [hermitianMatrix_hermitianCoords₂ (herm_conj u.val y), ← star_eq_conjTranspose]
    exact hU.posDef_star_right_conjugate_iff
  have key : ∀ a b, GindikinOperatorAtOne ξ s a b = ∑ a', ∑ b', ξ u a a' * GindikinOperatorAtOne ξ s a' b' * ξ u⁻¹ b' b := by
    intro a b
    have hpt : ∀ y, (PosDefHermitianCone N).indicator (fun y => GindikinIntegrandAtBase ξ (one N) s y a b) (un (u.val * hm y * u.valᴴ)) =
        ∑ a', ∑ b', ξ u a a' * (PosDefHermitianCone N).indicator (fun y => GindikinIntegrandAtBase ξ (one N) s y a' b') y * ξ u⁻¹ b' b := by
      intro y
      by_cases hy : y ∈ PosDefHermitianCone N
      · rw [Set.indicator_of_mem ((hPD y).2 hy)]
        have := gindikinIntegrandAtBase_congruence ξ s (one N) u.val hg hud y hy a b
        rw [hns, one_pow, ofReal_one, mul_one, hmk] at this
        rw [this]
        simp only [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (fun h => hy ((hPD y).1 h))]
        simp [Set.indicator_of_notMem hy]
    have hint' : ∀ a' b', Integrable (fun y => ξ u a a' * (PosDefHermitianCone N).indicator (fun y => GindikinIntegrandAtBase ξ (one N) s y a' b') y * ξ u⁻¹ b' b) :=
      fun a' b' => (((integrable_indicator_iff (measurableSet_posDefHermitianCone N)).2 (hint a' b')).const_mul _).mul_const _
    simp only [GindikinOperatorAtOne, of_apply]
    rw [← integral_indicator (measurableSet_posDefHermitianCone N), congJac_holds N u.val hud, hns, one_pow, ofReal_one, one_mul]
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun a' _ => integrable_finsetSum _ (fun b' _ => hint' a' b'))]
    simp_rw [integral_finsetSum _ (fun b' _ => hint' _ b'), integral_mul_const, integral_const_mul,
      integral_indicator (measurableSet_posDefHermitianCone N)]
  have hM : GindikinOperatorAtOne ξ s = ξ u * GindikinOperatorAtOne ξ s * ξ u⁻¹ := by
    ext a b
    rw [key a b]
    simp only [mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  calc ξ u * GindikinOperatorAtOne ξ s = ξ u * GindikinOperatorAtOne ξ s * ξ u⁻¹ * ξ u := by
        rw [mul_assoc _ (ξ u⁻¹), ← map_mul, inv_mul_cancel, map_one, mul_one]
    _ = GindikinOperatorAtOne ξ s * ξ u := by rw [← hM]

end ArtinGaloisProofs.GindikinIntegralSplit
