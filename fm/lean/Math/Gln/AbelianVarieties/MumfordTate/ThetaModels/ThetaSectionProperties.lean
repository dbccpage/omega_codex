import Gln.AbelianVarieties.MumfordTate.ThetaModels.ThetaAlgebraicDependence
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.GaloisLaw
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Basic

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

open Abc.ThetaFunction Bridge

theorem theta_eq_realTheta_split {Ω : Mat ℂ g} (h : Sieg Ω) (x) :
    thetaConstantWithChar Ω x = Abc.ThetaFunction.realTheta Ω (Bridge.sp x) := by
  rw [thetaConstantWithChar, realTheta, riemannTheta, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← expPiI_add, expPiI]
  congr 2
  have s : rc (fs x) ⬝ᵥ Ω *ᵥ zc l = zc l ⬝ᵥ Ω *ᵥ rc (fs x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.1.eq, dotProduct_comm]
  change _ = rc (fs x) ⬝ᵥ (Ω *ᵥ rc (fs x) + rc (sn x)) +
    zc l ⬝ᵥ (Ω *ᵥ zc l + 2 • (Ω *ᵥ rc (fs x) + rc (sn x)))
  simp only [mulVec_add, add_dotProduct, dotProduct_add, two_smul, s]
  ring

theorem periodMatrix_eq_blockPeriodMatrix (Ω : Mat ℂ g) : NormalizedPeriodMatrix Ω = Bridge.PP Ω := rfl

def pairFunctionOnSingleVector (G : RealVector (Fin g) → ℂ) : (Fin (g + g) → ℝ) → ℂ := fun x => G (sp x)

theorem exists_eq_pairFunctionOnSingleVector (F : (Fin (g + g) → ℝ) → ℂ) : ∃ G, F = pairFunctionOnSingleVector G :=
  ⟨fun a => F ((spL g).symm a), funext fun x => congrArg F ((spL g).symm_apply_apply x).symm⟩

theorem splitVector_surjective {R : Type} (a : (Fin g → R) × (Fin g → R)) : ∃ x, sp x = a := by
  refine ⟨Fin.append a.1 a.2, ?_⟩
  ext i
  · exact Fin.append_left _ _ _
  · exact Fin.append_right _ _ _

theorem pairFunctionOnSingleVector_injective {G G' : RealVector (Fin g) → ℂ} (h : pairFunctionOnSingleVector G = pairFunctionOnSingleVector G') : G = G' := by
  funext a
  obtain ⟨x, rfl⟩ := splitVector_surjective a
  exact congrFun h x

theorem theta_eq_pairFunctionOnSingleVector_realTheta {Ω : Mat ℂ g} (h : Sieg Ω) : thetaConstantWithChar Ω = pairFunctionOnSingleVector (realTheta Ω) := funext (theta_eq_realTheta_split h)

theorem symplecticForm_eq_realSymplectic_splitVector (x y : Fin (g + g) → ℝ) : RealAlternatingForm x y = realSymplectic (sp x) (sp y) := realSymplecticForm_eq_dotProduct_sub x y

theorem translate_pairFunctionOnSingleVector (b) (G : RealVector (Fin g) → ℂ) : tr b (pairFunctionOnSingleVector G) = pairFunctionOnSingleVector (levelTranslate 1 (sp b) G) := by
  funext x
  change _ = expPiI _ * G (sp (x + b))
  rw [tr, symplecticForm_eq_realSymplectic_splitVector, ee, expPiI]
  congr 2
  push_cast
  ring

theorem isSection_pairFunctionOnSingleVector_iff {Ω : Mat ℂ g} {G} : IsSec Ω (pairFunctionOnSingleVector G) ↔ IsHolomorphicSection Ω 1 G := by
  refine exists_congr fun f => and_congr_right fun _ => ⟨fun h a => ?_, fun h x => ?_⟩
  · obtain ⟨x, rfl⟩ := splitVector_surjective a
    have := h x
    rw [periodMatrix_eq_blockPeriodMatrix, periodMatrix_mulVec_ofReal_eq_periodPoint] at this
    rw [ofReal_one, one_mul]
    exact this
  · have := h (sp x)
    rw [ofReal_one, one_mul] at this
    rw [periodMatrix_eq_blockPeriodMatrix, periodMatrix_mulVec_ofReal_eq_periodPoint]
    exact this

theorem splitVector_intCast_eq_latticeVector (l : Fin (g + g) → ℤ) : sp (zr l) = latticeVector (sp l) := rfl

theorem splitVector_characteristic_eq_realCharacteristic (β : CharacteristicVector₂ (g + g)) : sp (ch β) = realCharacteristic (m := 4) (sp β) := rfl

theorem translate_characteristic_theta_apply {Ω : Mat ℂ g} (h : Sieg Ω) (β x) : tr (ch β) (thetaConstantWithChar Ω) x = T Ω (sp β) (sp x) := by
  rw [theta_eq_pairFunctionOnSingleVector_realTheta h, translate_pairFunctionOnSingleVector]
  rfl

theorem facts_sign {Ω : Mat ℂ g} {F} (h : Sieg Ω) (hF : SignSec Ω F) :
    ∃ (c : ℂ) (u : Fin (g + g) → ℤ), F = c • tr (rr 2 u) (thetaConstantWithChar Ω) := by
  obtain ⟨G, rfl⟩ := exists_eq_pairFunctionOnSingleVector F
  by_cases h0 : G = 0
  · exact ⟨0, 0, by rw [h0, zero_smul]; rfl⟩
  have k : ∀ l, ∃ ε : ℂ, ε ^ 2 = 1 ∧ levelTranslate 1 (latticeVector l) G = ε • G := fun l => by
    obtain ⟨l, rfl⟩ := splitVector_surjective l
    obtain ⟨ε, e, k⟩ := hF.2 l
    rw [translate_pairFunctionOnSingleVector] at k
    exact ⟨ε, e, pairFunctionOnSingleVector_injective k⟩
  choose ε e k using k
  have p : ∀ l, levelTranslate 1 (((2 : ℕ) : ℝ) • latticeVector l) G = G := fun l => by
    have := congrArg (levelTranslate 1 (latticeVector l)) (k l)
    rw [levelTranslate_levelTranslate, levelTranslate_one_smul, k, smul_smul, ← sq, e, one_smul,
      realSymplectic_self_eq_zero] at this
    simpa [two_smul, expPiI_zero] using this
  obtain ⟨b, hb⟩ : ∃ b : LevelIndex (Fin g) 2, eigenPart b G ≠ 0 := by
    by_contra n
    push Not at n
    have := sum_eigenPart (m := 2) (F := G)
    simp only [n, Finset.sum_const_zero] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h0 this.symm
  obtain ⟨c, hc⟩ := exists_eigenPart_eq_smul h even_two (isSection_pairFunctionOnSingleVector_iff.1 hF.1) p b
  obtain ⟨s, hs⟩ : ∃ s : ℂ, eigenPart b G = s • G := by
    simp only [eigenPart, latticeAction, k, smul_smul]
    exact ⟨_, (Finset.sum_smul).symm⟩
  have s0 : s ≠ 0 := fun z => hb (by rw [hs, z, zero_smul])
  obtain ⟨u, rfl⟩ := splitVector_surjective b
  refine ⟨s⁻¹ * c, fun i => (u i : ℕ), ?_⟩
  have : sp (rr 2 fun i => ((u i : ℕ) : ℤ)) = realCharacteristic (m := 2) (sp u) := by
    ext i <;> simp [sp, rr, realCharacteristic]
  rw [theta_eq_pairFunctionOnSingleVector_realTheta h, translate_pairFunctionOnSingleVector, this]
  change _ = pairFunctionOnSingleVector ((s⁻¹ * c) • levelTranslate 1 (realCharacteristic (m := 2) (sp u)) (realTheta Ω))
  rw [← smul_smul, ← hc, hs, smul_smul, inv_mul_cancel₀ s0, one_smul]

theorem ofReal_mulVec_eq_complexify_mulVec {n : ℕ} (T : Mat ℝ n) (x) : rc (T *ᵥ x) = cx T *ᵥ rc x := by
  ext i
  simp [rc, cx, mulVec, dotProduct]

theorem facts_act {k T : Mat ℝ (g + g)} {F} (hk : IsSymplecticMatrix k) (hT : IsSymplecticMatrix T)
    (hF : IsSec (per (cx k)) F) : IsSec (per (cx (k * T))) fun x => F (T *ᵥ x) := by
  obtain ⟨G, rfl⟩ := exists_eq_pairFunctionOnSingleVector F
  have u : InU (cx k) := ⟨k, hk, Sim.refl _⟩
  have u' : InU (cx (k * T)) := ⟨_, hk.mul hT, Sim.refl _⟩
  obtain ⟨A, hA, e⟩ := u.factor
  obtain ⟨A', -, e'⟩ := u'.factor
  have m : NormalizedPeriodMatrix (per (cx k)) * cx T = A⁻¹ * A' * NormalizedPeriodMatrix (per (cx (k * T))) := by
    rw [Matrix.mul_assoc, ← e', complexifyMatrix_mul₂, ← Matrix.mul_assoc _ (cx k), e, Matrix.mul_assoc A,
      ← Matrix.mul_assoc A⁻¹, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hA), Matrix.one_mul]
  let L : RealVector (Fin g) →ₗ[ℝ] RealVector (Fin g) :=
    (spL g).toLinearMap ∘ₗ T.mulVecLin ∘ₗ (spL g).symm.toLinearMap
  have hL : ∀ x, L (sp x) = sp (T *ᵥ x) := fun x =>
    congrArg (fun y => sp (T *ᵥ y)) ((spL g).symm_apply_apply x)
  have := IsHolomorphicSection.prod (k := 1) u'.sieg (α := Unit) (W := fun _ => per (cx k))
    (fun _ => u.sieg) (l := fun _ => 1) (G := fun _ => G) (fun _ => isSection_pairFunctionOnSingleVector_iff.1 hF) (fun _ => L)
    (fun _ => A⁻¹ * A') (fun _ a => by
      obtain ⟨x, rfl⟩ := splitVector_surjective a
      rw [hL, ← periodMatrix_mulVec_ofReal_eq_periodPoint, ← periodMatrix_mulVec_ofReal_eq_periodPoint, ofReal_mulVec_eq_complexify_mulVec, mulVec_mulVec, mulVec_mulVec, ← periodMatrix_eq_blockPeriodMatrix, ← periodMatrix_eq_blockPeriodMatrix, m])
    (fun a b => by
      obtain ⟨x, rfl⟩ := splitVector_surjective a
      obtain ⟨y, rfl⟩ := splitVector_surjective b
      simp only [hL, ← symplecticForm_eq_realSymplectic_splitVector, Finset.univ_unique, Finset.sum_singleton, RealAlternatingForm]
      rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec,
        ← Matrix.mul_assoc, hT])
  convert isSection_pairFunctionOnSingleVector_iff.2 this using 2 with x
  simp [pairFunctionOnSingleVector, hL]

theorem facts_big {Ω : Mat ℂ g} (h : Sieg Ω) : ∃ x, 1 ≤ ‖thetaConstantWithChar Ω x‖ := by
  have c : Continuous fun x : Fin g → ℝ => ‖realTheta Ω (0, x)‖ :=
    ((IsPeriodMatrix.isHolomorphicSection_realTheta h).continuous.comp (by fun_prop)).norm
  obtain ⟨y, -, hy⟩ := (isCompact_Icc (a := (0 : Fin g → ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, le_rfl, zero_le_one⟩ c.continuousOn
  obtain ⟨x, hx⟩ := splitVector_surjective ((0 : Fin g → ℝ), y)
  refine ⟨x, ?_⟩
  rw [theta_eq_realTheta_split h, hx]
  have e := fourierCoefficient_realTheta h 0
  have z : complexOfReal (0 : Fin g → ℝ) = 0 := by ext; simp [complexOfReal]
  have z' : complexOfInt (0 : Fin g → ℤ) = 0 := by ext; simp [complexOfInt]
  simp only [fourierCoefficient, z, z', zero_dotProduct, mul_zero, add_zero, neg_zero, expPiI_zero,
    one_mul] at e
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := unitCube (0 : Fin g → ℝ)) (f := fun x => realTheta Ω (0, x)) (C := ‖realTheta Ω (0, y)‖)
    (by rw [volume_unitCube]; exact ENNReal.one_lt_top) fun x hx => hy (unitCube_subset_Icc hx)
  rwa [e, norm_one, MeasureTheory.Measure.real, volume_unitCube, ENNReal.toReal_one,
    mul_one] at this

theorem facts (g : ℕ) : Facts g where
  sec Ω h := by
    rw [theta_eq_pairFunctionOnSingleVector_realTheta h]
    exact isSection_pairFunctionOnSingleVector_iff.2 (IsPeriodMatrix.isHolomorphicSection_realTheta h)
  per Ω h l := by
    rw [theta_eq_pairFunctionOnSingleVector_realTheta h, translate_pairFunctionOnSingleVector, splitVector_intCast_eq_latticeVector, IsPeriodMatrix.levelTranslate_latticeVector_realTheta h]
    rfl
  uniq Ω F h hF k := by
    obtain ⟨G, rfl⟩ := exists_eq_pairFunctionOnSingleVector F
    obtain ⟨c, rfl⟩ := IsPeriodMatrix.exists_eq_smul_realTheta h (isSection_pairFunctionOnSingleVector_iff.1 hF) fun l => by
      obtain ⟨l, rfl⟩ := splitVector_surjective l
      have := k l
      rw [translate_pairFunctionOnSingleVector] at this
      exact pairFunctionOnSingleVector_injective this
    exact ⟨c, by rw [theta_eq_pairFunctionOnSingleVector_realTheta h]; rfl⟩
  sign Ω F h hF := facts_sign h hF
  trans Ω F b h hF := by
    obtain ⟨G, rfl⟩ := exists_eq_pairFunctionOnSingleVector F
    rw [translate_pairFunctionOnSingleVector]
    exact isSection_pairFunctionOnSingleVector_iff.2 ((isSection_pairFunctionOnSingleVector_iff.1 hF).levelTranslate h _)
  act k T F hk hT hF := facts_act hk hT hF
  nz Ω h x := by
    obtain ⟨β, hβ⟩ := th_nz h (periodPoint Ω (sp x))
    obtain ⟨β, rfl⟩ := splitVector_surjective β
    refine ⟨β, fun z => ?_⟩
    have := translate_characteristic_theta_apply h β x
    rw [tr, z, mul_zero, T_eq h] at this
    exact mul_ne_zero (expPiI_apply_ne_zero _) hβ this.symm
  inj Ω h x y c k := by
    have := th_inj h (x := sp x) (y := sp y)
      (c := (expPiI (qq Ω (sp x)))⁻¹ * (c * expPiI (qq Ω (sp y)))) fun β => by
        obtain ⟨β, rfl⟩ := splitVector_surjective β
        have := k β
        rw [translate_characteristic_theta_apply h, translate_characteristic_theta_apply h, T_eq h, T_eq h] at this
        rw [mul_assoc, mul_assoc, ← this, inv_mul_cancel_left₀ (expPiI_apply_ne_zero _)]
    choose l hl using (split_mem_realLattice_iff (x := x - y)).1 this
    exact ⟨l, funext hl⟩
  big Ω h := facts_big h

end MumfordTateTateForms
