import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Theta.Lattice
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalPropertiesProofs
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.FourTermRelation
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.HolomorphicBlocks

set_option autoImplicit false

open scoped MatrixGroups UpperHalfPlane
open Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Theta

variable {g : ℕ}

section Blocks

variable {S T : Type} (a b c d a' b' c' d' : Mat S g)

theorem blk_map (f : S → T) : (AH.blk a b c d).map f = AH.blk (a.map f) (b.map f) (c.map f) (d.map f) :=
  congrArg (reindex _ _) (fromBlocks_map a b c d f)

theorem blk_transpose : (AH.blk a b c d)ᵀ = AH.blk aᵀ cᵀ bᵀ dᵀ :=
  congrArg (reindex _ _) (fromBlocks_transpose a b c d)

variable [CommRing S]

theorem blk_mul : AH.blk a b c d * AH.blk a' b' c' d' =
    AH.blk (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  simp [AH.blk, fromBlocks_multiply]

theorem blk_one : AH.blk 1 0 0 1 = (1 : Mx g S) := by simp [AH.blk]

end Blocks

variable {A : Mat ℚ g}

theorem sieg_curvePeriod (hA : A.det ≠ 0) (τ : ℍ) : Sieg (curvePeriod A τ) := by
  refine ⟨((isSymm_transpose_mul_self A).map _).smul _, ?_⟩
  have unit : IsUnit (qr A) := ((isUnit_iff_isUnit_det A).2 hA.isUnit).map (Rat.castHom ℝ).mapMatrix
  convert (PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit unit)).smul τ.im_pos using 1
  ext i j
  simp [curvePeriod, qr, mul_apply]

theorem curveAction_eq (hA : A.det ≠ 0) (m : SL(2, ℚ)) : curveAction A m =
    AH.blk (m 1 1 • 1) (-m 1 0 • (Aᵀ * A)⁻¹) (-m 0 1 • (Aᵀ * A)) (m 0 0 • 1) := by
  have inverse : (curveBasis A)⁻¹ = AH.blk A⁻¹ 0 0 Aᵀ :=
    inv_eq_left_inv (by simp [curveBasis, blk_mul, transpose_nonsing_inv, hA, blk_one])
  rw [curveAction, inverse]
  simp [curveBasis, kr, blk_mul, adjugate_fin_two, ← smul_one_eq_diagonal, transpose_nonsing_inv, hA,
    Matrix.mul_inv_rev]

theorem isSymplectic_curveAction (hA : A.det ≠ 0) (m : SL(2, ℚ)) : IsSymplecticMatrix (curveAction A m) := by
  have det : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := (det_fin_two _).symm.trans m.2
  have unit : IsUnit (Aᵀ * A).det := by simpa using hA
  have symm := (isSymm_transpose_mul_self A).eq
  rw [curveAction_eq hA, IsSymplecticMatrix, show StandardAlternatingMatrix₂ ℚ g = AH.blk 0 1 (-1) 0 from rfl, blk_transpose, blk_mul, blk_mul]
  generalize Aᵀ * A = S at unit symm
  simp only [transpose_smul, transpose_one, transpose_nonsing_inv, symm, mul_zero, zero_add, add_zero,
    mul_neg, neg_mul, mul_one, one_mul, smul_mul_smul, mul_nonsing_inv _ unit, nonsing_inv_mul _ unit]
  congr 1 <;> match_scalars <;> linarith

theorem actQ_curveAction (hA : A.det ≠ 0) (γ : SL(2, ℤ)) (τ : ℍ) :
    ActQ (curveAction A (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) γ))
      (curvePeriod A ↑(γ • τ)) (curvePeriod A τ) := by
  have point : ((γ • τ : ℍ) : ℂ) * (γ 1 0 * τ + γ 1 1) = γ 0 0 * τ + γ 0 1 := by
    rw [← eq_div_iff (ModularGroup.denom_apply γ τ ▸ UpperHalfPlane.denom_ne_zero _ τ),
      UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  refine ⟨sieg_curvePeriod hA _, sieg_curvePeriod hA _, (γ 0 0 - γ 1 0 * ↑(γ • τ) : ℂ) • 1, ?_⟩
  have unit : IsUnit (Aᵀ * A).det := by simpa using hA
  rw [curveAction_eq hA, blk_map, curvePeriod, curvePeriod]
  generalize Aᵀ * A = S at unit
  generalize ((γ • τ : ℍ) : ℂ) = z at point
  have one : (1 : Mat ℚ g).map ((↑) : ℚ → ℂ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have inverse : S.map ((↑) : ℚ → ℂ) * S⁻¹.map ((↑) : ℚ → ℂ) = 1 := by
    rw [← one, ← mul_nonsing_inv _ unit]
    exact (Matrix.map_mul (f := Rat.castHom ℂ)).symm
  have cast (i j) : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) γ i j : ℚ) : ℂ) = γ i j := by simp
  refine ext_iff_mulVec.2 fun x => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, AH.Je.periodMatrix_mulVec, AH.Je.periodMatrix_mulVec, (AH.Je.blk_vec ..).1,
    (AH.Je.blk_vec ..).2]
  simp only [Matrix.map_smul' _ _ _ (Rat.cast_mul (α := ℂ)), one, Rat.cast_neg, cast, smul_mulVec,
    one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, Matrix.smul_mul, inverse, one_mul]
  match_scalars
  · linear_combination point
  · ring

theorem exists_curveAction_congruent (hA : A.det ≠ 0) : ∃ N : ℕ, N ≠ 0 ∧
    ∀ γ ∈ CongruenceSubgroup.Gamma N, ∃ W : Mx g ℤ,
      zq (1 + 32 • W) = curveAction A (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) γ) := by
  obtain ⟨D, B, hD, hB⟩ := exists_denominator (Aᵀ * A)⁻¹
  obtain ⟨E, C, hE, hC⟩ := exists_denominator (Aᵀ * A)
  refine ⟨32 * D * E, by positivity, fun γ hγ => ?_⟩
  have one (x : ℤ) (N : ℕ) : (x : ZMod N) = 1 ↔ (N : ℤ) ∣ x - 1 := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_one, eq_comm]
  simp only [CongruenceSubgroup.Gamma_mem, one, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, d, hd⟩ := hγ
  rw [sub_eq_iff_eq_add] at ha hd
  refine ⟨AH.blk ((D * E * d) • 1) (-(E * c) • B) (-(D * b) • C) ((D * E * a) • 1), ?_⟩
  rw [curveAction_eq hA, ← blk_one]
  ext i j
  simp only [zq, map_apply, Matrix.add_apply, Matrix.smul_apply, AH.blk, reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.smul_apply, hB, hC, one_apply]
  · split_ifs <;> simp [hd]; ring
  · simp [hc]; field_simp
  · simp [hb]; field_simp
  · split_ifs <;> simp [ha]; ring

theorem igusa (hS : ShB) (W : Mx g ℤ) (hW : IsSymplecticMatrix (zq (1 + 32 • W))) {Ω Ω' : Mat ℂ g}
    (h : ActQ (zq (1 + 32 • W)) Ω Ω') :
    ∃ κ ≠ (0 : ℂ), ∀ β x, X0 Ω β (qr (zq (1 + 32 • W)) *ᵥ x) = κ * X0 Ω' β x := by
  have level : Lv 1 (zq (1 + 32 • W)) (AH.blk 1 0 0 1) := ⟨hW, 0, W, by
    rw [blk_one]
    generalize 32 • W = V
    ext i j
    simp [zq, one_apply]⟩
  generalize 1 + 32 • W = U at level h
  obtain ⟨κ, hκ⟩ := hS g 1 0 1 _ Ω Ω' odd_one (by simp) level ⟨by simp, U, by simp⟩ h
  have zero (s : Fin (g + g) → Fin (1 ^ 0)) : rr (1 ^ 0) (8 • iz s) = 0 := by
    funext i
    simp [rr, iz]
  have one : qr (zq (AH.blk 1 0 0 1 : Mx g ℤ)) = 1 := by simp [blk_one, qr, zq]
  have law (β x) : X0 Ω β (qr (zq U) *ᵥ x) = (∑ s, κ s) * X0 Ω' β x := by
    have := (hκ β x).2
    simp only [zero, one, translate_zero₂, one_mulVec, ← Finset.sum_mul] at this
    rw [← this]
    simp [X0]
  obtain ⟨β, hβ⟩ := B.exists_thetaChar_ne_zero (stk.facts g).toFacts h.1 (qr (zq U) *ᵥ 0)
  exact ⟨_, left_ne_zero_of_mul (law β 0 ▸ hβ), law⟩

theorem exists_isLevel (hF : FormsStep) (hS : ShB) (hA : A.det ≠ 0) : ∃ N, IsLevel A N := by
  obtain ⟨N, hN, form⟩ := exists_isFormOver hF hA
  obtain ⟨L, hL, congruent⟩ := exists_curveAction_congruent hA
  refine ⟨L * N, mul_ne_zero hL hN, fun R M hR hM hNR => form R M hR hM ?_, fun γ hγ => ?_⟩
  · simpa [hL] using mul_mem hNR (natCast_mem R L)
  have reduce {x : ℤ} {y : ZMod (L * N)} (h : x = y) : x = ZMod.castHom (dvd_mul_right L N) (ZMod L) y := by
    rw [← h, map_intCast]
  obtain ⟨a, b, c, d⟩ := CongruenceSubgroup.Gamma_mem.1 hγ
  obtain ⟨W, hW⟩ := congruent γ (CongruenceSubgroup.Gamma_mem.2 ⟨(reduce a).trans (map_one _),
    (reduce b).trans (map_zero _), (reduce c).trans (map_zero _), (reduce d).trans (map_one _)⟩)
  exact ⟨_, hW, fun τ => igusa hS W (hW ▸ isSymplectic_curveAction hA _) (hW ▸ actQ_curveAction hA γ τ)⟩

end MainClauses.AnabelianReciprocity.ProP.Seeds.Theta
