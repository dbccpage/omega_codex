import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.OperatorAtIdentity
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

def HermitianCoordJacobian : Prop := ∀ (N : ℕ) (F : Matrix (Fin N) (Fin N) ℂ → ℂ),
  ∫ y in PosDefHermitianCone N, F (hm y) = (2 ^ (N * (N - 1) / 2) : ℂ) *
    ∫ x in {x : (Fin N → ℝ) × ({q : Fin N × Fin N // q.1 < q.2} → ℂ) | (ArtinGalois.AutZ.herm x.1 x.2).PosDef},
      F (ArtinGalois.AutZ.herm x.1 x.2)

def HighestWeightCoefficient : Prop := ∀ (N : ℕ), 0 < N → ∀ (w : Fin N → ℤ) (d : ℕ) (ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ),
  IsHighestWeightRep₂ w ξ' → ∀ (R : Matrix (Fin N) (Fin N) ℂ → ℂ) (c : ℂ),
  (∀ a b : Fin d, IntegrableOn (fun y => R (hm y) * tE ξ' (hm y) a b) (PosDefHermitianCone N)) →
  (∀ a b : Fin d, ∫ y in PosDefHermitianCone N, R (hm y) * tE ξ' (hm y) a b = if a = b then c else 0) →
  c = ∫ y in PosDefHermitianCone N, R (hm y) * ∏ i : Fin N, (ArtinGalois.AutZ.minor (hm y) (i + 1) / ArtinGalois.AutZ.minor (hm y) i) ^ (w i)

theorem tE_inv_eq_contragredient {N d : ℕ} (hN : 0 < N) (ξ ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (hξ' : ∀ g, ξ' g = (ξ g⁻¹)ᵀ)
    (Y : Matrix (Fin N) (Fin N) ℂ) (a b : Fin d) : tE ξ Y⁻¹ a b = tE ξ' Y b a := by
  by_cases hY : Y.det ≠ 0
  · have hY' : (Y⁻¹).det ≠ 0 := by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hY
    have hmk : GeneralLinearGroup.mkOfDetNeZero Y⁻¹ hY' = (GeneralLinearGroup.mkOfDetNeZero Y hY)⁻¹ := by
      ext : 1; simp [coe_units_inv]
    simp only [tE, dif_pos hY, dif_pos hY', hmk, hξ', transpose_apply]
  · have hY0 : Y⁻¹ = 0 := nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero]; exact hY)
    have hd : ¬ ((0 : Matrix (Fin N) (Fin N) ℂ).det ≠ 0) := by
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      simp
    simp only [tE, hY0, dif_neg hd, dif_neg hY]

theorem coefOne_of (hK : HermitianCoordJacobian) (hW : HighestWeightCoefficient) : CoefOne := by
  intro N hN k hk d ξ hw hKZ
  obtain ⟨r, hr⟩ := hKZ N k hk
  obtain ⟨ξ', hξ', hHW⟩ := hw
  refine ⟨r, fun s hs hint c hc => ?_⟩
  set R : Matrix (Fin N) (Fin N) ℂ → ℂ := fun Y => I ^ (N * (N - 1) / 2) * (Y.det ^ (s - N) * cexp (-Y.trace))
  have hpt : ∀ y ∈ PosDefHermitianCone N, ∀ a b, GindikinIntegrandAtBase ξ (one N) s y a b = R (hm y) * tE ξ' (hm y) b a := by
    intro y hy a b
    rw [gindikinIntegrandAtBase_one, tE_inv_eq_contragredient hN ξ ξ' hξ']
    have hre : ((hm y).det.re : ℂ) = (hm y).det := by
      have h := Complex.pos_iff.1 (PosDef.det_pos hy)
      exact Complex.ext (by simp) (by simp [h.2])
    have hne : (hm y).det ≠ 0 := (PosDef.det_pos hy).ne'
    simp only [R]
    rw [hre, cpow_sub _ _ hne, cpow_natCast, div_eq_mul_inv, _root_.zpow_neg, zpow_natCast]
    ring
  have hint' : ∀ a b, IntegrableOn (fun y => R (hm y) * tE ξ' (hm y) a b) (PosDefHermitianCone N) := fun a b =>
    (hint b a).congr_fun (fun y hy => hpt y hy b a) (measurableSet_posDefHermitianCone N)
  have hval : ∀ a b, ∫ y in PosDefHermitianCone N, R (hm y) * tE ξ' (hm y) a b = if a = b then c else 0 := by
    intro a b
    rw [← setIntegral_congr_fun (measurableSet_posDefHermitianCone N) (fun y hy => hpt y hy b a)]
    have := congrFun (congrFun hc b) a
    simp only [GindikinOperatorAtOne, of_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, one_apply_ne (Ne.symm hab)]
  rw [hW N hN _ d ξ' hHW R c hint' hval, hK N (fun Y => R Y * ∏ i : Fin N,
    (ArtinGalois.AutZ.minor Y (i + 1) / ArtinGalois.AutZ.minor Y i) ^ (k i + i.val : ℤ))]
  simp only [R]
  have hKZs := hr s hs
  have h2 : ∀ x : (Fin N → ℝ) × ({q : Fin N × Fin N // q.1 < q.2} → ℂ),
      I ^ (N * (N - 1) / 2) * ((ArtinGalois.AutZ.herm x.1 x.2).det ^ (s - N) * cexp (-(ArtinGalois.AutZ.herm x.1 x.2).trace)) *
        ∏ i : Fin N, (ArtinGalois.AutZ.minor (ArtinGalois.AutZ.herm x.1 x.2) (i + 1) / ArtinGalois.AutZ.minor (ArtinGalois.AutZ.herm x.1 x.2) i) ^ (k i + i.val : ℤ) =
      I ^ (N * (N - 1) / 2) * ((∏ i : Fin N, (ArtinGalois.AutZ.minor (ArtinGalois.AutZ.herm x.1 x.2) (i + 1) /
        ArtinGalois.AutZ.minor (ArtinGalois.AutZ.herm x.1 x.2) i) ^ (k i + i.val : ℤ)) *
        (ArtinGalois.AutZ.herm x.1 x.2).det ^ (s - N) * cexp (-(ArtinGalois.AutZ.herm x.1 x.2).trace)) := fun x => by ring
  simp_rw [h2]
  rw [integral_const_mul, hKZs]
  ring

end ArtinGaloisProofs.GindikinIntegralSplit
