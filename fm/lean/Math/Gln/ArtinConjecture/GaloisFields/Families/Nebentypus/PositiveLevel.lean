import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.PositiveLevel
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModules.ExtendedWeightDatum
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightAndLevel
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightPositiveLevel
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.NebentypusWeightPart ArtinGaloisProofs.LowestWeightNebentypus

variable {B : Base} {D : Datum B}

set_option maxHeartbeats 800000 in
theorem data {c : Coef B} (hEp : ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p}
    (hE : EvS χ 0 f0) (hδ : χ.δ = 1) (hyp226 : D.Neat) (W : LowestWeightDataChoice D (lamOf χ)) :
    ∃ (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      IsNebentypusData f0 χ W ε εA cc U Uw ∧ 1 ≤ cc := by
  obtain ⟨M, hM⟩ := exists_isUniformConductorBound χ
  have hcc : 1 ≤ max M 1 := le_max_right _ _
  have hMc : M ≤ max M 1 := le_max_left _ _
  set cc := max M 1 with hccd
  let o := oU hEp χ hcc
  have ho : ∀ u ∈ LevelSubgroup D 0 cc, ((o u : CoeffIntegerSubring c) : Ql B.p) = algebraicNebentypusPart χ u := fun u hu => by
    show ((oU hEp χ hcc u : CoeffIntegerSubring c) : Ql B.p) = _
    unfold oU
    rw [dif_pos hu]
    exact Classical.choose_spec (exists_integerUnit_coe_eq_algebraicPart hEp χ hcc hu)
  have hval : ∀ u ∈ LevelSubgroup D 0 cc, (eps f0 o u : Ql B.p) = (PiF χ u)⁻¹ := fun u hu => by
    rw [eps_val hE, ho u hu, nebentypusInvUnit_eq hE hδ hcc hu]
    have hne : algebraicNebentypusPart χ u ≠ 0 := by rw [← ho u hu]; exact integerUnit_coe_ne_zero _
    show (PiF χ u)⁻¹ * algebraicNebentypusPart χ u * (algebraicNebentypusPart χ u)⁻¹ = _
    rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hmul : ∀ u ∈ LevelSubgroup D 0 cc, ∀ v ∈ LevelSubgroup D 0 cc, eps f0 o (u * v) = eps f0 o u * eps f0 o v := by
    intro u hu v hv
    apply Units.ext
    rw [Units.val_mul, hval _ (mul_mem hu hv), hval u hu, hval v hv, nebentypusFinitePart_mul χ hM hcc hMc hu hv, mul_inv]
  have hone : eps f0 o 1 = 1 := by
    apply Units.ext
    rw [hval 1 (one_mem _), nebentypusFinitePart_one, inv_one, Units.val_one]
  refine ⟨eps f0 o, epsA f0 o, cc, Upr χ hM hcc hMc, LocalKernelLevel χ hM hcc hMc, ⟨?_, lev χ hM hcc hMc hyp226,
    Upr_le χ hM hcc hMc, fun u hu => ?_, fun u => rfl, 1, Or.inl rfl, fun u hu => ?_⟩, hcc⟩
  · refine ArtinGaloisProofs.TwistedLevelAction.twIsAct_of (WeylModuleLattice (CoeffIntegerSubring c) W) (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1)
      (fun u => eps f0 o u.1) (fun u x hx => weightRep_mem_weightLattice hEp W (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds hcc u.2) hx)
      ?_ ?_ hone fun u v => hmul u.1 u.2 v.1 v.2
    · funext w; simp [pPart]
    · intro u v; funext w; simp [pPart]
  · apply Units.ext
    rw [hval u (Upr_le χ hM hcc hMc hu), nebentypusFinitePart_eq_one_of_mem_productLevel χ hM hcc hMc hu, inv_one, Units.val_one]
  · rw [zpow_one, eps_val hE, ho u hu]
    have hne : algebraicNebentypusPart χ u ≠ 0 := by rw [← ho u hu]; exact integerUnit_coe_ne_zero _
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

end ArtinGaloisProofs.LowestWeightPositiveLevel

theorem ArtinGalois.Fam.nebentypusDataPinnedPositiveLevel_holds : ArtinGalois.Fam.NebentypusDataPinnedPositiveLevel := by
  unfold ArtinGalois.Fam.NebentypusDataPinnedPositiveLevel
  intro _ _ _ _ B D c W0 C hOK _ χ f0 hδ hrE hE _ _ _ _ _ _
  obtain ⟨ε, εA, cc, U, Uw, hD, hc⟩ := ArtinGaloisProofs.LowestWeightPositiveLevel.data hrE.2 hE hδ hOK.2 (ArtinGaloisProofs.LowestWeightTensorModel.pinnedWeightFamily W0 χ)
  exact ⟨ArtinGaloisProofs.LowestWeightTensorModel.pinnedWeightFamily W0 χ, ε, εA, cc, U, Uw, hD, ArtinGaloisProofs.LowestWeightTensorModel.pinnedWeightFamily_spec W0 χ, hc⟩
