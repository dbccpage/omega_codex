import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.Composite
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.DisjointSupport.Expansion
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorCochainOperators
open ArtinGalois.Fam ArtinGaloisProofs.OperatorSupportExpansion
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

lemma isRp_image_of_inv_mul_mem {G : Type} [Group G] [DecidableEq G] {K H : Subgroup G} {R : Finset G} (hR : IsLeftCosetRepresentatives K H R) (φ : G → G)
    (h1 : ∀ x ∈ R, φ x ∈ K) (h2 : ∀ x ∈ R, x⁻¹ * φ x ∈ H) : IsLeftCosetRepresentatives K H (R.image φ) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx; exact h1 z hz
  · obtain ⟨x, ⟨hx, hxy⟩, hu⟩ := hR.2 y hy
    refine ⟨φ x, ⟨Finset.mem_image_of_mem _ hx, ?_⟩, fun z ⟨hz, hzy⟩ => ?_⟩
    · have : (φ x)⁻¹ * y = (x⁻¹ * φ x)⁻¹ * (x⁻¹ * y) := by group
      rw [this]; exact H.mul_mem (H.inv_mem (h2 x hx)) hxy
    · obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
      have : z'⁻¹ * y = (z'⁻¹ * φ z') * ((φ z')⁻¹ * y) := by group
      rw [hu z' ⟨hz', by rw [this]; exact H.mul_mem (h2 z' hz') hzy⟩]

variable (D n) in
def IsAuxiliaryLevelPlace : RamanujanSelberg.Pl D.K → Prop := fun w => D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w

lemma p_not_rn {w : RamanujanSelberg.Pl D.K} (hP : D.LiesAbovePlaceSet₂ D.P w) (hR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : False := by
  obtain ⟨v, hv, hov⟩ := hP
  obtain ⟨v', hv', hov'⟩ := hR
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hov'] at hv
  unfold Datum.AuxiliaryPlaceSet₂ at hv'
  split_ifs at hv' with hn
  · exact hv'
  · obtain ⟨i, rfl⟩ := hv'
    exact D.qS i n (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub (D := D) hv)

lemma mask_out (hcc : 1 ≤ cc) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D 0 cc) :
    ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (fun w => ¬ IsAuxiliaryLevelPlace D n w) u ∈ LevelSubgroup D n cc := by
  have hs0 : ((LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) = LevelSubgroupConditions D 0 cc := (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D 0 cc hcc).1
  have hsn : ((LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))) = LevelSubgroupConditions D n cc := (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc).1
  have hu' : u ∈ LevelSubgroupConditions D 0 cc := by rw [← hs0]; exact hu
  show _ ∈ (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))
  rw [hsn]
  intro w
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces]
  by_cases h : IsAuxiliaryLevelPlace D n w
  · rw [if_neg (not_not.2 h)]
    exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup (D := D), fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _,
      fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _, fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints (D := D)⟩
  · rw [if_pos h]
    obtain ⟨a, b, -, d⟩ := hu' w
    refine ⟨a, b, fun hr => absurd hr h, fun hn => d fun ⟨v, hv, hov⟩ => hn ⟨v, ?_, hov⟩⟩
    rcases hv with (hv | hv) | hv
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr hv)
    · rw [rn0] at hv; exact absurd hv (Set.notMem_empty _)

lemma exists_Y (hcc : 1 ≤ cc) :
    ∃ Y : Finset (FiniteAdelicGL₁₁ D), IsLeftCosetRepresentatives (LevelSubgroup D 0 cc) (LevelSubgroup D n cc) Y ∧ ∀ y ∈ Y, IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) y := by
  have h0 := ArtinGalois.Fam.levelSubgroupOpenCompact_holds D 0 cc hcc
  have hn := ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc
  obtain ⟨Y0, hY0⟩ := exists_finset_isLeftCosetRepresentatives (G := FiniteAdelicGL₁₁ D) (K := LevelSubgroup D 0 cc) (H := LevelSubgroup D n cc) levelSubgroup_le₂ h0.2.2 hn.2.1
  have h1 : ∀ y ∈ Y0, ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (IsAuxiliaryLevelPlace D n) y ∈ LevelSubgroup D 0 cc := fun y hy => levelSubgroup_mask hcc (IsAuxiliaryLevelPlace D n) y (hY0.1 y hy)
  have h2 : ∀ y ∈ Y0, y⁻¹ * ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (IsAuxiliaryLevelPlace D n) y ∈ LevelSubgroup D n cc := by
    intro y hy
    have hy0 := hY0.1 y hy
    have hm0 : (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (IsAuxiliaryLevelPlace D n) y)⁻¹ * y ∈ LevelSubgroup D 0 cc :=
      (LevelSubgroup D 0 cc).mul_mem ((LevelSubgroup D 0 cc).inv_mem (levelSubgroup_mask hcc _ y hy0)) hy0
    have e : (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (IsAuxiliaryLevelPlace D n) y)⁻¹ * y =
        ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (fun w => ¬ IsAuxiliaryLevelPlace D n w) ((ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (IsAuxiliaryLevelPlace D n) y)⁻¹ * y) :=
      (adelicRestrictToPlaces_eq_self (isSupportedOnPlaces_compl_restrict_inv_mul (IsAuxiliaryLevelPlace D n) y)).symm
    have hm : (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (IsAuxiliaryLevelPlace D n) y)⁻¹ * y ∈ LevelSubgroup D n cc := by
      rw [e]; exact mask_out hcc hm0
    have e2 : y⁻¹ * ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (IsAuxiliaryLevelPlace D n) y = ((ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (IsAuxiliaryLevelPlace D n) y)⁻¹ * y)⁻¹ := by group
    rw [e2]; exact (LevelSubgroup D n cc).inv_mem hm
  refine ⟨Y0.image (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (IsAuxiliaryLevelPlace D n)), isRp_image_of_inv_mul_mem hY0 (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (IsAuxiliaryLevelPlace D n)) h1 h2, fun y hy => ?_⟩
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
  exact isSupportedOnPlaces_adelicRestrictToPlaces _ z

lemma r0_Y (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
    {y : FiniteAdelicGL₁₁ D} (hy : y ∈ LevelSubgroup D 0 cc) (hs : IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) y) (m : LatticeCoefficientModule D c W0 0 𝔞) : r0 W0 𝔞 cc y m = m := by
  have hp1 : pPart D y = 1 := funext fun w => hs w.1 (ArtinGaloisProofs.LevelGaloisStability.p_not_mem (D := D) (n := n) · w.2)
  have hid : ((WeylModulePadicRepresentation (WFb W0) (pPart D y)).restrictScalars c.O).restrict (H0.1 ⟨y, hy⟩) = LinearMap.id := by
    ext x; simp [hp1]
  have hne : inverseNebentypus D c 0 𝔞 y = inverseNebentypus D c 0 𝔞 1 := ArtinGaloisProofs.LocalLevelHeckeOperator.inverseNebentypus_congr D c 0 𝔞 fun w hw => by
    rcases hw with hw | hw
    · rw [hs w (fun h => p_not_rn hw h), map_one]
    · rw [rn0] at hw; exact absurd hw (fun ⟨_, h, _⟩ => h)
  rw [r0_of ⟨y, hy⟩, ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 0 𝔞 cc H0, LinearMap.smul_apply, hid, LinearMap.baseChange_id,
    LinearMap.id_apply]
  show ((inverseNebentypus D c 0 𝔞 y : (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞)ˣ) : LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) • m = m
  rw [hne]
  exact ArtinGaloisProofs.LocalLevelHeckeOperator.eps_one D c W0 0 𝔞 cc H0 m

end ArtinGaloisProofs.ResCorCochainOperators
