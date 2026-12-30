import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.WeightPart
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisNebentypusLocal
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}

theorem rn_ex {n : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n) := by
  obtain ⟨v, hv, hov⟩ := hw
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  split_ifs at hv with hn
  · exact absurd hv (Set.notMem_empty _)
  · obtain ⟨i, rfl⟩ := hv
    exact ⟨i, hov⟩

theorem residueClass_one_one (w : RamanujanSelberg.Pl D.K) (v : RamanujanSelberg.Pl D.F) : ArtinGaloisProofs.NebentypusDeterminant.IsResidueClassOf w v 1 1 := by
  refine ⟨1, by simp, ?_⟩
  rw [ArtinGaloisProofs.NebentypusDeterminant.toCompletion_integer_eq]
  simp

set_option maxHeartbeats 800000 in
theorem loc_L {γ : AbsGaloisRat} (hγ : GalK D γ)
    (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (ha : ∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x))
    {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) (hφ : ∀ g, a g w' = φ (g w))
    {n : ℕ} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) (u : FiniteAdelicGL₁₁ D)
    (hu : atW D w u ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (hui : (atW D w u)⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) :
    ArtinGaloisProofs.NebentypusDeterminant.fac n w' (gA D a γ u) = ArtinGaloisProofs.NebentypusDeterminant.fac n w u := by
  have hK := completion_equiv_algebraMap_eq_galois a ha φ hφ
  have hr := ArtinGaloisProofs.LevelGaloisStability.rel_of φ hK
  have hs := ArtinGaloisProofs.LevelGaloisStability.str_cases hr (n := n) (Or.inr hw)
  have h := rn_ex hw
  have h' : ∃ i : Fin D.r, PlaceLiesAbove w' (D.q i n) := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, (liesOver_iff_of_galois_conjugate hr _).2 hi⟩
  have e : h'.choose = h.choose := choose_congr h' h (funext fun i => propext (liesOver_iff_of_galois_conjugate hr _))
  have hq := h.choose_spec
  rw [ArtinGaloisProofs.NebentypusDeterminant.fac_eq n w' _ h', ArtinGaloisProofs.NebentypusDeterminant.fac_eq n w _ h]
  rw [e]
  have ent := ArtinGaloisProofs.LevelGaloisStability.atW_gA_val_apply (γ := γ) a φ hφ u
  by_cases ht : FixesBaseFieldPointwise (B := B) γ
  · have hd : lowerBlockDet D (B.b + 1) (atW D w' (gA D a γ u)) = φ (lowerBlockDet D (B.b + 1) (atW D w u)) :=
      lowerBlockDet_map φ _ _ _ fun i j => by rw [(ent i j).1, if_pos ht]
    rw [hd, residueClass_predicate_transport hγ φ hK]
    rw [if_pos ht] at hs
    have hz : (if Str D w' then (1 : ℤ) else -1) = (if Str D w then 1 else -1) := by
      by_cases hS : Str D w <;> simp [hS, hs]
    rw [hz]
  · have hd : lowerBlockDet D (B.b + 1) (atW D w' (gA D a γ u)) = φ (lowerBlockDet D (B.b + 1) (atW D w u)⁻¹) :=
      lowerBlockDet_map_transpose φ _ _ _ fun i j => by rw [(ent i j).1, if_neg ht]
    rw [hd, residueClass_predicate_transport hγ φ hK]
    rw [if_neg ht] at hs
    have hui' : (atW D w u)⁻¹⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 := by rw [inv_inv]; exact hu
    have hv1 := ArtinGaloisProofs.NebentypusDeterminant.valuation_lowerBlockDet_eq_one hu hui
    have hv2 := ArtinGaloisProofs.NebentypusDeterminant.valuation_lowerBlockDet_eq_one hui hui'
    have hm := ArtinGaloisProofs.NebentypusDeterminant.lowerBlockDet_mul_congr hui hu
    rw [inv_mul_cancel, ArtinGaloisProofs.NebentypusDeterminant.lowerBlockDet_one] at hm
    have heps := ArtinGaloisProofs.NebentypusDeterminant.eps_mul hq hv2 hv1 hm
    have hone : Classical.epsilon (ArtinGaloisProofs.NebentypusDeterminant.IsResidueClassOf w (D.q h.choose n) 1) = 1 :=
      ArtinGaloisProofs.NebentypusDeterminant.isResidueClassOf_unique hq (Classical.epsilon_spec ⟨1, residueClass_one_one w _⟩) (residueClass_one_one w _)
    rw [hone] at heps
    have hinv := eq_inv_of_mul_eq_one_left heps.symm
    rw [hinv, map_inv, toAdd_inv, Pi.single_neg, ofAdd_neg]
    by_cases hS : Str D w
    · rw [if_pos hS, if_neg (fun h0 => (hs.1 h0) hS), zpow_neg_one, inv_inv, zpow_one]
    · rw [if_neg hS, if_pos (hs.2 hS), zpow_one, zpow_neg_one]

end ArtinGaloisProofs.GaloisNebentypusLocal
