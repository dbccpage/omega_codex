import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.StableFiniteExtension
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.FieldConstruction
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusFiniteness

noncomputable section

namespace PadicSections
namespace G

open B GeometricTowerFields

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem stableFieldGaloisConstruction_holds : StableFieldGaloisConstruction := by
  classical
  intro p hp ka K _ _ _ _ _ hK H hN hO
  obtain ⟨X, hX, hXH⟩ := exists_stable_finset_fixing_le_open H hO
  let M := IntermediateField.adjoin (LL p K) (X : Set (HE.Cl K))
  have : Algebra.IsAlgebraic (LL p K) (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) (LL p K)
  have : FiniteDimensional (LL p K) M := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  let r := GeometricRestrictAdjoin (p := p) X hX
  let N0 : Subgroup (GeometricSubgroup₂ p K) := H.subgroupOf (GeometricSubgroup₂ p K)
  let Nb := N0.map r
  let L2 := IntermediateField.fixedField Nb
  have hFr : Module.Free (LL p K) L2 := Module.Free.of_divisionRing _ _
  have hFi : Module.Finite (LL p K) L2 := IntermediateField.finiteDimensional_left L2
  let b := Module.finBasis (LL p K) L2
  let s : Finset (HE.Cl K) := Finset.univ.image (fun i => (((b i : L2) : M) : HE.Cl K))
  let A := IntermediateField.adjoin K (((LL p K : IntermediateField K (HE.Cl K)) : Set (HE.Cl K)) ∪
    (s : Set (HE.Cl K)))
  have hsA : ∀ i, (((b i : L2) : M) : HE.Cl K) ∈ A := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _
      (Finset.mem_univ i))))
  have hLA : ∀ c : LL p K, (c : HE.Cl K) ∈ A := fun c =>
    IntermediateField.subset_adjoin _ _ (Or.inl c.2)
  have hspan : ∀ w : L2, ((w : M) : HE.Cl K) ∈ A := by
    intro w
    rw [← b.sum_repr w]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul]
    refine IntermediateField.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    exact IntermediateField.mul_mem _ (hLA _) (hsA i)
  have hγ : ∀ i, ∀ τ ∈ H, τ ∈ HE.barPart p ⊤ → τ (((b i : L2) : M) : HE.Cl K) = ((b i : L2) : M) := by
    intro i τ hτ hτb
    have hmem : r ⟨τ, (geometricSubgroup₂_mem τ).2 hτb⟩ ∈ Nb :=
      Subgroup.mem_map_of_mem r (Subgroup.mem_subgroupOf.2 hτ)
    have := (IntermediateField.mem_fixedField_iff Nb ((b i : L2) : M)).1 (b i).2 _ hmem
    exact congrArg Subtype.val this
  have hMst : ∀ (σ : HE.GK K) (y : HE.Cl K), y ∈ M → σ y ∈ M := by
    intro σ y hy
    have e : M.restrictScalars K = IntermediateField.adjoin K
        (((LL p K : IntermediateField K (HE.Cl K)) : Set (HE.Cl K)) ∪ (X : Set (HE.Cl K))) :=
      IntermediateField.restrictScalars_adjoin K (LL p K) _
    have h : (M.restrictScalars K).map (σ : HE.Cl K →ₐ[K] HE.Cl K) ≤ M.restrictScalars K := by
      conv_lhs => rw [e]
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz | hz, rfl⟩
      · exact (IntermediateField.mem_restrictScalars _).2
          (M.algebraMap_mem ⟨σ z, FrobeniusTowerRestriction.constantExtensionGaloisStable_holds p K σ z hz⟩)
      · exact (IntermediateField.mem_restrictScalars _).2
          (IntermediateField.subset_adjoin _ _ (hX σ z hz))
    exact (IntermediateField.mem_restrictScalars _).1
      (h ⟨y, (IntermediateField.mem_restrictScalars _).2 hy, rfl⟩)
  have hα : ∀ y : HE.Cl K, y ∈ M → (∀ τ ∈ H, τ ∈ HE.barPart p ⊤ → τ y = y) → y ∈ A := by
    intro y hyM hfix
    have hz : (⟨y, hyM⟩ : M) ∈ L2 := (IntermediateField.mem_fixedField_iff Nb _).2 (fun ρ hρ => by
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hρ
      apply Subtype.ext
      rw [geometricRestrictAdjoin_apply]
      exact hfix τ (Subgroup.mem_subgroupOf.1 hτ) ((geometricSubgroup₂_mem _).1 τ.2))
    exact hspan ⟨⟨y, hyM⟩, hz⟩
  refine ⟨A, s, rfl, ?_, ?_, ?_⟩
  · intro σ x
    have h : A.map (σ : HE.Cl K →ₐ[K] HE.Cl K) ≤ A := by
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨y, hy | hy, rfl⟩
      · exact hLA ⟨σ y, FrobeniusTowerRestriction.constantExtensionGaloisStable_holds p K σ y hy⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        refine hα _ (hMst σ _ ((b i : L2) : M).2) (fun τ hτ hτb => ?_)
        have hc1 : σ⁻¹ * τ * σ ∈ H := by simpa using hN.conj_mem τ hτ σ⁻¹
        have hc2 : σ⁻¹ * τ * σ ∈ GeometricSubgroup₂ p K := by
          simpa using (geometricSubgroup₂_normal p K).conj_mem τ ((geometricSubgroup₂_mem τ).2 hτb) σ⁻¹
        have h3 := hγ i _ hc1 ((geometricSubgroup₂_mem _).1 hc2)
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv] at h3
        calc τ (σ (((b i : L2) : M) : HE.Cl K))
            = σ (σ.symm (τ (σ (((b i : L2) : M) : HE.Cl K)))) := (σ.apply_symm_apply _).symm
          _ = σ (((b i : L2) : M) : HE.Cl K) := by rw [h3]
    exact h ⟨x, x.2, rfl⟩
  · intro σ hσ hσb x
    have h : A ≤ AutFixedField σ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y (hy | hy)
      · exact geometricSubgroup_apply_eq_self ((geometricSubgroup₂_mem σ).2 hσb) y hy
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact hγ i σ hσ hσb
    exact h x.2
  · intro σ hσb hfixA
    let σ' : GeometricSubgroup₂ p K := ⟨σ, (geometricSubgroup₂_mem σ).2 hσb⟩
    have h1 : r σ' ∈ L2.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      have hw : z = ∑ i, (b.repr ⟨z, hz⟩ i) • ((b i : L2) : M) := by
        calc z = ((⟨z, hz⟩ : L2) : M) := rfl
          _ = ((∑ i, (b.repr ⟨z, hz⟩ i) • b i : L2) : M) := by rw [b.sum_repr]
          _ = _ := by simp only [IntermediateField.coe_sum, IntermediateField.coe_smul]
      rw [hw, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul]
      congr 1
      apply Subtype.ext
      rw [geometricRestrictAdjoin_apply]
      exact hfixA ⟨_, hsA i⟩
    rw [IntermediateField.fixingSubgroup_fixedField] at h1
    obtain ⟨τ, hτ, hτe⟩ := Subgroup.mem_map.1 h1
    have hτH : (τ : HE.GK K) ∈ H := Subgroup.mem_subgroupOf.1 hτ
    have hX' : ∀ x ∈ X, ((τ : HE.GK K)⁻¹ * σ) x = x := by
      intro x hx
      have := congrArg (fun e => ((e ⟨x, IntermediateField.subset_adjoin _ _ hx⟩ : M) : HE.Cl K)) hτe
      change (τ : HE.GK K) x = σ x at this
      rw [AlgEquiv.mul_apply, ← this, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have h2 := H.mul_mem hτH (hXH _ hX')
    simpa using h2

end G
end PadicSections
