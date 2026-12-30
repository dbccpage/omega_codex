import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerCount.GreenbergWilesInequality
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃ ArtinSoluble.PoitouTate₃.GreenbergWiles₃ ArtinGaloisProofs.TamePoitouTateOrthogonality
namespace ArtinGaloisProofs.SelmerCountProof

theorem mem_smul_p (p : ℕ) (g : GQ) (P : Ideal CharactersWithLocalConditions.Zb) : (p : CharactersWithLocalConditions.Zb) ∈ g • P ↔ (p : CharactersWithLocalConditions.Zb) ∈ P := by
  have hp : ∀ (g : GQ) (P : Ideal CharactersWithLocalConditions.Zb), (p : CharactersWithLocalConditions.Zb) ∈ P → (p : CharactersWithLocalConditions.Zb) ∈ g • P := fun g P h => by
    show (p : CharactersWithLocalConditions.Zb) ∈ Ideal.map (MulSemiringAction.toRingHom GQ CharactersWithLocalConditions.Zb g) P
    simpa using Ideal.mem_map_of_mem (MulSemiringAction.toRingHom GQ CharactersWithLocalConditions.Zb g) h
  refine ⟨fun h => ?_, hp g P⟩
  have := hp g⁻¹ _ h
  rwa [inv_smul_smul] at this

theorem continuousUnramifiedOutside_congr {Y : Type} {F : Fld} {S : Ideal CharactersWithLocalConditions.Zb → Prop} {z z' : GQ → Y} (h : ∀ g ∈ Gal F, z g = z' g)
    (hz : ArtinGalois.Newton.C1S F S z) : ArtinGalois.Newton.C1S F S z' := by
  obtain ⟨N, hN, hf⟩ := hz
  exact ⟨N, hN, fun g hg u hu => by rw [← h _ (mul_mem hg hu.1), ← h g hg]; exact hf g hg u hu⟩

theorem cut_cut {Y : Type} [Zero Y] (H : Subgroup GQ) (z : GQ → Y) : ArtinGalois.Sel.cut H (ArtinGalois.Sel.cut H z) = ArtinGalois.Sel.cut H z := by
  funext g; by_cases hg : g ∈ H <;> simp [ArtinGalois.Sel.cut, hg]

theorem cut_of_mem {Y : Type} [Zero Y] {H : Subgroup GQ} {z : GQ → Y} {g : GQ} (hg : g ∈ H) : ArtinGalois.Sel.cut H z g = z g := by
  simp [ArtinGalois.Sel.cut, hg]

theorem cut_ext {Y : Type} [Zero Y] {H : Subgroup GQ} {z z' : GQ → Y} (hz : ArtinGalois.Sel.cut H z = z) (hz' : ArtinGalois.Sel.cut H z' = z')
    (h : ∀ g ∈ H, z g = z' g) : z = z' := by
  funext g
  rw [← hz, ← hz']
  by_cases hg : g ∈ H
  · simp [ArtinGalois.Sel.cut, hg, h g hg]
  · simp [ArtinGalois.Sel.cut, hg]

theorem isComplexConjugation_conj₅ (g : GQ) : RegularReciprocity.St.IsComplexConjugationElement (g * ArtinSoluble.Qb.conj * g⁻¹) := by
  refine ⟨ArtinSoluble.Qb.toC.comp (MulSemiringAction.toRingHom GQ ArtinSoluble.Qb g⁻¹), fun z => ?_⟩
  simp only [RingHom.comp_apply]
  rw [show (MulSemiringAction.toRingHom GQ ArtinSoluble.Qb g⁻¹) ((g * ArtinSoluble.Qb.conj * g⁻¹) z) = ArtinSoluble.Qb.conj ((MulSemiringAction.toRingHom GQ ArtinSoluble.Qb g⁻¹) z) by
    change g⁻¹ ((g * ArtinSoluble.Qb.conj * g⁻¹) z) = ArtinSoluble.Qb.conj (g⁻¹ z)
    simp [AlgEquiv.mul_apply]]
  rw [ArtinSoluble.Qb.toComplex_conj]
  rfl

theorem index_gal (F : Fld) [FiniteDimensional ℚ F] : (Gal F).index = Module.finrank ℚ F :=
  (IntermediateField.finrank_eq_fixingSubgroup_index _ F).symm

theorem mem_out {p : ℕ} [Fact p.Prime] {F : Fld} {ι : Type} {v : ι → QPlace} (hv : ∀ i, (p : CharactersWithLocalConditions.Zb) ∈ (v i).ideal)
    (P : Ideal CharactersWithLocalConditions.Zb) (hP : P.IsMaximal) (hp : (p : CharactersWithLocalConditions.Zb) ∉ P) {x : GQ} (hx : x ∈ Ine P ⊓ Gal F) :
    x ∈ InertiaOutsidePlaces (Gal F) v := by
  refine ⟨hx.2, ⟨P, hP⟩, fun i g _ e => hp ?_, hx.1⟩
  have := congrArg QPlace.ideal e
  simp only [QPlace.smul_ideal] at this
  rw [← this, mem_smul_p]
  exact hv i

end ArtinGaloisProofs.SelmerCountProof
