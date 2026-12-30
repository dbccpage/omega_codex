import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.GeometricAutomorphisms
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.Eigenvector

namespace PadicSections
namespace G

open HE

theorem geo_holds : GeneratedGroupIsGeomGroup := by
  intro p ka E _ _ _ hS x hx N hN
  classical
  obtain ⟨s, hs⟩ := hN.2
  let Ek := FullConstantFieldExtension p E (Cl E)
  have hAlgEk : Algebra.IsAlgebraic Ek (Cl E) := Algebra.IsAlgebraic.tower_top (K := E) Ek
  have : IsAlgClosure Ek (Cl E) := ⟨inferInstance, hAlgEk⟩
  have : Normal Ek (Cl E) := IsAlgClosure.normal Ek (Cl E)
  let K0 : IntermediateField Ek (Cl E) := IntermediateField.adjoin Ek (s : Set (Cl E))
  have : FiniteDimensional Ek K0 :=
    IntermediateField.finiteDimensional_adjoin (fun y _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := Ek) y).isIntegral)
  let M : IntermediateField Ek (Cl E) := IntermediateField.normalClosure Ek K0 (Cl E)
  have hMn : Normal Ek M := normalClosure.normal Ek K0 (Cl E)
  have hMf : FiniteDimensional Ek M := normalClosure.is_finiteDimensional Ek K0 (Cl E)
  have hsM : ∀ a ∈ s, (a : Cl E) ∈ M := fun a ha =>
    IntermediateField.le_normalClosure K0 (IntermediateField.subset_adjoin Ek _ ha)
  let ρ := AlgEquiv.restrictNormalHom (F := Ek) (K₁ := Cl E) M
  have hρa : ∀ (σ : Cl E ≃ₐ[Ek] Cl E) (y : M), ((ρ σ y : M) : Cl E) = σ (y : Cl E) :=
    fun σ y => AlgEquiv.restrictNormalHom_apply M σ y
  let φ := GeomAutOverConstantsHom (p := p) (E := E) (A := Cl E)
  let ψ := ρ.comp φ
  have hψa : ∀ (g : GeometricAutSubgroup p E (Cl E)) (y : M), ((ψ g y : M) : Cl E) = (g : GaloisClosureAutGroup E (Cl E)) y :=
    fun g y => hρa _ y
  have hHG := geometricSpanWith_le_geometricAutSubgroup N x hx
  let Hg : Subgroup (GeometricAutSubgroup p E (Cl E)) := (GeometricSpanWith p N x).subgroupOf (GeometricAutSubgroup p E (Cl E))
  let Hb : Subgroup (M ≃ₐ[Ek] M) := Hg.map ψ
  let F0 : IntermediateField Ek M := IntermediateField.fixedField Hb
  have : FiniteDimensional Ek F0 := inferInstance
  have : Module.Free Ek F0 := Module.Free.of_divisionRing Ek F0
  let β := Module.finBasis Ek F0
  let T : Set (Cl E) := Set.range (fun i => (((β i : F0) : M) : Cl E))
  refine ⟨Subfield.closure (Set.range (algebraMap E (Cl E)) ∪
    (ClosureConstantField (K := E) p : Set (Cl E)) ∪ T), ?_, ?_, ⟨T, Set.finite_range _, rfl⟩, ?_⟩
  · intro a ha; exact Subfield.subset_closure (Or.inl (Or.inr ha))
  · intro a; exact Subfield.subset_closure (Or.inl (Or.inl ⟨a, rfl⟩))
  intro g
  constructor
  · intro hg
    have hgG : g ∈ GeometricAutSubgroup p E (Cl E) := hHG hg
    show ∀ a ∈ _, g a = a
    have hle : Subfield.closure (Set.range (algebraMap E (Cl E)) ∪
        (ClosureConstantField (K := E) p : Set (Cl E)) ∪ T) ≤ (FixedFieldOfAut g).toSubfield := by
      rw [Subfield.closure_le]
      rintro a ((⟨c, rfl⟩ | ha) | ⟨i, rfl⟩)
      · exact g.commutes c
      · have hKb : ClosureConstantField (K := E) p ≤ (FixedFieldOfAut g).toSubfield := by
          unfold ClosureConstantField
          rw [Subfield.closure_le]
          intro b hb
          exact hgG b hb
        exact hKb ha
      · have hmem : ψ ⟨g, hgG⟩ ∈ Hb :=
          Subgroup.mem_map.2 ⟨⟨g, hgG⟩, Subgroup.mem_subgroupOf.2 hg, rfl⟩
        have e1 := (IntermediateField.mem_fixedField_iff Hb (β i : M)).1 (β i).2 _ hmem
        show g (((β i : F0) : M) : Cl E) = (((β i : F0) : M) : Cl E)
        rw [← hψa ⟨g, hgG⟩, e1]
    exact fun a ha => hle ha
  · intro hg
    have hg' : ∀ a ∈ Subfield.closure (Set.range (algebraMap E (Cl E)) ∪
        (ClosureConstantField (K := E) p : Set (Cl E)) ∪ T), g a = a := hg
    have hgG : g ∈ GeometricAutSubgroup p E (Cl E) := fun a ha =>
      hg' a (Subfield.subset_closure (Or.inl (Or.inr (Subfield.subset_closure ha))))
    set g' : GeometricAutSubgroup p E (Cl E) := ⟨g, hgG⟩ with hg'def
    have hfixF0 : ψ g' ∈ Hb := by
      rw [← IntermediateField.fixingSubgroup_fixedField Hb, IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      have hlin : ((ψ g').toLinearMap.comp (F0.val.toLinearMap) : F0 →ₗ[Ek] M) =
          F0.val.toLinearMap := by
        apply β.ext
        intro i
        apply Subtype.ext
        show ((ψ g' ((β i : F0) : M) : M) : Cl E) = (((β i : F0) : M) : Cl E)
        rw [hψa]
        exact hg' _ (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
      exact LinearMap.congr_fun hlin ⟨y, hy⟩
    obtain ⟨h, hh, hheq⟩ := Subgroup.mem_map.1 hfixF0
    have hu : ψ (h⁻¹ * g') = 1 := by rw [map_mul, map_inv, hheq, inv_mul_cancel]
    have huN : ((h⁻¹ * g' : GeometricAutSubgroup p E (Cl E)) : GaloisClosureAutGroup E (Cl E)) ∈ N := by
      apply hs
      intro a ha
      have e := hψa (h⁻¹ * g') ⟨a, hsM a ha⟩
      rw [hu, AlgEquiv.one_apply] at e
      exact e.symm
    have huH : ((h⁻¹ * g' : GeometricAutSubgroup p E (Cl E)) : GaloisClosureAutGroup E (Cl E)) ∈ GeometricSpanWith p N x :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Subgroup.mem_inf.2 ⟨huN, (h⁻¹ * g').2⟩))
    have hhH : ((h : GeometricAutSubgroup p E (Cl E)) : GaloisClosureAutGroup E (Cl E)) ∈ GeometricSpanWith p N x :=
      Subgroup.mem_subgroupOf.1 hh
    have e : g = ((h : GeometricAutSubgroup p E (Cl E)) : GaloisClosureAutGroup E (Cl E)) *
        ((h⁻¹ * g' : GeometricAutSubgroup p E (Cl E)) : GaloisClosureAutGroup E (Cl E)) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [e]
    exact mul_mem hhH huH

end G
end PadicSections
