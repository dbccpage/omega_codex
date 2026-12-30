import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.Constants

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

def FiniteExtensionBasisImage (E : IntermediateField K (Cl K)) [FiniteDimensional K E] : Set (Cl K) :=
  Set.range fun i => ((Module.finBasis K E i : E) : Cl K)

def ConstantExtensionByBasis (p : ℕ) (E : IntermediateField K (Cl K)) [FiniteDimensional K E] :
    Subfield (Cl K) :=
  Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪
    FiniteExtensionBasisImage E)

variable {p : ℕ} (E : IntermediateField K (Cl K)) [FiniteDimensional K E]

theorem finiteExtensionBasisImage_fin : (FiniteExtensionBasisImage E).Finite := Set.finite_range _

theorem finiteExtensionBasisImage_sub : FiniteExtensionBasisImage E ⊆ (E : Set (Cl K)) := by
  rintro _ ⟨i, rfl⟩; exact (Module.finBasis K E i).2

theorem closureConstantField_le : ClosureConstantField (K := K) p ≤ ConstantExtensionByBasis p E := fun x hx =>
  Subfield.subset_closure (Or.inl (Or.inr hx))

theorem algebraMap_mem_constantExtensionField (a : K) : algebraMap K (Cl K) a ∈ ConstantExtensionByBasis p E :=
  Subfield.subset_closure (Or.inl (Or.inl ⟨a, rfl⟩))

theorem finiteExtensionBasisImage_mem {x : Cl K} (hx : x ∈ FiniteExtensionBasisImage E) : x ∈ ConstantExtensionByBasis p E :=
  Subfield.subset_closure (Or.inr hx)

theorem mem_fixingSubgroup_of_mem_geometricGroup {g : GK K} (hg : g ∈ GeometricGroupOfSubfield (ConstantExtensionByBasis p E)) :
    g ∈ E.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  set b := Module.finBasis K E
  have hs : x = ∑ i, (b.repr ⟨x, hx⟩ i) • ((b i : E) : Cl K) := by
    have h1 : ((∑ i, b.repr ⟨x, hx⟩ i • b i : E) : Cl K) = x := by rw [b.sum_repr]
    push_cast at h1
    exact h1.symm
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hg _ (finiteExtensionBasisImage_mem E ⟨i, rfl⟩)]

theorem mem_geometricGroup_of_mem_fixingSubgroup {g : GK K} (hg : g ∈ E.fixingSubgroup)
    (hk : ∀ x ∈ kSet (K := K) p, g x = x) : g ∈ GeometricGroupOfSubfield (ConstantExtensionByBasis p E) := by
  intro x hx
  have := RingHom.eqOn_field_closure (f := (g : Cl K →+* Cl K)) (g := RingHom.id (Cl K))
    (s := Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ FiniteExtensionBasisImage E)
    (by
      rintro y ((⟨a, rfl⟩ | hy) | hy)
      · simp
      · simpa using fixes_closureConstantField_of_fixes_kSet g hk y hy
      · simpa using (IntermediateField.mem_fixingSubgroup_iff E g).1 hg y
          (finiteExtensionBasisImage_sub E hy)) hx
  simpa using this

theorem map_mem_kSet (g : GK K) {x : Cl K} (hx : x ∈ kSet (K := K) p) :
    g x ∈ kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem map_mem_closureConstantField (g : GK K) {x : Cl K} (hx : x ∈ ClosureConstantField (K := K) p) :
    g x ∈ ClosureConstantField (K := K) p := by
  have : ClosureConstantField (K := K) p ≤ (ClosureConstantField (K := K) p).comap (g : Cl K →+* Cl K) :=
    Subfield.closure_le.2 fun y hy => Subfield.subset_closure (map_mem_kSet g hy)
  exact this hx

theorem map_mem_constantExtensionField {g : GK K} (hg : g ∈ E.fixingSubgroup) {x : Cl K}
    (hx : x ∈ ConstantExtensionByBasis p E) : g x ∈ ConstantExtensionByBasis p E := by
  have : ConstantExtensionByBasis p E ≤ (ConstantExtensionByBasis p E).comap (g : Cl K →+* Cl K) := by
    refine Subfield.closure_le.2 ?_
    rintro y ((⟨a, rfl⟩ | hy) | hy) <;> simp only [SetLike.mem_coe, Subfield.mem_comap]
    · change g (algebraMap K (Cl K) a) ∈ _
      rw [AlgEquiv.commutes]; exact algebraMap_mem_constantExtensionField E a
    · exact closureConstantField_le E (map_mem_closureConstantField g hy)
    · change g y ∈ _
      rw [(IntermediateField.mem_fixingSubgroup_iff E g).1 hg y (finiteExtensionBasisImage_sub E hy)]
      exact finiteExtensionBasisImage_mem E hy
  exact this hx

theorem map_mem_constantExtensionField_iff {g : GK K} (hg : g ∈ E.fixingSubgroup) (x : Cl K) :
    g x ∈ ConstantExtensionByBasis p E ↔ x ∈ ConstantExtensionByBasis p E := by
  refine ⟨fun h => ?_, map_mem_constantExtensionField E hg⟩
  have hg' : g⁻¹ ∈ E.fixingSubgroup := inv_mem hg
  have := map_mem_constantExtensionField E hg' h
  simpa using this

end G
end PadicSections

end
