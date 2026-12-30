import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.OpenMaps

noncomputable section

namespace PadicSections
namespace G
namespace GaloisStabilizerFixedFiniteLayer

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]

theorem finE (T : IntermediateField L A) [IsGalois L T] (F0 : Subgroup (TowerAutomorphismGroup L0 T))
    (hF0 : IsOpen ((F0.subgroupOf (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) : Subgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T)) :
      Set (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T))) (a : T) :
    ∃ E : IntermediateField L T, FiniteDimensional L E ∧ a ∈ E ∧
      ∀ x : T, (∀ h ∈ F0, h a = a → h x = x) → x ∈ E := by
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 hF0
  have h1U : (1 : TowerAutomorphismGroup L0 T) ∈ U := by
    have : (1 : ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) ∈ (F0.subgroupOf (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) : Set _) :=
      Subgroup.one_mem _
    rw [← hUe] at this
    exact this
  obtain ⟨E0, hE0f, hE0U⟩ := (krullTopology_mem_nhds_one_iff L0 T U).1 (hU.mem_nhds h1U)
  let b := Module.finBasis L0 E0
  let t : Set T := Set.range (fun i => (b i : T)) ∪ {a}
  haveI : Finite t := (Set.finite_range _).union (Set.finite_singleton a) |>.to_subtype
  let E := IntermediateField.adjoin L t
  have hfin : FiniteDimensional L E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have haE : a ∈ E := IntermediateField.subset_adjoin L t (Or.inr rfl)
  have hE0E : ∀ y ∈ E0, y ∈ E := by
    intro y hy
    have hs := b.sum_repr ⟨y, hy⟩
    have : y = ((∑ i, (b.repr ⟨y, hy⟩ i) • b i : E0) : T) := by rw [hs]
    rw [this]
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul]
    have hmem : ∀ i, (b i : T) ∈ E.restrictScalars L0 := fun i =>
      IntermediateField.subset_adjoin L t (Or.inl ⟨i, rfl⟩)
    exact (E.restrictScalars L0).sum_mem fun i _ => (E.restrictScalars L0).smul_mem (hmem i)
  refine ⟨E, hfin, haE, fun x hx => ?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup E]
  intro σ
  let h : TowerAutomorphismGroup L0 T := σ.1.restrictScalars L0
  have hFF : h ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T := fun c => σ.1.commutes _
  have hU' : h ∈ U := hE0U (fun y => by
    show σ.1 (y : T) = y
    exact σ.2 ⟨y, hE0E y y.2⟩)
  have hF : h ∈ F0 := by
    have : (⟨h, hFF⟩ : ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) ∈ (Subtype.val ⁻¹' U) := hU'
    rw [hUe] at this
    exact this
  exact hx h hF (σ.2 ⟨a, haE⟩)

end GaloisStabilizerFixedFiniteLayer
end G
end PadicSections
