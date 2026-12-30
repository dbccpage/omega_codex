import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

section Fx
variable {k Mf : Type} [Field k] [Field Mf] [Algebra k Mf] (H : Subgroup (RingAut Mf))

def autSubgroupFixedField (hk : ∀ h ∈ H, ∀ s : k, h (algebraMap k Mf s) = algebraMap k Mf s) : IntermediateField k Mf :=
  { FixedPoints.subfield H Mf with algebraMap_mem' := fun s g => hk g.1 g.2 s }

variable {H} (hk : ∀ h ∈ H, ∀ s : k, h (algebraMap k Mf s) = algebraMap k Mf s)

theorem mem_groupFixedField_iff (z : Mf) : z ∈ autSubgroupFixedField H hk ↔ ∀ h ∈ H, h z = z :=
  ⟨fun hz h hh => hz ⟨h, hh⟩, fun hz g => hz g.1 g.2⟩

theorem finrank_groupFixedField_eq_card [Finite H] : Module.finrank (autSubgroupFixedField H hk) Mf = Nat.card H := by
  have : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card H Mf

end Fx

section Gp
variable {k : Type} [Field k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {KK : Type} [Field KK] [Algebra k KK] (af : G →* RingAut KK)

def fieldElementStabiliser (z : KK) : Subgroup G where
  carrier := {f | af f z = z}
  mul_mem' {a b} ha hb := by
    show af (a * b) z = z
    rw [map_mul, RingAut.mul_apply, show af b z = z from hb, show af a z = z from ha]
  one_mem' := by show af 1 z = z; rw [map_one]; rfl
  inv_mem' {a} ha := by
    show af a⁻¹ z = z
    have ha' : af a z = z := ha
    calc af a⁻¹ z = af a⁻¹ (af a z) := by rw [ha']
      _ = z := by rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

theorem mem_fieldElementStabiliser (z : KK) (f : G) : f ∈ fieldElementStabiliser af z ↔ af f z = z := Iff.rfl

variable [CompactSpace G]

theorem exists_open_normal_le_fixer_fixedField (hlin : ∀ z : KK, IsOpen {f : G | af f z = z}) (U : Subgroup G) (hU : IsOpen (U : Set G))
    (hker : ∀ f : G, af f = 1 → f ∈ U) :
    ∃ N0 : Subgroup G, N0.Normal ∧ IsOpen (N0 : Set G) ∧ N0 ≤ U ∧
      ∀ f : G, (∀ z : KK, (∀ n ∈ N0, af n z = z) → af f z = z) → f ∈ N0 := by
  classical
  have hcl : ∀ z : KK, IsOpen ((fieldElementStabiliser af z : Set G)ᶜ) := fun z =>
    (Subgroup.isClosed_of_isOpen (fieldElementStabiliser af z) (hlin z)).isOpen_compl
  have hc : IsCompact ((U : Set G)ᶜ) := hU.isClosed_compl.isCompact
  have hcov : (U : Set G)ᶜ ⊆ ⋃ z : KK, (fieldElementStabiliser af z : Set G)ᶜ := by
    intro f hf
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not, SetLike.mem_coe] at h
    exact hf (hker f (RingEquiv.ext fun z => (mem_fieldElementStabiliser af z f).1 (h z)))
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover _ hcl hcov
  let W : Subgroup G := ⨅ z : t, fieldElementStabiliser af (z : KK)
  have hWo : IsOpen (W : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun z => hlin (z : KK)
  have hWm : ∀ f : G, f ∈ W ↔ ∀ z ∈ t, af f z = z := fun f => by
    rw [Subgroup.mem_iInf]
    exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z z.2⟩
  have hWU : W ≤ U := by
    intro f hf
    by_contra h
    have h2 := ht h
    simp only [Set.mem_iUnion, Set.mem_compl_iff, SetLike.mem_coe] at h2
    obtain ⟨z, hz, hz2⟩ := h2
    exact hz2 ((hWm f).1 hf z hz)
  have : Finite (G ⧸ W) := Subgroup.quotient_finite_of_isOpen W hWo
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨W.normalCore, inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (W.normalCore_isClosed (Subgroup.isClosed_of_isOpen W hWo)), (W.normalCore_le).trans hWU, fun f hf => ?_⟩
  have hfix : ∀ (g : G) (z : KK), z ∈ t → ∀ n ∈ W.normalCore, af n (af g z) = af g z := by
    intro g z hz n hn
    have h1 : af (g⁻¹ * n * g⁻¹⁻¹) z = z := (hWm _).1 (hn g⁻¹) z hz
    have h2 : n * g = g * (g⁻¹ * n * g⁻¹⁻¹) := by group
    rw [← RingAut.mul_apply, ← map_mul, h2, map_mul, RingAut.mul_apply, h1]
  intro b
  refine (hWm _).2 fun z hz => ?_
  have h3 : af f (af b⁻¹ z) = af b⁻¹ z := hf _ (hfix b⁻¹ z hz)
  rw [map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, h3, ← RingAut.mul_apply, ← map_mul,
    mul_inv_cancel, map_one]
  rfl

end Gp

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
