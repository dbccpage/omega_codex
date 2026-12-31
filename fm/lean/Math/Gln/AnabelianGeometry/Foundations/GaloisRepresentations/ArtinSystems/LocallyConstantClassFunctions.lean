import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.GroupStatement

namespace PadicSections.G.LocallyConstantClassFunctions

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy

def LCs (H : Type) [Group H] [TopologicalSpace H] : Subalgebra ℂ (LocallyConstant H ℂ) where
  carrier := {f | ∀ x y : H, f (y * x * y⁻¹) = f x}
  mul_mem' := by
    intro a b ha hb x y
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [LocallyConstant.coe_mul, Pi.mul_apply, Pi.mul_apply, ha, hb]
  add_mem' := by
    intro a b ha hb x y
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [LocallyConstant.coe_add, Pi.add_apply, Pi.add_apply, ha, hb]
  algebraMap_mem' := by
    intro r x y
    rfl

end PadicSections.G.LocallyConstantClassFunctions

namespace PadicSections.G

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy PadicSections.G.LocallyConstantClassFunctions

def ClassFunctionAlgebraMapRigidity : Prop :=
  ∀ (E G : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (F : Subgroup E) [F.Normal],
    IsClosed (F : Set E) → commutator E ≤ F → ∀ d : G →* E ⧸ F, Continuous d →
  ∀ F0 : Subgroup E, F0 ≤ F → IsOpen ((F0.subgroupOf F : Subgroup F) : Set F) → F0.Normal →
  ∀ Ph : ∀ E' : Subgroup E, IsOpen (E' : Set E) → F ≤ E' →
      (LCs E' →ₐ[ℂ] LCs (subgroupOverOpenSubgroup F d E')),
    (∀ (E' : Subgroup E) (hE : IsOpen (E' : Set E)) (hF : F ≤ E') (V : OpenKernelComplexRep E') (f : LCs E'), (∀ x, (f : LocallyConstant E' ℂ) x = tr V.r x) →
      ∃ rh : OpenKernelComplexRep (subgroupOverOpenSubgroup F d E'),
        (∀ g, (Ph E' hE hF f : LocallyConstant (subgroupOverOpenSubgroup F d E') ℂ) g = tr rh.r g) ∧
        (NoInv V.r {x : E' | (x : E) ∈ F0} → NoInv rh.r {g : subgroupOverOpenSubgroup F d E' | d g = 1})) →
    (∀ (E' : Subgroup E) (hE : IsOpen (E' : Set E)) (hF : F ≤ E') (a : ℕ) (f f' : LCs E'),
      (∀ x, (f' : LocallyConstant E' ℂ) x = (f : LocallyConstant E' ℂ) (x ^ a)) →
      ∀ g, (Ph E' hE hF f' : LocallyConstant (subgroupOverOpenSubgroup F d E') ℂ) g =
        (Ph E' hE hF f : LocallyConstant (subgroupOverOpenSubgroup F d E') ℂ) (g ^ a)) →
    (∀ (E' : Subgroup E) (hE : IsOpen (E' : Set E)) (hF : F ≤ E') (E'' : Subgroup E) (hE' : IsOpen (E'' : Set E)) (hF' : F ≤ E'') (hle : E'' ≤ E') (f : LCs E') (f'' : LCs E''),
      (∀ x : E'', (f'' : LocallyConstant E'' ℂ) x = (f : LocallyConstant E' ℂ) ⟨x, hle x.2⟩) →
      ∀ g : subgroupOverOpenSubgroup F d E'', (Ph E'' hE' hF' f'' : LocallyConstant (subgroupOverOpenSubgroup F d E'') ℂ) g =
        (Ph E' hE hF f : LocallyConstant (subgroupOverOpenSubgroup F d E') ℂ)
          ⟨g, Subgroup.comap_mono (Subgroup.map_mono hle) g.2⟩) →
    (∀ (E' : Subgroup E) (hE : IsOpen (E' : Set E)) (hF : F ≤ E') (e : E) (g : G), QuotientGroup.mk' F e = d g → ∀ f f' : LCs E',
      (∀ (x : E') (hx : e * (x : E) * e⁻¹ ∈ E'),
        (f' : LocallyConstant E' ℂ) x = (f : LocallyConstant E' ℂ) ⟨_, hx⟩) →
      ∀ (h : subgroupOverOpenSubgroup F d E') (hh : g * (h : G) * g⁻¹ ∈ subgroupOverOpenSubgroup F d E'),
        (Ph E' hE hF f' : LocallyConstant (subgroupOverOpenSubgroup F d E') ℂ) h =
          (Ph E' hE hF f : LocallyConstant (subgroupOverOpenSubgroup F d E') ℂ) ⟨_, hh⟩) →
    (∀ (E' : Subgroup E) (hE : IsOpen (E' : Set E)) (hF : F ≤ E') (f : LCs E'),
      (∀ x φ : E', (φ : E) ∈ F → (f : LocallyConstant E' ℂ) (x * φ) = (f : LocallyConstant E' ℂ) x) →
      ∀ (g : subgroupOverOpenSubgroup F d E') (e : E'), QuotientGroup.mk' F e = d g →
        (Ph E' hE hF f : LocallyConstant (subgroupOverOpenSubgroup F d E') ℂ) g = (f : LocallyConstant E' ℂ) e) →
    ∃ c : G → E, Sys F d c F0 ∧ ∀ (E' : Subgroup E) (hE : IsOpen (E' : Set E)) (hF : F ≤ E') (f : LCs E') (g : subgroupOverOpenSubgroup F d E') (hc : c g ∈ E'),
      (Ph E' hE hF f : LocallyConstant (subgroupOverOpenSubgroup F d E') ℂ) g = (f : LocallyConstant E' ℂ) ⟨_, hc⟩

end PadicSections.G
