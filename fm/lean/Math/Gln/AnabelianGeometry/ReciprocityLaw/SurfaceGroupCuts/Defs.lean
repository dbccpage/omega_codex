import Gln.AnabelianGeometry.ReciprocityLaw.Curves

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

def procyclicClosure {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (x : G) :
    Subgroup G := (Subgroup.zpowers x).topologicalClosure

structure Cut (G : Type) [Group G] [TopologicalSpace G] where
  (Vertex Edge Leg : Type)
  [finiteVertex : Finite Vertex] [finiteEdge : Finite Edge] [finiteLeg : Finite Leg]
  root : Vertex
  vertex : Edge × Bool ⊕ Leg → Vertex
  group : Vertex → Subgroup G
  isClosed : ∀ v, IsClosed (group v : Set G)
  loop : Edge × Bool ⊕ Leg → G
  loop_mem : ∀ f, loop f ∈ group (vertex f)
  piece : ∀ v, ∃ (g n : ℕ) (a b : Fin g → group v) (c : Fin n → group v)
    (flag : Fin n ≃ {f // vertex f = v}), 2 < 2 * g + n ∧ IsSurfacePresentation a b c ∧
      ∀ i, ∃ d ∈ group v, loop (flag i) = d * c i * d⁻¹
  path : Edge → G
  glue : ∀ e, path e * loop (.inl (e, false)) * (path e)⁻¹ * loop (.inl (e, true)) = 1
  universal : ∀ (Q : Type) [Group Q] [Finite Q] (φ : ∀ v, group v →* Q) (s : Edge → Q),
    (∀ v, IsLocallyConstant (φ v)) →
    (∀ e, s e * φ _ ⟨_, loop_mem (.inl (e, false))⟩ * (s e)⁻¹ *
      φ _ ⟨_, loop_mem (.inl (e, true))⟩ = 1) →
    ∃! F : (G →* Q) × (Vertex → Q), IsLocallyConstant F.1 ∧ F.2 root = 1 ∧
      (∀ v (x : group v), F.1 x = F.2 v * φ v x * (F.2 v)⁻¹) ∧
      ∀ e, F.1 (path e) = F.2 (vertex (.inl (e, true))) * s e * (F.2 (vertex (.inl (e, false))))⁻¹

attribute [instance] Cut.finiteVertex Cut.finiteEdge Cut.finiteLeg

def Cut.IsKeptBy {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Cut G)
    (φ : MulAut G) : Prop :=
  ∀ f, ∃ f' d, ∀ x, (x ∈ Γ.group (Γ.vertex f) ↔ d * φ x * d⁻¹ ∈ Γ.group (Γ.vertex f')) ∧
    (x ∈ procyclicClosure (Γ.loop f) ↔ d * φ x * d⁻¹ ∈ procyclicClosure (Γ.loop f'))

namespace Extension
variable {K : Type} [Field K] (X : Extension K)

def IsCut (Γ : Cut X.Δ) : Prop :=
  X.cuspGroups = {I | ∃ (j : Γ.Leg) (d : X.Δ), I = procyclicClosure ((d * Γ.loop (.inr j) * d⁻¹ : X.Δ) : X.E)}

structure Keeps (Γ : Cut X.Δ) : Prop where
  isCut : X.IsCut Γ
  edge : Nonempty Γ.Edge
  kept : ∀ e : X.E, Γ.IsKeptBy (MulAut.conjNormal e)

structure VertexNormalizer (Γ : Cut X.Δ) (v : Γ.Vertex) {L : Type} [Field L] [Algebra K L]
    (X' : Extension L) where
  τ : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure K
  map : X'.E →* X.E
  continuous : Continuous map
  injective : Function.Injective map
  proj_apply : ∀ e x, τ (X'.proj e x) = X.proj (map e) (τ x)
  range : map.range = Subgroup.normalizer ((Γ.group v).map X.Δ.subtype : Set X.E)
  geometric : X'.Δ.map map = (Γ.group v).map X.Δ.subtype
  cuspGroups : Subgroup.map map '' X'.cuspGroups = {I | ∃ f, Γ.vertex f = v ∧ ∃ d ∈ Γ.group v,
    I = procyclicClosure ((d * Γ.loop f * d⁻¹ : X.Δ) : X.E)}

def IsNodalCurve : Prop :=
  ∃ Γ, X.Keeps Γ ∧ ∀ v, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
    (X' : Extension L), Nonempty (X.VertexNormalizer Γ v X') ∧ X'.IsCurve

structure IsPeriodic (y : X.Δ) : Prop where
  ne_one : y ≠ 1
  not_cuspidal : (y : X.E) ∉ X.cuspidal
  finite : ∃ S : Finset X.Δ, ∀ e : X.E, ∃ z ∈ S, ∃ d : X.Δ,
    procyclicClosure (MulAut.conjNormal e y) = procyclicClosure (d * z * d⁻¹)

def HasFiniteOrbit : Prop := ∃ y, X.IsPeriodic y

end Extension
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
