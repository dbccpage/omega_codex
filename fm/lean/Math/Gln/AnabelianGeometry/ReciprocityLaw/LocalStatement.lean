import Gln.AnabelianGeometry.ReciprocityLaw.Curves

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open scoped Pointwise

namespace Extension
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K] (X : Extension K)
  (ι : AlgebraicClosure K →ₐ[ℚ_[p]] ℂ_[p]) (R : OpenSubgroup X.E)

variable (p) in
def layerForms : Set (↥(R.toSubgroup ⊓ X.Δ) → ℂ_[p]) :=
  {f | Continuous f ∧ ∀ x y, f (x * y) = f x + f y}

def layerFormsOfWeight (w : ℕ) : Submodule ℂ_[p] (↥(R.toSubgroup ⊓ X.Δ) → ℂ_[p]) :=
  Submodule.span ℂ_[p] {f ∈ X.layerForms p R | ∀ r ∈ R, ∀ σ : ℂ_[p] ≃+* ℂ_[p], Continuous σ →
    (∀ z, σ (ι z) = ι (X.proj r z)) → ∀ x y : ↥(R.toSubgroup ⊓ X.Δ), (y : X.E) = r * x * r⁻¹ →
      f y = algebraMap ℚ_[p] ℂ_[p] (cyclotomicCharacter _ p (X.proj r).toRingEquiv : ℤ_[p]) ^ w *
        σ (f x)}

def LayerWeightsZeroOne : Prop :=
  ∀ f ∈ X.layerForms p R, f ∈ X.layerFormsOfWeight ι R 0 ⊔ X.layerFormsOfWeight ι R 1

def LayerHasWeight (w : ℕ) : Prop := X.layerFormsOfWeight ι R w ≠ ⊥

end Extension

def Local.procyclicClosure {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (x : G) :
    Subgroup G :=
  (Subgroup.zpowers x).topologicalClosure

open Local (procyclicClosure)

structure StableGraph (Δ : Type) [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] (g : ℕ) where
  r : ℕ
  k : ℕ
  pos : 0 < k
  vertex : Fin k × Bool → Fin (r + 1)
  genus : Fin (r + 1) → ℕ
  sum_genus : ∑ v, genus v + k = g + r
  group : Fin (r + 1) → Subgroup Δ
  isClosed : ∀ v, IsClosed (group v : Set Δ)
  loop : ∀ h, group (vertex h)
  surface : ∀ v, ∃ (n : ℕ) (h : Fin n ≃ {h // vertex h = v}) (a b : Fin (genus v) → group v)
    (c : Fin n → group v), 2 < 2 * genus v + n ∧ IsSurfacePresentation a b c ∧
      procyclicClosure (fun j => (loop (h j) : Δ)) = procyclicClosure fun j => (c j : Δ)
  path : Fin k → Δ
  glue : ∀ e, path e * loop (e, false) * (path e)⁻¹ * loop (e, true) = 1
  universal : ∀ (Q : Type) [Group Q] [Finite Q] (φ : ∀ v, group v →* Q) (s : Fin k → Q),
    (∀ v, IsLocallyConstant (φ v)) →
    (∀ e, s e * φ _ (loop (e, false)) * (s e)⁻¹ * φ _ (loop (e, true)) = 1) →
    ∃! z : (Δ →* Q) × (Fin (r + 1) → Q), let (f, q) := z
      IsLocallyConstant f ∧ q 0 = 1 ∧ (∀ v (d : group v), f d = q v * φ v d * (q v)⁻¹) ∧
        ∀ e, f (path e) = q (vertex (e, true)) * s e * (q (vertex (e, false)))⁻¹
  rigid : ∀ v w (d : Δ), (∀ x ∈ group v, d⁻¹ * x * d ∈ group w) → v = w ∧ d ∈ group w

namespace StableGraph
variable {K : Type} [Field K] {X : Extension K} {Δ : Subgroup X.E} [Δ.Normal] {g : ℕ}
  (G : StableGraph Δ g)

def Moves (e : X.E) (h h' : Fin G.k × Bool) : Prop :=
  ∃ d ∈ Δ, let φ : MulAut Δ := MulAut.conjNormal (d * e)
    φ • G.group (G.vertex h) = G.group (G.vertex h') ∧
      φ • procyclicClosure (G.loop h : Δ) = procyclicClosure (G.loop h' : Δ)

structure IsOfCurves (L : IntermediateField K (AlgebraicClosure K)) : Prop where
  finite : FiniteDimensional K L
  galois : IsGalois K L
  moves : ∀ e h, ∃ h', G.Moves e h h'
  fixes : ∀ e, (∀ h, G.Moves e h h) ↔ X.proj e ∈ L.fixingSubgroup
  curve : ∀ v, ∃ (Y : Extension L) (τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure K) (j : Y.E →* X.E),
    Y.IsCurve ∧ Continuous j ∧ Function.Injective j ∧ (∀ y z, τ (Y.proj y z) = X.proj (j y) (τ z)) ∧
    Y.Δ.map j = (G.group v).map Δ.subtype ∧
    Subgroup.map j '' Y.cuspGroups =
      {I | ∃ h, G.vertex h = v ∧ ∃ d ∈ G.group v, I = procyclicClosure ((d * G.loop h * d⁻¹ : Δ) : X.E)}

end StableGraph

def Extension.IsGraphOfCurves {K : Type} [Field K] (X : Extension K) (g : ℕ) : Prop :=
  ∃ (G : StableGraph X.Δ g) (L : IntermediateField K (AlgebraicClosure K)), G.IsOfCurves L

structure LocalLawOver (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] (g : ℕ) :
    Prop where
  tfae : ∀ (X : Extension K) (ι : AlgebraicClosure K →ₐ[ℚ_[p]] ℂ_[p]), X.HasType g 0 → List.TFAE
    [X.IsCurve ∨ X.IsGraphOfCurves g,
     ∀ R, X.LayerWeightsZeroOne ι R ∧ X.LayerHasWeight ι R 0 ∧ X.LayerHasWeight ι R 1,
     (∀ R, X.LayerWeightsZeroOne ι R) ∧ ∃ R, X.LayerHasWeight ι R 1]
  not_both : ∀ X : Extension K, X.HasType g 0 → ¬ (X.IsCurve ∧ X.IsGraphOfCurves g)
  exists_graph : ∃ X : Extension K, X.HasType g 0 ∧ X.IsGraphOfCurves g

def LocalLaw : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (g : ℕ),
    p ≠ 2 → 2 ≤ g → LocalLawOver p K g

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
