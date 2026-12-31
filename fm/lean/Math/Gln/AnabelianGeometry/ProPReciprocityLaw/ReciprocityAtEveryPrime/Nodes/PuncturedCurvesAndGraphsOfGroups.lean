import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.WeilLayerStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Topology Matrix Module AnabelianReciprocityLaw ProP.Count
open Eigenforms (Automorphism HasNode)
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime]

section punctured
variable {D J : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

def procyclicSubgroup (x : D) : Subgroup D := (Subgroup.zpowers x).topologicalClosure

def cuspidal (z : J → D) : Set D := {x | ∃ (j : J) (γ : D), γ⁻¹ * x * γ ∈ procyclicSubgroup (z j)}

def IsFreeBasis {I : Type} (x : I → D) : Prop :=
  (∀ N : OpenNormalSubgroup D, IsPGroup p (D ⧸ N.toSubgroup)) ∧
    ∀ (Q : Type) [Group Q] [Finite Q] (x' : I → Q), IsPGroup p Q → ∃! f : D →* Q, IsLocallyConstant f ∧ f ∘ x = x'

def IsPuncturedGroup (z : J → D) : Prop :=
  (∀ N : OpenNormalSubgroup D, IsPGroup p (D ⧸ N.toSubgroup)) ∧
    ∃ (g n : ℕ) (a b : Fin g → D) (c : Fin n → D) (e : Fin n ≃ J), 1 ≤ n ∧ 3 ≤ 2 * g + n ∧ surfaceWord a b c = 1 ∧
      (∃ u : ℤ_[p]ˣ, ∀ i, ∃ power : Multiplicative ℤ_[p] →* D, Continuous power ∧ power (.ofAdd 1) = z (e i) ∧
        IsConj (power (.ofAdd u.1)) (c i)) ∧
      ∀ (Q : Type) [Group Q] [Finite Q] (a' b' : Fin g → Q) (c' : Fin n → Q), IsPGroup p Q →
        surfaceWord a' b' c' = 1 → ∃! f : D →* Q, IsLocallyConstant f ∧ f ∘ a = a' ∧ f ∘ b = b' ∧ f ∘ c = c'

structure PuncturedCurve (z : J → D) where
  E : Type
  [group : Group E]
  [topologicalSpace : TopologicalSpace E]
  [isTopologicalGroup : IsTopologicalGroup E]
  [compactSpace : CompactSpace E]
  [totallyDisconnectedSpace : TotallyDisconnectedSpace E]
  incl : D →* E
  isClosedEmbedding : IsClosedEmbedding incl
  proj : E →* Gal(PadicAlgCl p/ℚ_[p])
  continuous_proj : Continuous proj
  isOpenMap_proj : IsOpenMap proj
  ker_proj : proj.ker = incl.range
  act : E →* MulAut D
  incl_act : ∀ e x, incl (act e x) = e * incl x * e⁻¹
  act_cusp : ∀ e j, ∃ γ : D, γ⁻¹ * act e (z j) * γ ∈ procyclicSubgroup (z j)
  F : Type
  [field : Field F]
  [algebra : Algebra (PadicAlgCl p) F]
  [action : MulSemiringAction D F]
  [commutes : SMulCommClass D (PadicAlgCl p) F]
  [faithful : FaithfulSMul D F]
  lift : E →* F ≃+* F
  lift_incl : ∀ (x : D) y, lift (incl x) y = x • y
  lift_algebraMap : ∀ e (c : PadicAlgCl p), lift e (algebraMap _ F c) = algebraMap _ F (proj e c)
  eventually_lift_eq : ∀ y, ∀ᶠ e in 𝓝 1, lift e y = y
  trdeg : Algebra.trdeg (PadicAlgCl p) F = 1
  fg : (FixedPoints.intermediateField D : IntermediateField (PadicAlgCl p) F).FG
  mem_cuspidal : ∀ x : D, x ∈ cuspidal z ↔
    ∃ V : ValuationSubring F, V ≠ ⊤ ∧ (∀ c : PadicAlgCl p, algebraMap _ F c ∈ V) ∧ x • V = V
  exists_root : ∀ f : F, (∀ V : ValuationSubring F, V ≠ ⊤ → (∀ c : PadicAlgCl p, algebraMap _ F c ∈ V) →
    ∃ u, V.valuation f = V.valuation u ^ p) → ∃ u, f = u ^ p

namespace PuncturedCurve
attribute [instance] group topologicalSpace isTopologicalGroup compactSpace totallyDisconnectedSpace field algebra
  action commutes faithful

variable {p} {z : J → D} (C : PuncturedCurve p z) (U : OpenNormalSubgroup D)

def levelAut (e : C.E) : MulAut U.toSubgroup := restrictAut U.toSubgroup (C.act e)

structure Filling where
  Q : Type
  [group : Group Q]
  [topologicalSpace : TopologicalSpace Q]
  [isTopologicalGroup : IsTopologicalGroup Q]
  [compactSpace : CompactSpace Q]
  [totallyDisconnectedSpace : TotallyDisconnectedSpace Q]
  q : U.toSubgroup →* Q
  continuous : Continuous q
  surjective : Function.Surjective q
  ker : q.ker = (Subgroup.closure {x : U.toSubgroup | x.1 ∈ cuspidal z}).topologicalClosure
  Y : Curve p (PadicAlgCl p) Q
  embed : Y.E →ₐ[PadicAlgCl p] C.F
  embed_smul : ∀ x y, embed (q x • y) = x.1 • embed y
  exists_embed : ∀ y : C.F, (∀ x ∈ q.ker, x.1 • y = y) → ∃ y', embed y' = y
  eventually_conj : ∀ N ∈ 𝓝 (1 : Q), ∀ᶠ e in 𝓝 1, ∃ γ ∈ N, ∀ x,
    q (C.levelAut U e x) = γ * Y.aut (C.proj e).toRingEquiv (q x) * γ⁻¹

attribute [instance] Filling.group Filling.topologicalSpace Filling.isTopologicalGroup Filling.compactSpace
  Filling.totallyDisconnectedSpace

variable {U}

structure HasNoLineAt (t : Character p U.toSubgroup) : Prop where
  no_line (v : Member t) : (∀ᶠ e in 𝓝 1, ∃ c : PadicAlgCl p, memberAction t (C.levelAut U e) v = c • v) → v = 0
  no_hyperplane (f : cohomology t) : (∀ᶠ e in 𝓝 1, ∃ c : PadicAlgCl p, pullback t t (C.levelAut U e) f = c • f) → f = 0

def HasBothWeightsAt (t : Character p U.toSubgroup) : Prop :=
  ∀ (r : ℕ) (b : Basis (Fin r) (PadicAlgCl p) (Member t)) (τ : Automorphism p), Isometry τ → ∀ w ≤ 1,
    ∃ v : Fin r → ℂ_[p], v ≠ 0 ∧ ∀ᶠ e in 𝓝 1, ∀ s : ℂ_[p] ≃+* ℂ_[p], Isometry s →
      (∀ c, s (algebraMap (PadicAlgCl p) _ c) = algebraMap (PadicAlgCl p) _ (C.proj e c)) →
      ((LinearMap.toMatrix b b (memberAction t (C.levelAut U e))).map τ).map (algebraMap _ ℂ_[p]) *ᵥ (s ∘ v) =
        algebraMap ℚ_[p] ℂ_[p] ((cyclotomicCharacter (PadicAlgCl p) p (C.proj e).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) ^ w • v

end PuncturedCurve
end punctured

structure GraphOfGroups (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] where
  Vertex : Type
  Edge : Type
  [finiteVertex : Finite Vertex]
  [finiteEdge : Finite Edge]
  [nonemptyEdge : Nonempty Edge]
  root : Vertex
  isPGroup : ∀ N : OpenNormalSubgroup P, IsPGroup p (P ⧸ N.toSubgroup)
  group : Vertex → Subgroup P
  isClosed : ∀ v, IsClosed (group v : Set P)
  vertex : Edge × Bool → Vertex
  gen : Edge × Bool → P
  gen_mem : ∀ b, gen b ∈ group (vertex b)
  letter : Edge → P
  relation : ∀ e, letter e * gen (e, false) * (letter e)⁻¹ * gen (e, true) = 1
  isPuncturedGroup : ∀ v, IsPuncturedGroup p fun b : {b // vertex b = v} =>
    (⟨gen b, (congrArg group b.2).le (gen_mem b)⟩ : group v)
  presents : ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q → ∀ (φ : ∀ v, group v →* Q) (s : Edge → Q),
    (∀ v, IsLocallyConstant (φ v)) →
    (∀ e, s e * φ _ ⟨_, gen_mem (e, false)⟩ * (s e)⁻¹ * φ _ ⟨_, gen_mem (e, true)⟩ = 1) →
    ∃! a : (P →* Q) × (Vertex → Q), IsLocallyConstant a.1 ∧ a.2 root = 1 ∧
      (∀ v (x : group v), a.1 x = a.2 v * φ v x * (a.2 v)⁻¹) ∧
      ∀ e, a.1 (letter e) = a.2 (vertex (e, true)) * s e * (a.2 (vertex (e, false)))⁻¹
  connected : ∀ f : Vertex → P → ZMod p, (∀ v, IsLocallyConstant (f v)) →
    (∀ v γ, ∀ x ∈ group v, f v (γ * x) = f v γ) →
    (∀ e γ, f (vertex (e, false)) (γ * letter e) = f (vertex (e, true)) γ) → ∀ v w γ δ, f v γ = f w δ
  rigid : ∀ v w (γ : P), (∀ x ∈ group v, γ⁻¹ * x * γ ∈ group w) → v = w ∧ γ ∈ group w
  letter_notMem : ∀ e, vertex (e, false) = vertex (e, true) → letter e ∉ group (vertex (e, true))

namespace GraphOfGroups
attribute [instance] finiteVertex finiteEdge nonemptyEdge

variable {p} {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (G : GraphOfGroups p P)

instance instCompactSpaceSubtypeMemSubgroupGroup [CompactSpace P] (v : G.Vertex) : CompactSpace (G.group v) :=
  isCompact_iff_compactSpace.1 (G.isClosed v).isCompact

def cusps (v : G.Vertex) (b : {b // G.vertex b = v}) : G.group v :=
  ⟨G.gen b, (congrArg G.group b.2).le (G.gen_mem b)⟩

def level (V : OpenNormalSubgroup P) (v : G.Vertex) : OpenNormalSubgroup (G.group v) :=
  ⟨⟨V.toSubgroup.subgroupOf (G.group v), V.isOpen.preimage continuous_subtype_val⟩, inferInstance⟩

def piece (V : OpenNormalSubgroup P) (v : G.Vertex) (γ : P) : (G.level V v).toSubgroup →* V.toSubgroup :=
  MonoidHom.mk' (fun x => ⟨γ * x.1.1 * γ⁻¹, V.isNormal'.conj_mem _ x.2 γ⟩) fun x y => Subtype.ext (by simp)

def IsRamified {V : OpenNormalSubgroup P} (t : Character p V.toSubgroup) : Prop :=
  ∀ b (γ : P), ∃ (x : V.toSubgroup) (n : ℕ), x.1 = γ * G.gen b ^ n * γ⁻¹ ∧ t x ≠ 1

def Induces {v : G.Vertex} (C : PuncturedCurve p (G.cusps v)) (Ψ : Automorphism p → MulAut P) : Prop :=
  ∀ N ∈ 𝓝 (1 : P), ∀ᶠ e in 𝓝 1, ∃ γ ∈ N, ∀ x : G.group v, Ψ (C.proj e).toRingEquiv x = γ * C.act e x * γ⁻¹

end GraphOfGroups

def NodeGivesGraphOfPuncturedCurves₂ : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p)
    (Ψ : Automorphism p → MulAut X.Δ), IsWeil p g X → (Marking.id X).Induces ι (globalGalois _) Ψ → HasNode X ι →
    ∃ G : GraphOfGroups p X.Δ, ∀ v, ∃ C : PuncturedCurve p (G.cusps v), G.Induces C Ψ

def MayerVietoris : Prop :=
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (G : GraphOfGroups p P) (V : OpenNormalSubgroup P) (t : Character p V.toSubgroup),
    IsOpen (t.ker : Set V.toSubgroup) → G.IsRamified t →
    (∀ f ∈ cohomology t, (∀ v γ, f ∘ G.piece V v γ = 0) → f = 0) ∧
      ∀ v, ∀ f₀ ∈ cohomology (t.comp (G.piece V v 1)), ∃ f ∈ cohomology t, f ∘ G.piece V v 1 = f₀ ∧
        ∀ w γ, ¬(w = v ∧ γ ∈ V.toSubgroup ⊔ G.group v) → f ∘ G.piece V w γ = 0

def GenericOnPieces : Prop :=
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (G : GraphOfGroups p P), ∀ᶠ V : OpenNormalSubgroup P in atBot, (∀ v, V.toSubgroup ⊔ G.group v ≠ ⊤) ∧
      (∀ᶠ t in generic p V.toSubgroup, G.IsRamified t) ∧
      ∀ v, ∀ S ∈ generic p (G.level V v).toSubgroup, ∀ᶠ t in generic p V.toSubgroup, ∀ γ, t.comp (G.piece V v γ) ∈ S

def UnramifiedCoversGlue : Prop :=
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (G : GraphOfGroups p P) (V₀ : OpenNormalSubgroup P) (U : ∀ v, OpenNormalSubgroup (G.group v)),
    (∀ v, cuspidal (G.cusps v) ∩ G.level V₀ v ⊆ U v) →
    ∃ V ≤ V₀, ∀ v, G.level V v ≤ U v ∧ cuspidal (G.cusps v) ∩ G.level V₀ v ⊆ G.level V v

def LevelsHaveFillings : Prop :=
  ∀ (D J : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D]
    (z : J → D) (C : PuncturedCurve p z), IsPuncturedGroup p z →
    ∀ᶠ U : OpenNormalSubgroup D in atBot, ∃ (A : C.Filling U) (g : ℕ), 2 ≤ g ∧ IsProSurfaceGroup p g A.Q

def MembersHaveBothWeights : Prop :=
  ∀ (D J : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D]
    (z : J → D) (C : PuncturedCurve p z), IsPuncturedGroup p z →
    ∀ᶠ U : OpenNormalSubgroup D in atBot, ∀ᶠ t in generic p U.toSubgroup, C.HasBothWeightsAt t

def fixedSpace {k W : Type} [Field k] [AddCommGroup W] [Module k W] (S : Set (End k W)) : Submodule k W :=
  ⨅ a ∈ S, LinearMap.eqLocus a LinearMap.id

def SmallMagnusInvariantsVanishGenerically₂ : Prop :=
  ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D]
    (k : ℕ) (x : Fin (k + 1) → D) (U : OpenNormalSubgroup D) (M : Set (MulAut U.toSubgroup))
    (θ : Character p U.toSubgroup), IsFreeBasis p x → (∀ α ∈ M, Continuous α ∧ ∀ y, Density.FixesClass α y) →
    (∀ γ : D, ∀ α ∈ M, MulAut.conjNormal γ * α * (MulAut.conjNormal γ)⁻¹ ∈ M) →
    IsOpen (θ.ker : Set U.toSubgroup) → θ ≠ 1 →
    finrank (PadicAlgCl p) (fixedSpace (memberAction θ '' M)) < U.toSubgroup.index →
    finrank (PadicAlgCl p) (fixedSpace (pullback θ θ '' M)) < U.toSubgroup.index →
    ∀ᶠ t in generic p U.toSubgroup, fixedSpace (memberAction t '' M) = ⊥ ∧ fixedSpace (pullback t t '' M) = ⊥

def MembersHaveNoLine : Prop :=
  ∀ (D J : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D]
    (z : J → D) (C : PuncturedCurve p z), IsPuncturedGroup p z →
    ∀ᶠ U₀ : OpenNormalSubgroup D in atBot, ∃ U₁ : OpenNormalSubgroup D, cuspidal z ∩ U₀ ⊆ U₁ ∧
      ∀ U ≤ U₁, cuspidal z ∩ U₀ ⊆ U → ∀ᶠ t in generic p U.toSubgroup, C.HasNoLineAt t

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
