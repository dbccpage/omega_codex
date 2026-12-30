import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open Filter Topology MulAction Forms.Rigidity
open AnabelianReciprocityLaw (Extension FieldCurve)
open scoped Pointwise

variable {K : Type} [Field K]

structure PuncturedModel (p : ℕ) (X : Extension K) (k : Type) [Field k] [Algebra K k] where
  C : FieldCurve k
  θ : AlgebraicClosure K →+* C.Ω
  θ_algebraMap : ∀ x : K, θ (algebraMap K _ x) = algebraMap k _ (algebraMap K k x)
  f : (C.Ω ≃ₐ[C.F] C.Ω) →* X.E
  continuous : Continuous f
  proj_apply : ∀ s y, θ (X.proj (f s) y) = s (θ y)
  map : C.geometric.map f = X.Δ
  eq_one_iff : ∀ s : C.geometric, f s = 1 ↔ ∀ N : OpenNormalSubgroup C.geometric,
    C.kernel.subgroupOf C.geometric ≤ N.toSubgroup → IsPGroup p (C.geometric ⧸ N.toSubgroup) → s ∈ N
  cuspGroups : X.cuspGroups = {I : Subgroup X.E | ∃ V ∈ C.places,
    V.comap (algebraMap C.F C.Ω) ∈ C.cusps ∧ (I : Set X.E) = f '' C.inertia V}

structure PuncturedCover (p : ℕ) (X : Extension K) (k : Type) [Field k] where
  E : Type
  [field : Field E]
  [algebra : Algebra k E]
  [action : MulSemiringAction X.Δ E]
  [commutes : SMulCommClass X.Δ k E]
  [faithful : FaithfulSMul X.Δ E]
  isOpen : ∀ y : E, IsOpen (stabilizer X.Δ y : Set X.Δ)
  trdeg : Algebra.trdeg k E = 1
  fg : (FixedPoints.intermediateField X.Δ : IntermediateField k E).FG
  mem_cuspGroups : ∀ I, I ∈ X.cuspGroups ↔ I ≠ ⊥ ∧ ∃ w : Place k E, (stabilizer X.Δ w.ring).map X.Δ.subtype = I
  exists_root : ∀ f : E, (∀ w : Place k E, stabilizer X.Δ w.ring = ⊥ →
    ∃ u, w.ring.valuation f = w.ring.valuation u ^ p) → ∃ u, f = u ^ p

def geometricPart {X : Extension K} (N : OpenNormalSubgroup X.E) : OpenNormalSubgroup X.Δ :=
  ⟨⟨N.toSubgroup.subgroupOf X.Δ, N.isOpen.preimage continuous_subtype_val⟩, inferInstance⟩

def cuspidalPart {X : Extension K} (N : OpenNormalSubgroup X.E) : Subgroup X.E :=
  (Subgroup.closure (X.cuspidal ∩ N)).topologicalClosure

namespace PuncturedCover
attribute [instance] field algebra action commutes faithful
variable {p : ℕ} {X : Extension K} {k : Type} [Field k] (Y : PuncturedCover p X k)

def level (U : Subgroup X.Δ) : IntermediateField k Y.E := FixedPoints.intermediateField U

structure IsSymmetry (σ : k ≃+* k) (e : X.E) (ε : Y.E ≃+* Y.E) : Prop where
  map_algebraMap : ∀ c, ε (algebraMap k Y.E c) = algebraMap k Y.E (σ c)
  map_smul : ∀ (γ : X.Δ) y, ε (γ • y) = MulAut.conjNormal e γ • ε y

def Induces (ι : AlgebraicClosure K →+* k) (l : Filter (k ≃+* k)) : Prop :=
  ∀ U ∈ 𝓝 (1 : X.E), ∀ S : Finset Y.E, ∀ᶠ σ in l, ∃ e ∈ U, (∀ c, ι (X.proj e c) = σ (ι c)) ∧
    ∃ ε, Y.IsSymmetry σ e ε ∧ ∀ y ∈ S, ε y = y

def IsInvariant (ι : AlgebraicClosure K →+* k) : Prop :=
  ∀ (σ : k ≃+* k) (e : X.E), (∀ c, ι (X.proj e c) = σ (ι c)) → ∃ ε, Y.IsSymmetry σ e ε

end PuncturedCover

structure PuncturedRealization (p : ℕ) (X : Extension K) extends PuncturedCover p X (AlgebraicClosure K) where
  act : X.E →* E ≃+* E
  act_coe : ∀ (δ : X.Δ) y, act δ y = δ • y
  act_algebraMap : ∀ e c, act e (algebraMap _ E c) = algebraMap _ E (X.proj e c)
  eventually_act_eq : ∀ y, ∀ᶠ e in 𝓝 1, act e y = y

end MainClauses.AnabelianReciprocity.ProP.Cusps
