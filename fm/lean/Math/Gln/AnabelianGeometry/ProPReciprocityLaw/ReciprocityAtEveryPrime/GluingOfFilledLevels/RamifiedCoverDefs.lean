import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Filling

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing

open Filter Topology MulAction Forms.Rigidity Cusps

open AnabelianReciprocityLaw (Extension)

open scoped Pointwise

structure RamifiedCover (p : ℕ) (k : Type) [Field k] (G : Type) [Group G] [TopologicalSpace G] where
  E : Type
  [field : Field E]
  [algebra : Algebra k E]
  [action : MulSemiringAction G E]
  [commutes : SMulCommClass G k E]
  isOpen : ∀ y : E, IsOpen (stabilizer G y : Set G)
  trdeg : Algebra.trdeg k E = 1
  fg : ∀ U : OpenSubgroup G, (FixedPoints.intermediateField U.toSubgroup : IntermediateField k E).FG
  exists_root : ∀ f : E, (∀ w : Place k E, ∃ u, w.ring.valuation f = w.ring.valuation u ^ p) → ∃ u, f = u ^ p

variable {p : ℕ} {K k G : Type} [Field K] [Field k] [Group G] [TopologicalSpace G] {X : Extension K}

namespace RamifiedCover

attribute [instance] field algebra action commutes

def level (Z : RamifiedCover p k G) (U : Subgroup G) : IntermediateField k Z.E := FixedPoints.intermediateField U

def ramified (Z : RamifiedCover p k G) : Set G := {γ | ∃ w : Place k Z.E, γ • w.ring = w.ring}

structure IsFilled (Z : RamifiedCover p k X.Δ) (N : OpenNormalSubgroup X.E) : Prop where
  smul_eq : ∀ γ : X.Δ, γ.1 ∈ cuspidalPart N → ∀ y : Z.E, γ • y = y
  mem_cuspidalPart : ∀ γ ∈ Z.ramified, γ.1 ∈ N → γ.1 ∈ cuspidalPart N

end RamifiedCover

structure RamifiedRealization (p : ℕ) (X : Extension K) extends RamifiedCover p (AlgebraicClosure K) X.Δ where
  act : X.E →* E ≃+* E
  act_coe : ∀ (δ : X.Δ) y, act δ y = δ • y
  act_algebraMap : ∀ e c, act e (algebraMap _ E c) = algebraMap _ E (X.proj e c)
  eventually_act_eq : ∀ y, ∀ᶠ e in 𝓝 1, act e y = y

def HasGermOfActionOnFilledLevel {N : OpenNormalSubgroup X.E} (A : Filling N) (Z : UniversalCover p (AlgebraicClosure K) A.P) : Prop :=
  ∀ S : Finset Z.E, ∀ᶠ e : X.E in 𝓝 1, ∃ ε : Z.E ≃+* Z.E, (∀ c, ε (algebraMap _ Z.E c) = algebraMap _ Z.E (X.proj e c)) ∧
    (∀ (γ : A.P) z, ε (γ • z) = A.conj e γ • ε z) ∧ ∀ z ∈ S, ε z = z

variable (k) in
def JacobiansAreDivisible : Prop :=
  ∀ (F : Type) [Field F] [Algebra k F] [IsFunctionField k F] (D : Place k F →₀ ℤ) (n : ℕ), 0 < n →
    (D.sum fun _ m => m) = 0 → ∃ f : F, f ≠ 0 ∧ ∀ v : Place k F, (n : ℤ) ∣ v.ord f - D v

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing
