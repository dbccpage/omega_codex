import Gln.AnabelianGeometry.CoveringTowers.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix

def FirstLayerStep : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (E : ProfiniteGrp.{0}) (ρ : FullRepresentation p g E)
    (T : Type) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
    (b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])) (α : E → T →ₜ* T) (K : Crowell p T)
    (A : K.Action α), 2 ≤ g → 4 * g - 1 ≤ p → (∀ e x, (b (α e x)).toAdd = ρ.hom e *ᵥ (b x).toAdd) →
    ∀ s ∈ large p E, K.IsGood {f | ∃ n ∈ s, ∀ v, f v = A.rep n v}

def CyclicStep : Prop :=
  ∀ (p r : ℕ) [Fact p.Prime] (T T₀ : Type) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
    [CommGroup T₀] [TopologicalSpace T₀] [IsTopologicalGroup T₀] (j : T →ₜ* T₀) (σ : T →ₜ* T)
    (c : CyclicCover p r j σ) (C : Type) [Group C] (K₀ : Crowell p T₀)
    (r₀ : C →* Module.End (Iwasawa p T₀) K₀.module) (τ : C → Iwasawa p T),
    7 ≤ p → 2 ≤ r → K₀.IsGood (Set.range r₀) → IsPseudocharacter (p * r) τ →
    (∀ n, ∃ a : ℕ → Iwasawa p T,
      HasTrace (r₀ n) (∑ i ∈ .range p, Iwasawa.map p j (a i) * Iwasawa.of p (c.down (.inl 0)) ^ i) ∧
        τ n = ∑ i ∈ .range p, (Iwasawa.map p σ ^ i) (a 0)) →
    ∃ (K : Crowell p T) (r₁ : C →* Module.End (Iwasawa p T) K.module) (f : K.Transition K₀ j),
      (∀ n, HasTrace (r₁ n) (τ n)) ∧ K.IsGood (Set.range r₁) ∧ ∀ n v, f.hom (r₁ n v) = r₀ n (f.hom v)

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (ρ : FullRepresentation p g G)
  (X : Level p g k G)

def LayerStep : Prop :=
  (∀ U : Cover X, ∃ x : Fin ((2 * g - 2) * U.subgroup.relIndex X.kernel + 2) → Layer U.subgroup,
    IsBasis p x) ∧
  ∀ (U U₀ : Cover X) (h : U.subgroup ≤ U₀.subgroup), U.subgroup.relIndex U₀.subgroup = p →
    ∃ (ξ : U₀.subgroup) (hξ : ξ.1 ∈ U.normalizer)
      (c : CyclicCover p ((2 * g - 2) * U₀.subgroup.relIndex X.kernel) (Layer.inclusion h)
        (Layer.act U.subgroup ⟨ξ, hξ⟩)), c.down (.inl 0) = Layer.mk _ ξ

def AlexanderStep : Prop := ∀ L : Lift X, ∃ S : System X, S.IsAlexander L

def LefschetzStep : Prop := ∀ L : Lift X, IsIntegralFamily ρ X L.family

def MemberStep : Prop :=
  ∀ (L : Lift X) (S : System X), S.IsAlexander L → S.HasTraces L.family.interpolant ∧
    ∀ (U : Cover X) (χ : Layer U.subgroup →* PadicAlgCl p)
      (hχ : IsOpen (χ.ker : Set (Layer U.subgroup))) (e : U.normalizer), χ ≠ 1 →
      e.1 ∈ characterStabilizer (χ.comp (Layer.mk _).toMonoidHom) →
        (S.complex U).HasFibreTrace ((S.action U).rep e) χ hχ
          (L.family.member (χ.comp (Layer.mk _).toMonoidHom) e)

def InterpolationStep : Prop :=
  ∀ V, IsIntegralFamily ρ X V → ∀ (U : Cover X) (e : X.group),
    V.Interpolates U.subgroup e (V.interpolant U.subgroup e)

def RealizationStep : Prop :=
  2 ≤ k → ∀ V, IsIntegralFamily ρ X V →
    (∀ U : Cover X, Nonempty (Realization (V.interpolant U.subgroup))) ∧
    ∀ (U U₀ : Cover X) (h : U.subgroup ≤ U₀.subgroup) (R : Realization (V.interpolant U.subgroup))
      (R₀ : Realization (V.interpolant U₀.subgroup)), U.subgroup.relIndex U₀.subgroup = p →
      ∃ f : R.complex.Transition R₀.complex (Layer.inclusion h), ∀ᶠ n in large p X.group,
        ∀ (hn : n ∈ R.domain) (hn₀ : n ∈ R₀.domain) v,
          f.hom (R.rep ⟨n, hn⟩ v) = R₀.rep ⟨n, hn₀⟩ (f.hom v)

def ActionStep : Prop :=
  2 ≤ k → ∀ V, IsIntegralFamily ρ X V → ∃ (m : ℤ_[p]ˣ) (S : System X)
    (τ : ∀ U : Subgroup X.group, X.group → Iwasawa p (Layer U)),
      S.HasTraces τ ∧ IsAdamsImage X m V.interpolant τ

def GroupStep : Prop :=
  ∀ S : System X, ∃ (L : Lift X) (S' : System X), S'.IsAlexander L ∧ ∀ U, S.SimilarAt S' U

def ExponentStep : Prop :=
  2 ≤ k → ∀ V, IsIntegralFamily ρ X V → ∀ (L : Lift X) (m : ℤ_[p]ˣ),
    IsAdamsImage X m V.interpolant L.family.interpolant → m = 1

def RigidityStep : Prop :=
  2 ≤ k → ∀ V, IsIntegralFamily ρ X V → ∀ S S' : System X, S.HasTraces V.interpolant →
    S'.HasTraces V.interpolant → ∀ U, S.SimilarAt S' U

def UniquenessStep : Prop :=
  ∀ (L L' : Lift X) (S S' : System X), S.IsAlexander L → S'.IsAlexander L' →
    (∀ U, S.SimilarAt S' U) → L.Isomorphic L'

def GenericStep : Prop :=
  2 ≤ k → ∀ V, IsIntegralFamily ρ X V →
    (∀ U : Cover X, Generically U.subgroup fun χ => IsIrreducibleCharacter (characterStabilizer χ)
      ((2 * g - 2) * U.subgroup.relIndex X.kernel) (V.member χ)) ∧
    ∀ W, IsIntegralFamily ρ X W → (IsGenericTwist X V W ↔
      ∀ U : Cover X, V.interpolant U.subgroup =ᶠ[large p X.group] W.interpolant U.subgroup)

end MainClauses.AnabelianReciprocity.Tower
