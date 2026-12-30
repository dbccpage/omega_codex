import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.H
open NumberField Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
def IsProPGroup₂ : Prop := ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)
def HasDeficiencyOneSubgroups : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [Pf F] (d : ℕ) (x : Fin (d + 1) → F) (ρ : F →ₜ* G), IsProPGroup₂ p F → (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ → ρ ≠ 1 →
  ∃ r : Fin d → F, ρ.toMonoidHom.ker = (Subgroup.normalClosure (Set.range r)).topologicalClosure
end
def IsPClosedUnramifiedOutside (p m : ℕ) {K N : Type} [Field K] [Field N] [Algebra K N] (M : IntermediateField K N) : Prop := (∀ q : Ideal (𝓞 N), q.IsMaximal → (m : 𝓞 N) ∉ q → q.inertia (N ≃ₐ[K] N) ≤ M.fixingSubgroup) ∧
  ∀ φ ∈ ContinuousCharactersModN p (N ≃ₐ[M] N), (∀ q : Ideal (𝓞 N), q.IsMaximal → (m : 𝓞 N) ∉ q → q.inertia (N ≃ₐ[M] N) ≤ φ.ker) → φ = 1
def ForallNumberFieldClosures (T : ∀ (p _ : ℕ) [Fact p.Prime] (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N], Prop) : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N] [IsAlgClosure K N], p ≠ 2 → p ∣ m → m ≠ 0 → T p m K N
def FewerRelationsThanGenerators : Prop := ForallNumberFieldClosures fun p m _ K N _ _ _ _ => ∀ M : IntermediateField K N, IsGalois K M → IsPClosedUnramifiedOutside p m M → HasDeficiencyOneSubgroups p (M ≃ₐ[K] M)
def WholeSolubleProPCases : Prop := ForallNumberFieldClosures fun p m _ K N _ _ _ _ => ∀ U : IntermediateField K N, U = NumberFieldCase₂.MaxUnramifiedOutside {v | (m : 𝓞 K) ∈ v} ⊥ → IsProPGroup₂ p (NumberFieldCase₂.PPartOver p ⊥ U ≃ₐ[K] NumberFieldCase₂.PPartOver p ⊥ U) ∧
  ∀ M ∈ ({U, NumberFieldCase₂.SolublePart U, NumberFieldCase₂.PPartOver p ⊥ U} : Set (IntermediateField K N)), IsGalois K M ∧ IsPClosedUnramifiedOutside p m M ∧ ∃ ρ : Multiplicative ℤ_[p] →ₜ* (M ≃ₐ[K] M), ρ ≠ 1
end ProPGrothendieck.RestrictedRamification.H
