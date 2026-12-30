import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Projection
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.FiniteDimensional
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.InvarianceOutsideS
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.GoodPlaces
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
open AutomorphicRepComparison (Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
structure Facts (M : Submodule ℂ (GK K n → ℂ)) (𝔞 : Place K → Set (GK K n →₀ ℂ)) (S : Finset (Pl K)) : Prop where
  supp : ∀ u, ∀ x ∈ 𝔞 u, ∀ c ∈ x.support, c ∈ PlaceCompactSubgroup (n := n) u
  gen : ∀ u (V : Submodule ℂ (GK K n → ℂ)), IsAdelicLieCompactSubmodule V → V ≤ M → ∀ e : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ),
    (∀ φ ∈ M, e φ ∈ M) → (∀ D : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ), (∀ φ ∈ M, D φ ∈ M ∧ ∀ c ∈ CompactSubgroupAwayFrom₂ (n := n) u,
      D (rt c φ) = rt c (D φ)) → ∀ φ ∈ M, e (D φ) = D (e φ)) →
    (∀ ψ ∈ M, ψ ∈ LocalTypeFunctions (𝔞 u) (PlaceCompactSubgroup u) → e ψ ∈ V) → ∀ φ ∈ M, e φ ∈ V
  rel : ∀ u : Place K, (u.isLeft ∨ ∃ v ∈ S, u = .inr v) → ∃ Fg : Finset (GK K n), (∀ p ∈ Fg, p ∈ PlaceCompactSubgroup (n := n) u) ∧
    ∃ cg : GK K n → GK K n → ℂ, ∀ f ∈ LocalTypeFunctions (𝔞 u) (PlaceCompactSubgroup u), ∀ g, ∀ k ∈ PlaceCompactSubgroup (n := n) u, f (g * k) = ∑ p ∈ Fg, cg k p * f (g * p)
  good : ∀ v ∉ S, ∀ f, f ∈ LocalTypeFunctions (𝔞 (.inr v)) (PlaceCompactSubgroup (.inr v)) → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) f = f
  good' : ∀ v ∉ S, ∀ f, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) f = f) → f ∈ LocalTypeFunctions (𝔞 (.inr v)) (PlaceCompactSubgroup (.inr v))
theorem step_of (hG : Grp) (hF : SmoothKFiniteClosure₂) (hP : PlaceStructureHolds) (hPr : Proj) {M : Submodule ℂ (GK K n → ℂ)}
    {𝔞 : Place K → Set (GK K n →₀ ℂ)} {S : Finset (Pl K)} (hfa : Facts M 𝔞 S)
    (hI : ∀ φ ∈ M, Fin' φ ∧ ∀ k ∈ StandardMaximalCompactAdelic K n, rt k φ ∈ M) {V : Submodule ℂ (GK K n → ℂ)} (hV : IsAdelicLieCompactSubmodule V) (hVM : V ≤ M) :
    ∀ f ∈ (M : Set (GK K n → ℂ)), ∀ u, f ∉ LocalTypeFunctions (𝔞 u) (PlaceCompactSubgroup u) → (∀ φ ∈ (M : Set (GK K n → ℂ)), φ ∈ LocalTypeFunctions (𝔞 u) (PlaceCompactSubgroup u) →
      (∀ u', f ∈ LocalTypeFunctions (𝔞 u') (PlaceCompactSubgroup u') → φ ∈ LocalTypeFunctions (𝔞 u') (PlaceCompactSubgroup u')) → φ ∈ (V : Set (GK K n → ℂ))) → f ∈ (V : Set _) := by
  intro f hf u hu ih
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := proj_u hG hF hP hPr hI u hf
  rw [← h1]
  refine hfa.gen u V hV hVM e h2 h3 (fun ψ hψ hT => ih (e ψ) (h2 ψ hψ) (h5 (𝔞 u) (hfa.supp u) ψ hψ hT)
    fun u' hu' => ?_) f hf
  by_cases e' : u = u'
  · subst e'; exact h5 (𝔞 u) (hfa.supp u) ψ hψ hT
  · exact h4 (𝔞 u') u' e' (hfa.supp u') hu' ψ hψ
theorem fin_of {M : Submodule ℂ (GK K n → ℂ)} {𝔞 : Place K → Set (GK K n →₀ ℂ)} {S : Finset (Pl K)}
    (hfa : Facts M 𝔞 S) (hMfin : ∀ φ ∈ M, Fin' φ) :
    ∀ f ∈ (M : Set (GK K n → ℂ)), {u | f ∉ LocalTypeFunctions (𝔞 u) (PlaceCompactSubgroup u)}.Finite := by
  intro f hf
  have h1 : {v : Pl K | ¬ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) f = f}.Finite :=
    Filter.eventually_cofinite.1 (ev_inv (hMfin f hf))
  refine (((Set.finite_univ (α := RP K ⊕ CP K)).image Sum.inl).union
    ((S.finite_toSet.union h1).image Sum.inr)).subset ?_
  rintro ((w | w) | v) hu
  · exact Or.inl ⟨_, trivial, rfl⟩
  · exact Or.inl ⟨_, trivial, rfl⟩
  · refine Or.inr ⟨v, ?_, rfl⟩
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · exact Or.inr fun hinv => hu (hfa.good' v hv f hinv)
end InducedModule.TypeSpaceFiniteDim
