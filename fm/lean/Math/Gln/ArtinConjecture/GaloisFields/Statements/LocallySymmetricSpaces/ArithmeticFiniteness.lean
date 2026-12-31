import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.PoincareDuality
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ArithmeticCohomologyFiniteness
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinSoluble.Z.K (cob)
def Gam {K : Type} [Field K] [NumberField K] {N : ℕ} (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (a : FiniteAdelicGeneralLinear₂ K N) : Subgroup (GL (Fin N) K) :=
  U.comap ((MulAut.conj a⁻¹).toMonoidHom.comp (iK K N))
def ArithFin : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ)
  (eq : X.δ ≃ (E → 𝒱.d)), Match X e Φ 𝒱 k X.U eq → X.Std → ∀ a : FiniteAdelicGeneralLinear₂ K N,
  ∃ T : Finset (List (Gam X.U a)), ∀ c : List (Gam X.U a) → (E → 𝒱.d) → ℂ, c [] = 0 →
    (∀ (γ : Gam X.U a) t, c (t.map (γ * ·)) ᵥ* ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k γ = c t) → cob c = 0 →
    (∀ t, t.length ≠ X.q + 1 → c t = 0) → (∀ t ∈ T, c t = 0) →
    ∃ β₀ : List (Gam X.U a) → (E → 𝒱.d) → ℂ, β₀ [] = 0 ∧
      (∀ (γ : Gam X.U a) t, β₀ (t.map (γ * ·)) ᵥ* ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k γ = β₀ t) ∧ c = cob β₀
def ArithJ : Prop := ArithFin → ArtinGalois.PoincareDualCycles.FinDimH
end ArtinGalois.ArithmeticCohomologyFiniteness
