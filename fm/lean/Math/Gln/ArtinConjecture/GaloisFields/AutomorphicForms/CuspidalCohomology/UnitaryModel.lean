import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.HighestWeightData
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField
open ArithmeticGroupCohomology (GLq)
noncomputable section
namespace ArtinGaloisProofs.c1

theorem uni_model (hW : ArtinGalois.RCt.HighestWeightDataExist) {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ} (wt : (E →+* ℂ) → Fin N → ℤ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GLq E N) V) (h : ArtinGalois.RCt.IsWt wt σ) :
    ∃ (l : ArtinGalois.RCt.WeightWithModels E N) (e : V ≃ₗ[ℂ] (l.δ → ℂ)), l.a = wt ∧
      (∀ i, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), (l.ξ i k)ᴴ * l.ξ i k = 1 ∧ (l.ξ' i k)ᴴ * l.ξ' i k = 1) ∧
      ∀ γ v p, e (σ γ v) p = ∑ q, l.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) p q * e v q := by
  obtain ⟨l0, e0, hl0a, he0⟩ := h
  obtain ⟨-, hH⟩ := hW E N
  obtain ⟨-, l, P, P', hla, hPP, hP'P, hPentagonRelation, huni⟩ := hH l0
  have h1 : Matrix.toLin' P ∘ₗ Matrix.toLin' P' = LinearMap.id := LinearMap.ext fun v => by
    show P *ᵥ (P' *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]
  have h2 : Matrix.toLin' P' ∘ₗ Matrix.toLin' P = LinearMap.id := LinearMap.ext fun v => by
    show P' *ᵥ (P *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hP'P, Matrix.one_mulVec]
  let e1 : (l0.δ → ℂ) ≃ₗ[ℂ] (l.δ → ℂ) := LinearEquiv.ofLinear (Matrix.toLin' P) (Matrix.toLin' P') h1 h2
  let e : V ≃ₗ[ℂ] (l.δ → ℂ) := e0.trans e1
  refine ⟨l, e, hla.trans hl0a, huni, fun γ v => ?_⟩
  have h0 : e0 (σ γ v) = Matrix.of (l0.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) *ᵥ e0 v :=
    funext fun p => he0 γ v p
  have h1 : e (σ γ v) = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) *ᵥ e v := by
    show P *ᵥ e0 (σ γ v) = _ *ᵥ (P *ᵥ e0 v)
    rw [h0, Matrix.mulVec_mulVec, hPentagonRelation, ← Matrix.mulVec_mulVec]
  exact fun p => congrFun h1 p
end ArtinGaloisProofs.c1
