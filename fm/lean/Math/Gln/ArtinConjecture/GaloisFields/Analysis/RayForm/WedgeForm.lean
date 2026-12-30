import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaDerivativeDecay
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.ThetaKernelLeibniz

def omW {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (φ : Setup.Test (K := K) (N := N))
    (η : X.ValuedDifferentialForm X.q) (a a' : FiniteAdelicGeneralLinear₂ K N) (p : X.H × X.H) (W : X.ι ⊕ Fin X.q → X.H × X.H) : X.δ → ℂ :=
  (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ • ∑' l : GL (Fin N) K,
    (φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u p.1 p.2 l σ * l.val.map σ.1).trace)) •
    ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q),
      (((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι => X.du p.1 p.2 l (W (τ (.inl i))) j.1 j.2.1 j.2.2).det) •
        X.Q p.1 p.2 l *ᵥ η p.2 a' fun i => (W (τ (.inr i))).2

theorem omI_eq {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (φ : Setup.Test (K := K) (N := N))
    (η : X.ValuedDifferentialForm X.q) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (z : X.Z) :
    omI X φ η x a v z = omW X φ η a z.2.out (x, z.1) (Sum.elim (fun i => (0, X.e i)) (fun i => (v i, 0))) := rfl

def ThCl : Prop := AllJ fun J _ _ α => ∀ H ∈ Dom J, ∀ (B : J → J → J → ℂ) (C : J → J → ℂ),
  fderiv ℂ (fun G => theta α G B) H C = ∑ j, fderiv ℂ (fun G => theta α G (Function.update B j C)) H (B j)
def ThetaClosedOfConvergence : Prop := T1a → ThCl

def ThetaKernelSmooth : Prop := ArtinGalois.OmegaClosedThetaDecay.ThD → T1a → PullbackHasSum → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) φ, X.IsTest φ →
  ∀ a a' : FiniteAdelicGeneralLinear₂ K N, ∃ T : X.H × X.H → (X.H × X.H) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] (X.δ → X.δ → ℂ),
    ContDiffOn ℝ ∞ T (X.cone ×ˢ X.cone) ∧ ∀ p ∈ X.cone ×ˢ X.cone, ∀ W : X.ι → X.H × X.H,
      HasSum (fun l : GL (Fin N) K => (φ (a⁻¹ * iK K N l * a').val *
        cexp (-∑ σ : X.Φ, (X.u p.1 p.2 l σ * l.val.map σ.1).trace) *
        (Matrix.of fun i j : X.ι => X.du p.1 p.2 l (W i) j.1 j.2.1 j.2.2).det) • fun b b' => X.Q p.1 p.2 l b b')
        (T p fun i => W ((Fintype.equivFin X.ι).symm i))

def KerCl : Prop := ThCl → ArtinGalois.OmegaClosedThetaDecay.ThD → T1a → PullbackHasSum → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) φ,
  X.IsTest φ → ∀ a a' : FiniteAdelicGeneralLinear₂ K N, ∀ T : X.H × X.H → (X.H × X.H) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] (X.δ → X.δ → ℂ),
    ContDiffOn ℝ ∞ T (X.cone ×ˢ X.cone) → (∀ p ∈ X.cone ×ˢ X.cone, ∀ W : X.ι → X.H × X.H,
      HasSum (fun l : GL (Fin N) K => (φ (a⁻¹ * iK K N l * a').val *
        cexp (-∑ σ : X.Φ, (X.u p.1 p.2 l σ * l.val.map σ.1).trace) *
        (Matrix.of fun i j : X.ι => X.du p.1 p.2 l (W i) j.1 j.2.1 j.2.2).det) • fun b b' => X.Q p.1 p.2 l b b')
        (T p fun i => W ((Fintype.equivFin X.ι).symm i))) →
    ∀ p ∈ X.cone ×ˢ X.cone, extDeriv T p = 0

def WedgeCl : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (δ : Type) [Fintype δ] [DecidableEq δ] (d q : ℕ) (U : Set E), IsOpen U →
  ∀ (T : E → E [⋀^Fin d]→L[ℝ] (δ → δ → ℂ)) (η : E → E [⋀^Fin q]→L[ℝ] (δ → ℂ)),
    ContDiffOn ℝ ∞ T U → ContDiffOn ℝ ∞ η U → (∀ p ∈ U, extDeriv T p = 0) → (∀ p ∈ U, extDeriv η p = 0) →
    ∃ Ω : E → E [⋀^Fin (d + q)]→L[ℝ] (δ → ℂ), ContDiffOn ℝ ∞ Ω U ∧ (∀ p ∈ U, extDeriv Ω p = 0) ∧
      ∀ p (W : Fin d ⊕ Fin q → E), Ω p (fun i => W (finSumFinEquiv.symm i)) =
        ∑ τ : Equiv.Perm (Fin d ⊕ Fin q), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
          fun b => ∑ b', T p (fun i => W (τ (.inl i))) b b' * η p (fun i => W (τ (.inr i))) b'

def OmegaRayDecay : Prop := ArtinGalois.OmegaClosedThetaDecay.ThD → T1a → PullbackHasSum → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) φ
  (η : X.ValuedDifferentialForm X.q), X.Closed false η → X.IsTest φ → ∀ a a' : FiniteAdelicGeneralLinear₂ K N, ∀ x ∈ X.cone, ∀ C ⊆ X.cone, IsCompact C →
  ∀ M : ℕ, ∃ c : ℝ, ∀ x' ∈ C, ∀ r : ℝ, 0 < r → ∀ (W : X.ι ⊕ Fin X.q → X.H × X.H) (y : X.H),
    ‖omW X φ η a a' (x, r • x') W‖ ≤ c * min r r⁻¹ ^ M * ∏ s, ‖W s‖ ∧
    ‖fderiv ℝ (fun y' => omW X φ η a a' (x, y') W) (r • x') y‖ ≤ c * min r r⁻¹ ^ M * (∏ s, ‖W s‖) * ‖y‖

def OmegaRationalInvariance : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) φ (η : X.ValuedDifferentialForm X.q),
  X.Closed false η → X.IsTest φ → ∀ a a' : FiniteAdelicGeneralLinear₂ K N, ∀ p ∈ X.cone ×ˢ X.cone, ∀ W : X.ι ⊕ Fin X.q → X.H × X.H,
    (∀ g : GL (Fin N) K, omW X φ η a (iK K N g * a') (p.1, X.act g p.2) (fun s => ((W s).1, X.act g (W s).2)) =
      omW X φ η a a' p W) ∧ ∀ u ∈ X.U, omW X φ η a (a' * u) p W = omW X φ η a a' p W

def OmegaLeibnizOfKernel : Prop := ThetaKernelSmooth → KerCl → ThetaClosedOfConvergence → WedgeCl → OmegaRayDecay → OmegaRationalInvariance → ArtinGalois.OmegaClosedThetaDecay.OmegaLeibnizOfThetaDecay

end ArtinGalois.ThetaKernelLeibniz
