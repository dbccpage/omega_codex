import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.FunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CharacterLemmas
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.DeepCharacters GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerExponentBound

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def AvV (l : Finset (Pl k)) (n : ℕ) (M : (Ad k)ˣ) : Set (G k n) := {y | ∀ u ∈ l, gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)}
def SeveralPlaceTestFunctions (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ :=
  fun u => if u ∈ V then Ψ u else if u ∈ T then DetCharacterTestFunction χ u (pv u N.val) else IK u (pv u M.val)
structure UnitaryTwistSeveralPlaces (V T : Finset (Pl k)) (M N : (Ad k)ˣ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (n : ℕ) (χ : (Ad k)ˣ →* ℂ) (e ζ : Pl k → ℂ) : Prop where
  ch : IsChar χ
  dj : Disjoint V T ∧ T.Nonempty
  atv : ∀ u ∈ V, IsUnramifiedWithValueAt χ u (ζ u)
  tr : IsTrivialAtInfinityAndOn₂ ∅ χ
  un : ∀ u ∉ V ∪ T, IsUnramifiedWithValueAt χ u (e u)
  lv : ∀ l ∈ T, ‖pv l N.val‖ ≤ ‖pv l M.val‖ ∧ ‖pv l M.val‖ ≤ 1
  ts : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n
  sup : ∀ l ∈ T, ∃ a : (l.adicCompletion k)ˣ, ∀ y : Mx n (l.adicCompletion k), LocalMatrixFourierTransform₂ l (μ l) (DetCharacterTestFunction χ l (pv l N.val)) y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ i j, y i j = a.val * κ.val i j
end

def ExistsSimpleVectorAtPlaces : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (V : Finset (Pl k)) (f : Form k) φ₀ M, InCuspidalClass f φ₀ → Lev Set.univ M φ₀ → (∀ u ∈ V, ‖pv u M.val‖ < 1) →
  ∃ φ ∈ spn V φ₀, φ ≠ 0 ∧ Lev Set.univ M φ ∧ ∀ u ∈ V, IsSimpleVector u M φ
def ZetaIntegralSeveralPlaces : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (V : Finset (Pl k)) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (f : Form k) φ M, (∀ u, (μ u).IsAddHaarMeasure) → InCuspidalClass f φ → (∀ u ∈ V, ‖pv u M.val‖ < 1) → (∀ u ∈ V, IsSimpleVector u M φ) →
  ∃ c : ℂ, c ≠ 0 ∧ ∀ (χ : (Ad k)ˣ →* ℂ) (ζ : Pl k → ℂ) (Γ : G k f.n → ℂ) (w : ℂ), IsChar χ → (∀ u ∈ V, IsUnramifiedWithValueAt χ u (ζ u)) → Measurable Γ → (∀ u ∈ V, ∀ y x, Γ (y * finitePlaceEmbedding u x) = Γ y) → (f.n : ℝ) ≤ w.re →
  ∀ Ψ : ∀ u : Pl k, Mx f.n (u.adicCompletion k) → ℂ, (∀ u ∈ V, Ψ u ∈ TsF (u.adicCompletion k) f.n ∧ IsCongruenceBiInvariant u (pv u M.val) (Ψ u)) →
  (∀ l ⊆ V, Integrable (fun y : G k f.n => (∏ u ∈ V \ l, Ψ u (gv u y).val) * (AvV l f.n M).indicator (fun _ => (1 : ℂ)) y * Γ y * exp (w.re * lnd y)) Measure.haar) →
  ∫ y, (∏ u ∈ V, Ψ u (gv u y).val) * Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar =
    c * (∏ u ∈ V, ∑' e : ℤ, ζ u ^ e * qe u f.n (w - (f.n - 1) / 2) e * tc u (μ u) (Ψ u) φ e) * ∫ y in AvV V f.n M, Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
def GodementJacquetIntegralEulerProduct : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) V T M N χ e ζ (g : Sys k) (φ : G k n → ℂ) (ε : ℝ) b, 0 < n → UnitaryTwistSeveralPlaces V T M N μ n χ e ζ → Vec (V ∪ T) M g φ → (∀ u ∈ V, ‖pv u M.val‖ < 1) → Bump (k := k) (n := n) ε b →
  ∃ κ : ℝ, 0 < κ ∧ ∀ s w L : ℂ, (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → HasProd (fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L →
    ∫ y in AvV V n M, AdelicProductTestFunction (V ∪ T) (SeveralPlaceTestFunctions V T M N χ fun _ _ => 1) (fun x => (b x : ℂ)) (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar = κ * L * A0 M (fun x => (b x : ℂ)) φ w
def GodementJacquetDualIntegralAtPlaces : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) V T M N χ e ζ (g : Sys k) (φ : G k n → ℂ) (b' : (Fin (n * n) → EE k) → ℂ) (d : (Ad k)ˣ) (r : Pl k → ℂ), 0 < n → (∀ u, (μ u).IsAddHaarMeasure) → UnitaryTwistSeveralPlaces V T M N μ n χ e ζ →
  Vec (V ∪ T) M g φ → (∀ u ∈ V, ‖pv u M.val‖ < 1) → Continuous b' → (∀ N' : ℕ, ∃ C, ∀ u, ‖b' u‖ * (1 + ‖u‖) ^ N' ≤ C) → pinf d.val = 1 → (∀ u ∈ V ∪ T, pv u d.val = 1) →
  ∃ c b₁ : ℂ, ∀ s w L' : ℂ, (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → HasProd (fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' →
    ∫ y : G k n, AdelicProductTestFunction (V ∪ T) (fun u => if u ∈ V then fun x => r u * IK u (pv u M.val) x else LocalMatrixFourierTransform₂ u (μ u) (SeveralPlaceTestFunctions V T M N χ (fun _ _ => 0) u)) b' (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
      = c * exp (b₁ * s) * LocalZetaFunction.B0 ∅ M μ b' φ w * L'
def GodementJacquetContinuationAtPlaces : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (V : Finset (Pl k)) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (f : Form k) φ (M : (Ad k)ˣ) (c : Pl k → ℤ → ℂ) (P Q : Pl k → ℂ[X]), (∀ u, (μ u).IsAddHaarMeasure) → InCuspidalClass f φ → IsModulus₂ Set.univ M → Lev Set.univ M φ → (∀ u ∈ V, ‖pv u M.val‖ < 1) →
  (∀ u ∈ V, IsSimpleVector u M φ) → (∀ u ∈ V, HasScalarZetaCoefficients u (μ u) f (c u)) → (∀ u ∈ V, Rep u f.n (c u) (P u) (Q u)) → ∃ A B : ℂ → ℂ, ∀ T N χ e ζ (g : Sys k), UnitaryTwistSeveralPlaces V T M N μ f.n χ e ζ → Vec (V ∪ T) M g φ → ∃ (Z : ℂ → ℂ) (c' b₁ : ℂ) (σ : ℝ), Differentiable ℂ Z ∧ Z ≠ 0 ∧ c' ≠ 0 ∧
    ∀ s : ℂ, σ < s.re → ∀ L L' : ℂ, HasProd (fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L → HasProd (fun u : {u // u ∉ V ∪ T} => (eulerFactorPolynomial ((g u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' →
      (∏ u ∈ V, (Q u).eval (ζ u * qs u s)) * Z s = (∏ u ∈ V, (P u).eval (ζ u * qs u s)) * A s * L ∧ Z (1 - s) = c' * exp (b₁ * s) * B s * L'
def GodementJacquetDirichletTwist : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (p M : ℕ) (V T : Finset (Pl k)) (fd : Pl k → ℕ) (f : Form k) (β : Sys k) (o : Pl k → ℂ → ℤ), OvP p V fd → DeepCharacters.IsPlacesOverModulus M T → p.Coprime M → Par f (V ∪ T) β → (∀ u ∈ V, HasRationalZetaIntegral u f (o u)) →
  ∃ (P Q : Pl k → ℂ[X]) (A B : ℂ → ℂ) (j₀ : ℕ), (∀ u ∈ V, P u ≠ 0 ∧ Q u ≠ 0 ∧ ∀ z ≠ 0, o u z = ((Q u).rootMultiplicity z⁻¹ : ℤ) - (P u).rootMultiplicity z⁻¹) ∧
    ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (M ^ (2 * j)), Dch M j χ → ∃ (Z : ℂ → ℂ) (c b : ℂ) (σ : ℝ), Differentiable ℂ Z ∧ Z ≠ 0 ∧ c ≠ 0 ∧ ∀ s : ℂ, σ < s.re → ∃ L L' : ℂ, LR (V ∪ T) β (DeepCharacters.dc χ) s L ∧ LR (V ∪ T) (iv β) (fun u => (DeepCharacters.dc χ u)⁻¹) s L' ∧
      (∏ u ∈ V, (Q u).eval (DeepCharacters.dc χ u * qs u s)) * Z s = (∏ u ∈ V, (P u).eval (DeepCharacters.dc χ u * qs u s)) * A s * L ∧ Z (1 - s) = c * exp (b * s) * B s * L'
def RootMultiplicityCompMonomial : Prop := ∀ (P : ℂ[X]) (lam y : ℂ) (f : ℕ), P ≠ 0 → lam ≠ 0 → y ≠ 0 → 0 < f → P.comp (C lam * X ^ f) ≠ 0 ∧ (P.comp (C lam * X ^ f)).rootMultiplicity y = P.rootMultiplicity (lam * y ^ f)

end GeneralLinearForms.GammaMultiplicativity
