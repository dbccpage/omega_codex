import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetDefs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity

def SchwartzBruhatProductFourier : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (ε : ℝ) b, Bump (k := k) (n := n) ε b → ∃ b' : (Fin (n * n) → EE k) → ℂ, Continuous b' ∧ (∀ N : ℕ, ∃ C, ∀ u, ‖b' u‖ * (1 + ‖u‖) ^ N ≤ C) ∧
  ∀ (D : (Ad k)ˣ) (P : Finset (Pl k)) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)), IsDif D → (∀ u, (μ u).IsAddHaarMeasure) → ∃ (c : ℝ) (d : (Ad k)ˣ), 0 < c ∧ pinf d.val = 1 ∧ (∀ u ∈ P, pv u d.val = 1) ∧
    (∀ u ∉ P, ‖pv u d.val‖ = ‖pv u D.val‖) ∧ ∀ Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ, (∀ u ∈ P, Ψ u ∈ TsF (u.adicCompletion k) n) → Continuous (AdelicProductTestFunction P Ψ fun x => (b x : ℂ)) ∧ HasCompactSupport (AdelicProductTestFunction P Ψ fun x => (b x : ℂ)) ∧
      ∀ y, ft (AdelicProductTestFunction P Ψ fun x => (b x : ℂ)) y = c * AdelicProductTestFunction P (fun u => LocalMatrixFourierTransform₂ u (μ u) (Ψ u)) b' fun i => (d⁻¹).val * y i
def SchwartzBruhatProductMajorant : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ), (∀ u ∈ P, Ψ u ∈ TsF (u.adicCompletion k) n) →
  (∀ N : ℕ, ∃ C, ∀ u, ‖b u‖ * (1 + ‖u‖) ^ N ≤ C) → ∀ N : ℕ, ∃ (C : ℝ) (c : (Ad k)ˣ), ∀ x, ‖AdelicProductTestFunction P Ψ b x‖ ≤ C * ∏ i, gz N c (x i)
def RamifiedGaussSumTransform : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (χ : (Ad k)ˣ →* ℂ) (ρ : ℝ) (t : v.adicCompletion k), 0 < n → Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ → (∃ x : (v.adicCompletion k)ˣ, ‖x.val‖ = 1 ∧ cu χ v x ≠ 1) → t ≠ 0 →
  (∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ v x = 1) → (DetCharacterTestFunction χ v 1 : Mx n _ → ℂ) ∈ TsF (v.adicCompletion k) n ∧
  (∀ κ ∈ KO v n, ∀ y, LocalMatrixFourierTransform₂ v μ (DetCharacterTestFunction χ v 1) (of.symm (κ.val * of y)) = cu χ v (GeneralLinearGroup.det κ) * LocalMatrixFourierTransform₂ v μ (DetCharacterTestFunction χ v 1) y) ∧
  ∃ z : (v.adicCompletion k)ˣ, ∀ y : Mx n (v.adicCompletion k), LocalMatrixFourierTransform₂ v μ (DetCharacterTestFunction χ v 1) y ≠ 0 → ∃ κ ∈ KO v n, ∀ a b, y a b = z.val * κ.val a b
def ZetaIntegralEulerProduct : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (P : Finset (Pl k)) M' (g : Sys k) (F : G k n → ℂ) χ (e : Pl k → ℂ) (H₀ : G k n → ℂ) (s w L : ℂ), IsMatrixCoefficient P M' g F → IsChar χ →
  (∀ u ∉ P, IsUnramifiedWithValueAt χ u (e u) ∧ (g u).card = n ∧ (g u).prod ≠ 0 ∧ ∀ z ∈ g u, ‖z‖ ≤ q u) → (∀ u ∉ P, ∀ x y, H₀ (finitePlaceEmbedding u x * y) = H₀ y) → 1 < s.re → w = s + (n - 1) / 2 →
  Integrable (fun y => if ∀ u ∉ P, MatrixZetaIntegrals.Inv (gv u y) then H₀ y * (F y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) else 0) Measure.haar → HasProd (fun u : {u // u ∉ P} => (eulerFactorPolynomial (g u) (e u * qs u.1 s))⁻¹) L →
  ∫ y, (if ∀ u ∉ P, MatrixZetaIntegrals.Inv (gv u y) then H₀ y * (F y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) else 0) ∂Measure.haar = L * ∫ y in IntegralAwayFrom P, H₀ y * (F y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
def MatrixCoefficientConjugate : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) S M (g : Sys k) (F : G k n → ℂ), IsMatrixCoefficient S M g F → IsMatrixCoefficient S M (fun u => (g u).map conj) fun y => conj (F y)
def St_unit : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) S M (g : Sys k) (φ : G k n → ℂ), 0 < n → Vec S M g φ → ∀ u ∉ S, (g u).map conj = (g u).map (·⁻¹)
def ClassNonemptyWithParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (S : Finset (Pl k)) (β : Sys k), Par f S β → ∃ φ M, InCuspidalClass f φ ∧ IsModulus₂ S M ∧ (∀ u ∈ S, ‖pv u M.val‖ < 1) ∧ Lev Set.univ M φ ∧ ∀ u ∉ S, Sat u φ (β u)
def LevelSatakePreservedOffSet : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (S : Finset (Pl k)) M (β : Sys k) (φ φ' : G k n → ℂ), v ∈ S → Lev Set.univ M φ → (∀ u ∉ S, Sat u φ (β u)) → φ' ∈ LevelPartOfTranslateSpan v M φ →
  Lev Set.univ M φ' ∧ ∀ u ∉ S, Sat u φ' (β u)

end GeneralLinearForms.LocalZetaFunction
