import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.LocalFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.TwistsAndHeckeOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def AdelicProductTestFunction (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (x : Fin (n * n) → Ad k) : ℂ :=
  if ∀ u ∉ P, ∀ i, ‖pv u (x i)‖ ≤ 1 then b (pinf ∘ x) * ∏ u ∈ P, Ψ u (mv u x) else 0
def IK (u : Pl k) (t : u.adicCompletion k) : Mx n (u.adicCompletion k) → ℂ := fun x => if ‖x - of.symm 1‖ ≤ ‖t‖ then 1 else 0
def DetCharacterTestFunction (χ : (Ad k)ˣ →* ℂ) (l : Pl k) (t : l.adicCompletion k) : Mx n (l.adicCompletion k) → ℂ := fun x => if h : IsUnit (of x) then (if h.unit ∈ PrincipalCongruenceSubgroup₉ l n t then (cu χ l (GeneralLinearGroup.det h.unit))⁻¹ else 0) else 0
def PsW (v : Pl k) (T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ :=
  Function.update (fun u => if u ∈ T then DetCharacterTestFunction χ u (pv u N.val) else IK u (pv u M.val)) v Ψ
def AdelicPrincipalCongruenceSet (n : ℕ) (M : (Ad k)ˣ) : Set (G k n) := {y | ∀ u, gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)}
def CongruenceSetAwayFrom (n : ℕ) (S' : Finset (Pl k)) (M : (Ad k)ˣ) : Set (G k n) := {y | ∀ u ∉ S', gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val)}
structure Tw2 (v : Pl k) (S T : Finset (Pl k)) (M N : (Ad k)ˣ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (n : ℕ) (χ : (Ad k)ˣ →* ℂ) (e : Pl k → ℂ) (ζ : ℂ) : Prop where
  ch : IsChar χ
  dj : Disjoint S T ∧ T.Nonempty
  atv : IsUnramifiedWithValueAt χ v ζ
  tr : IsTrivialAtInfinityAndOn₂ (S.erase v) χ
  un : ∀ u ∉ S ∪ T, IsUnramifiedWithValueAt χ u (e u)
  lv : ∀ l ∈ T, ‖pv l N.val‖ ≤ ‖pv l M.val‖ ∧ ‖pv l M.val‖ ≤ 1
  ts : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n
  sup : ∀ l ∈ T, ∃ a : (l.adicCompletion k)ˣ, ∀ y : Mx n (l.adicCompletion k), LocalMatrixFourierTransform₂ l (μ l) (DetCharacterTestFunction χ l (pv l N.val)) y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ i j, y i j = a.val * κ.val i j
variable [AdeleTopologyProperties k]
def A0 (M : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℂ) (φ : G k n → ℂ) (w : ℂ) : ℂ := ∫ y in AdelicPrincipalCongruenceSet n M, b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * TranslatedInnerProduct φ φ y * exp (w * lnd y) ∂Measure.haar
def B0 (S' : Finset (Pl k)) (M : (Ad k)ˣ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (b' : (Fin (n * n) → EE k) → ℂ) (φ : G k n → ℂ) (w : ℂ) : ℂ :=
  ∫ y in CongruenceSetAwayFrom n S' M, (∏ u ∈ S', LocalMatrixFourierTransform₂ u (μ u) (IK u (pv u M.val)) (gv u y).valᵀ) * b' (MatrixZetaIntegrals.vec (glInfiniteComponent y).valᵀ) * conj (TranslatedInnerProduct φ φ y) * exp (w * lnd y) ∂Measure.haar
end

end GeneralLinearForms.LocalZetaFunction
