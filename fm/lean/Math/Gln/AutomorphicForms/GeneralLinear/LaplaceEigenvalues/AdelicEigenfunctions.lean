import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.CasimirOperator
import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliEigenvalue
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliOperator
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.SelfDualMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.LaplaceEigenvalues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

section
variable {n : ℕ}
def ep : GL (Fin n) ℝ := ⟨diagonal fun a => if a.val = 0 then -1 else 1, diagonal fun a => if a.val = 0 then -1 else 1,
  by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext a; split_ifs <;> simp, by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext a; split_ifs <;> simp⟩
def sy (ψ : GL (Fin n) ℝ → ℂ) (x : GL (Fin n) ℝ) : ℂ := pl ψ x + pl ψ (x * ep)
structure Psi (N : ℕ) (ψ : GL (Fin n) ℝ → ℂ) : Prop where
  inv : ∀ σ, GaR Set.univ N σ → ∀ g, ψ (integralToRealGL σ * g) = ψ g
  bdd : ∃ C, ∀ g, ‖ψ g‖ ≤ C
  rot : IsSpecialOrthogonalInvariant (MonoidHom.id _) ψ
  sc : ∀ (g o : GL (Fin n) ℝ) (t : ℝ), 0 < t → o.val = t • 1 → ψ (g * o) = ψ g
  cu : CuR N ψ
  ne : ∃ x : GL (Fin n) ℝ, 0 < x.val.det ∧ ψ x ≠ 0
structure IsSphericalBoundedCuspidal (j : GL (Fin n) ℝ →* G ℚ n) [AdeleTopologyProperties ℚ] (M : (Ad ℚ)ˣ) (Φ : G ℚ n → ℂ) : Prop where
  cont : Continuous Φ
  bdd : ∃ B, ∀ g, ‖Φ g‖ ≤ B
  cu : IsCuspidalFunction₂ Φ
  zi : IsPositiveScalarInvariant Φ
  lev : Lev Set.univ M Φ
  rot : IsSpecialOrthogonalInvariant j Φ
def CjN (M : (Ad ℚ)ˣ) (y : G ℚ n) (N : ℕ) : Prop := ∀ κ : G ℚ n, glInfiniteComponent κ = 1 → (∀ v, gv v κ ∈ KO v n ∧ ∀ a b, ‖((gv v κ).val - 1) a b‖ ≤ ‖(N : v.adicCompletion ℚ)‖) →
  Near Set.univ 0 M (y⁻¹ * κ * y)
end

def PositiveDetRestrictionEigenvalue : Prop := ∀ (n : ℕ) (φ : GL (Fin n) ℝ → ℂ) c, LapAt (MonoidHom.id _) φ c → LapAt (MonoidHom.id _) (pl φ) c
def AdelicExtensionLaplaceEigenvalue : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (R : Set (Fin n)) (N : ℕ) (φ : GL (Fin n) ℝ → ℂ) Φ c, IsAdelicExtensionByZero τ R N φ Φ →
  LapAt (MonoidHom.id _) φ c → LapAt (infinitePlaceEmbedding _ e) Φ c
def CuspidalEigenfunctionAdelicLift : Prop := ∀ [AdeleTopologyProperties ℚ] (n N : ℕ) c (φ : GL (Fin n) ℝ → ℂ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ), LapFn N c φ → ∃ (M : (Ad ℚ)ˣ) (Φ : G ℚ n → ℂ), IsModulus₂ Set.univ M ∧ (∀ v, pv v M.val = N) ∧
  IsSphericalBoundedCuspidal (infinitePlaceEmbedding _ e) M Φ ∧ LapAt (infinitePlaceEmbedding _ e) Φ c ∧ Φ ≠ 0
def SphericalCuspFormFromEigenfunction : Prop := ∀ [AdeleTopologyProperties ℚ] (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) M c (Φ : G ℚ n → ℂ), 0 < n → IsModulus₂ Set.univ M → IsSphericalBoundedCuspidal (infinitePlaceEmbedding _ e) M Φ → LapAt (infinitePlaceEmbedding _ e) Φ c → Φ ≠ 0 →
  ∃ φ : G ℚ n → ℂ, IsCuspForm φ ∧ IsPositiveScalarInvariant φ ∧ Lev Set.univ M φ ∧ (∀ u, ‖pv u M.val‖ = 1 → ∃ a, Sat u φ a) ∧ IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) φ ∧ LapAt (infinitePlaceEmbedding _ e) φ c
def EigenformVectorInfinitesimalCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (i : ι),
  IsSelfDualMeasure μ → Eigen f → ∀ v, InCuspidalClass f v → SmoothAt (jA A i) v → ∃ l, InfAt (jA A i) v l
def RationalEigenformInfinitesimalCharacter : Prop := ∀ [AdeleTopologyProperties ℚ] (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (f : Form ℚ) M, Eigen f → IsModulus₂ Set.univ M → Lev Set.univ M f.φ → SmoothAt (infinitePlaceEmbedding _ e) f.φ → ∃ l, InfAt (infinitePlaceEmbedding _ e) f.φ l
def St_cl : Prop := ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) ℝ →* H) (F : H → ℂ) l c, InfAt j F l → LapAt j F c → F ≠ 0 → c = laplaceEigenvalue n l
def PositiveRealScalarAtInfinity : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (t : ℝˣ), 0 < t.val → ∃ x : ℝ, (blockScalarDiagonal n (zr ℚ x) : G ℚ n) = infinitePlaceEmbedding _ e (blockScalarDiagonal n t)
def CongruenceSubgroupConjugateIntoLevel : Prop := ∀ (n : ℕ) (M : (Ad ℚ)ˣ) (y : G ℚ n), ∃ N : ℕ, N ≠ 0 ∧ CjN M y N
def SymmetrisationIsCuspidal : Prop := ∀ (n N : ℕ) (ψ : GL (Fin n) ℝ → ℂ), 0 < n → Psi N ψ → CuspFn N (sy ψ)
def SymmetrisationInfinitesimalCharacter : Prop := ∀ (n : ℕ) (ψ : GL (Fin n) ℝ → ℂ) l, InfAt (MonoidHom.id _) ψ l → InfAt (MonoidHom.id _) (sy ψ) l
def InvariantFunctionNonzeroAtPositiveDet : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (F : G ℚ n → ℂ), 0 < n → IsInvariantRationalUnipotentFromRow n F → F ≠ 0 → ∃ (y : G ℚ n) (x₀ : GL (Fin n) ℝ), gr τ y = 1 ∧ 0 < x₀.val.det ∧ F (infinitePlaceEmbedding _ e x₀ * y) ≠ 0
def ClassicalFunctionInvariance : Prop := ∀ (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (F : G ℚ n → ℂ) M (y : G ℚ n) N, IsInvariantRationalUnipotentFromRow n F → IsPositiveScalarInvariant F → Lev Set.univ M F → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) F → gr τ y = 1 → CjN M y N →
  (∀ σ, GaR Set.univ N σ → ∀ g, F (infinitePlaceEmbedding _ e (integralToRealGL σ * g) * y) = F (infinitePlaceEmbedding _ e g * y)) ∧ IsSpecialOrthogonalInvariant (MonoidHom.id _) (fun x => F (infinitePlaceEmbedding _ e x * y)) ∧
  (∀ (g o : GL (Fin n) ℝ) (t : ℝ), 0 < t → o.val = t • 1 → F (infinitePlaceEmbedding _ e (g * o) * y) = F (infinitePlaceEmbedding _ e g * y)) ∧ ∀ l, InfAt (infinitePlaceEmbedding _ e) F l → InfAt (MonoidHom.id _) (fun x => F (infinitePlaceEmbedding _ e x * y)) l
def ClassicalFunctionCuspidality : Prop := ∀ [AdeleTopologyProperties ℚ] (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (F : G ℚ n → ℂ) M (y : G ℚ n) N, N ≠ 0 → Continuous F → IsCuspidalFunction₂ F → Lev Set.univ M F → gr τ y = 1 → CjN M y N → CuR N fun x : GL (Fin n) ℝ => F (infinitePlaceEmbedding _ e x * y)
def St_back : Prop := ∀ [AdeleTopologyProperties ℚ] (n : ℕ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (F : G ℚ n → ℂ) M l, 0 < n → IsCuspForm F → IsPositiveScalarInvariant F → Lev Set.univ M F → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) F → InfAt (infinitePlaceEmbedding _ e) F l →
  ∃ (N : ℕ) (φ : GL (Fin n) ℝ → ℂ), MaassFn N l φ

end GeneralLinearForms.LaplaceEigenvalues
