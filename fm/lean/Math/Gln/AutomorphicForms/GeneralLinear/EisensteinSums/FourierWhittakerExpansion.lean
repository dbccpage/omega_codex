import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MirabolicFourierCoefficients
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.ThreeLinesBanachRepresentations

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

section
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
def aZ (a b : Sys k) (z : ℂ) : Sys k := fun u => a u + (b u).map (· * (q u : ℂ) ^ z)
def cS (S : Finset (Pl k)) (g : G k n) : G k n := if h : ∃ y : G k n, glInfiniteComponent y = 1 ∧ ∀ v, gv v y = if v ∈ S then gv v g else 1 then h.choose else 1
def cO (S : Finset (Pl k)) (g : G k n) : G k n := if h : ∃ y : G k n, glInfiniteComponent y = 1 ∧ ∀ v, gv v y = if v ∈ S then 1 else gv v g then h.choose else 1
def IsTrivialAtInfinityAndOn (S : Finset (Pl k)) (x : G k n) : Prop := glInfiniteComponent x = 1 ∧ ∀ v ∈ S, gv v x = 1
def Dom (x : G k n) : Prop := ∃ (y : G k n) (t : Fin n → (Ad k)ˣ) (κ : G k n), Uni y ∧ glInfiniteComponent κ = 1 ∧ (∀ v, gv v κ ∈ KO v n) ∧ (∀ i, pinf (t i).val = 1) ∧ x = y * dg t * κ ∧
  ∀ i : Fin n, i.val + 1 < n → IsIntegralAdele₂ (rt t i).val
def cvE (ν : Measure (GL (Fin n) (EE k))) (κ : GL (Fin n) (EE k) → ℂ) (F : G k n → ℂ) (g : G k n) : ℂ := ∫ x, F (g * jE x) * κ x ∂ν
def KDf (r : ℕ) (ν : Measure (GL (Fin n) (EE k))) (κ : GL (Fin n) (EE k) → ℂ) : Prop := Measurable κ ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ y : GL (Fin n) (EE k), ‖y.val - 1‖ ≤ 1 / 2 →
  ∫⁻ x, ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x)‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν ≤ ENNReal.ofReal (C * ‖y.val - 1‖ ^ N)
def aS (c : k) (U : Set (G k (m + 1))) (h : G k m) : ℂ :=
  if e : ∃ b, ∃ η ∈ U, Uni b ∧ up m.le_succ h = b * η then psi (algebraMap k _ c * sup 0 e.choose) else 0
end

def PieriSolutionUniversalPolynomial : Prop := ∀ (n : ℕ) (μ : Fin n → ℤ), ∃ P : MvPolynomial (Fin (n + 1)) ℂ, ∀ (a : Multiset ℂ) (s : (Fin n → ℤ) → ℂ), Pieri a s →
  s μ = s 0 * MvPolynomial.eval (fun j : Fin (n + 1) => if j.val < n then a.esymm (j.val + 1) else a.prod⁻¹) P
def FourierCoefficientKeepsSatake : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (Φ : G k n → ℂ) p v a, Continuous Φ → Sat v Φ a → Sat v (co c p Φ) a
def WhittakerFactorisationAtPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (D : (Ad k)ˣ) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (a : Multiset ℂ), IsDif D →
  Unif v ϖ → a.prod ≠ 0 → ∃ s : (Fin n → ℤ) → ℂ, ∀ (φ : G k n → ℂ) (S : Set (Pl k)) t g, Continuous φ → IsInvariantRationalUnipotentFromRow n φ → Sat v φ a → v ∉ S → Base c D S t →
    gv v g ∈ KO v n → (co c 0 φ (dg t * g) ≠ 0 → Pieri a s ∧ s 0 = 1) ∧
    ∀ l, co c 0 φ (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * co c 0 φ (dg t * g)
def St_sh : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k), IsUnramifiedCharacterOff c S → (∀ u ∉ S, (a u + b u).card = n ∧ (0 : ℂ) ∉ a u ∧ (0 : ℂ) ∉ b u) → ∃ Sh : ℂ → G k n → ℂ,
  (∀ x, Differentiable ℂ (fun z => Sh z x) ∧ ∀ R : ℝ, ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖Sh z x‖ ≤ B) ∧ (∀ z, Sh z 1 = 1) ∧ (∀ z x, IsTrivialAtInfinityAndOn S x → Sh z x ≠ 0 → Dom x) ∧
  ∀ (z : ℂ) (Φ : G k n → ℂ), Continuous Φ → IsInvariantRationalUnipotentFromRow n Φ → (∀ u ∉ S, Sat u Φ (aZ a b z u)) → ∀ y x, (∀ u ∉ S, gv u y = 1) → IsTrivialAtInfinityAndOn S x → co c 0 Φ (y * x) = co c 0 Φ y * Sh z x
def St_fin : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (C : ℝ) (M : (Ad k)ˣ) (y : G k (m + 1)), {γ : RationalUnipotentCosets k m | ∃ (u : G k (m + 1)) (t : Fin (m + 1) → (Ad k)ˣ) (o : G k (m + 1)), Uni u ∧ o ∈ BoundedEntriesSet₂ C ∧
  (∀ i, IsIntegralAdele₂ (M.val * (rt t i).val) ∧ ‖pinf (rt t i).val‖ ≤ C) ∧ up m.le_succ (rat γ.out) * y = u * dg t * o}.Finite
def ArchimedeanKernelConvolution : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n r : ℕ) (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] κ, 0 < n → KDf r ν κ → ∃ K₀ K₁ : ℝ, ∀ (F : G k n → ℂ) (C : ℝ), Continuous F → (∀ g, ‖F g‖ ≤ C * hh g ^ r) →
  Continuous (cvE ν κ F) ∧ (∀ g, ‖cvE ν κ F g‖ ≤ K₀ * C * hh g ^ r) ∧ (∀ g y, ‖y.val - 1‖ ≤ 1 / 2 → ‖cvE ν κ F (g * jE y) - cvE ν κ F g‖ ≤ K₁ * C * hh g ^ r * ‖y.val - 1‖) ∧
  (∀ j, IsInvariantRationalUnipotentFromRow j F → IsInvariantRationalUnipotentFromRow j (cvE ν κ F)) ∧ (∀ M, Lev Set.univ M F → Lev Set.univ M (cvE ν κ F)) ∧ (∀ v a, Sat v F a → Sat v (cvE ν κ F) a) ∧
  (∀ (t : (Ad k)ˣ) (w : ℂ), (∀ g, F (blockScalarDiagonal n t * g) = w * F g) → ∀ g, cvE ν κ F (blockScalarDiagonal n t * g) = w * cvE ν κ F g) ∧ ∀ (c : k) p g, co c p (cvE ν κ F) g = ∫ x, co c p F (g * jE x) * κ x ∂ν
def MirabolicFourierWhittakerExpansion : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (Y : Set (G k (m + 1))) (Φ : G k (m + 1) → ℂ), c ≠ 0 →
  (∀ y g, IsUnipotentFromRow m y → g ∈ Y → y * g ∈ Y) → Continuous Φ → IsInvariantRationalUnipotentFromRow m Φ → ColumnMeansVanishOn c Y Φ → ∀ g ∈ Y, Summable (fun γ : RationalUnipotentCosets k m => ‖co c 0 Φ (up m.le_succ (rat γ.out) * g)‖) →
    Φ g = ∑' γ : RationalUnipotentCosets k m, co c 0 Φ (up m.le_succ (rat γ.out) * g)

end GeneralLinearForms.EisensteinSums
