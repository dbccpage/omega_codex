import Gln.AutomorphicForms.GeneralLinear.HighlyRamifiedCharacters.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.MatrixZetaIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters

def vec {R : Type} {n : ℕ} (x : Matrix (Fin n) (Fin n) R) (i : Fin (n * n)) : R := x i.divNat i.modNat
section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def fn (x : Ad k) : Ad k := x - infiniteInclusion (pinf x)
structure TwistingDatum (S : Finset (Pl k)) (N a : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) : Prop where
  ch : IsChar χ
  md : IsModulus₂ S N
  nm : pinf a.val = 1 ∧ ∀ v, ‖pv v (a * N ^ 2).val‖ = 1
  val : ∀ y : (Ad k)ˣ, (∀ v, ‖pv v y.val‖ = 1 ∧ ‖pv v (y.val - 1)‖ ≤ ‖pv v N.val‖) → χ y = psi (fn a.val * (y.val - 1))
def AdelicMatrixTestFunction (N a : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℝ) (x : Fin (n * n) → Ad k) : ℂ :=
  if ∀ i, IsIntegralAdele₂ ((N⁻¹).val * (x i - vec 1 i)) then b (pinf ∘ x) * conj (psi (fn a.val * ((x - vec 1) ⬝ᵥ vec 1))) else 0
def Bump (ε : ℝ) (b : (Fin (n * n) → EE k) → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) b ∧ b (vec 1) = 1 ∧ ∀ x, 0 ≤ b x ∧ (b x ≠ 0 → ‖x - vec 1‖ ≤ ε)
def gzMatrixProd (P : ℕ) (y : G k n) : ℝ := ∏ i, gz P 1 (vec y.val i)
def Inv {v : Pl k} (x : GL (Fin n) (kv v)) : Prop := ∀ a b, ‖x.val a b‖ ≤ 1
def IntegralAwayFrom (S : Finset (Pl k)) : Set (G k n) := {y | ∀ v ∉ S, gv v y ∈ KO v n}
structure Vec (S : Finset (Pl k)) (M : (Ad k)ˣ) (a : Sys k) (φ : G k n → ℂ) : Prop where
  bc : Bc φ
  inv : IsInvariantRationalUnipotentFromRow n φ
  cen : ∀ z, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g
  ne : φ ≠ 0
  lev : IsModulus₂ S M ∧ Lev Set.univ M φ
  loc : ∀ v ∉ S, Sat v φ (a v) ∧ (a v).prod ≠ 0 ∧ ∀ z ∈ a v, ‖z‖ ≤ q v
structure IsMatrixCoefficient (S : Finset (Pl k)) (M : (Ad k)ˣ) (a : Sys k) (f : G k n → ℂ) : Prop where
  bc : Bc f
  one : f 1 ≠ 0
  cen : ∀ z, ∃ c : ℂ, ∀ g, f (blockScalarDiagonal n z * g) = c * f g
  lev : Lev Set.univ M f
  loc : ∀ v ∉ S, ∃ ϖ ω, Unif v ϖ ∧ Zon ϖ (a v) ω ∧ PeriodLemmas.Fa v ω f
def F1 (N a : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (b : (Fin (n * n) → EE k) → ℝ) (f : G k n → ℂ) (y : G k n) : ℂ :=
  AdelicMatrixTestFunction N a b (vec y.val) * (f y * χ (GeneralLinearGroup.det y))
end
def St_T : Prop := ∀ (k : Type) [Field k] [NumberField k] (M j : ℕ) (S : Finset (Pl k)) (χ : DirichletCharacter ℂ (M ^ (2 * j))), IsPlacesOverModulus M S → 0 < j → Dch M j χ → ∃ N a χ', TwistingDatum S N a χ' ∧
  (∀ v ∉ S, IsUnramifiedWithValueAt χ' v (dc χ v)) ∧ ∀ v ∈ S, pv v N.val = M ^ j
def St_mc : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) S M a (φ : G k n → ℂ), 0 < n → Vec S M a φ → IsMatrixCoefficient S M a (TranslatedInnerProduct φ φ)
def St_I : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (σ : ℝ), n * n + 1 < σ → ∃ P : ℕ, Integrable (fun y : G k n => gzMatrixProd P y * Real.exp (σ * lnd y)) Measure.haar
def BumpFourierTransformFormula : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (ε : ℝ) b, Bump (k := k) (n := n) ε b → ∃ b' : (Fin (n * n) → EE k) → ℂ, Continuous b' ∧
  (∀ P : ℕ, ∃ C, ∀ u, ‖b' u‖ * (1 + ‖u‖) ^ P ≤ C ∧ b u * (1 + ‖u‖) ^ P ≤ C) ∧ ∀ D N a : (Ad k)ˣ, IsDif D → IsModulus₂ Set.univ N →
    Continuous (AdelicMatrixTestFunction N a b) ∧ HasCompactSupport (AdelicMatrixTestFunction N a b) ∧ ∀ y, ft (AdelicMatrixTestFunction N a b) y = if ∀ i, IsIntegralAdele₂ ((N * D⁻¹).val * (y i + a.val * vec 1 i))
      then Real.exp (n * n * ln N) * conj (psi (fn (y ⬝ᵥ vec 1))) * b' (pinf ∘ y) else 0
def MatrixPoissonSummation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (Φ : (Fin (n * n) → Ad k) → ℂ) (v : Pl k) (g h : G k n), Continuous Φ → HasCompactSupport Φ →
  (∀ x : Matrix (Fin n) (Fin n) (Ad k), pv v x.det = 0 → Φ (vec x) = 0 ∧ ft Φ (vec x) = 0) →
  Summable (fun γ : GL (Fin n) k => ‖ft Φ (vec (g⁻¹ * rat γ * h).valᵀ)‖) → ∑' γ : GL (Fin n) k, Φ (vec (h⁻¹ * rat γ * g).val) =
    exp (n * (lnd h - lnd g)) * ∑' γ : GL (Fin n) k, ft Φ (vec (g⁻¹ * rat γ * h).valᵀ)
def St_dbl : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (μ : Measure (G k n)), 0 < n → μ = (qm k n n).restrict {g | lnd g ∈ Set.Icc (0 : ℝ) 1} →
  (∀ A φ φ' : G k n → ℂ, Measurable A → Integrable A Measure.haar → Bc φ → Bc φ' → IsInvariantRationalUnipotentFromRow n φ →
    ∫⁻ p, ∑' γ : GL (Fin n) k, ‖A (p.1⁻¹ * rat γ * p.2)‖ₑ ∂μ.prod (qm k n n) < ⊤ ∧ ∫ y, A y * TranslatedInnerProduct φ φ' y ∂Measure.haar =
      ∫ p, (∑' γ : GL (Fin n) k, A (p.1⁻¹ * rat γ * p.2)) * (φ p.2 * conj (φ' p.1)) ∂μ.prod (qm k n n)) ∧
  ∀ K : G k n × G k n → ℝ≥0∞, Measurable K → (∀ γ γ' x h g, K (rat γ * (blockScalarDiagonal n (zr k x) * h), rat γ' * (blockScalarDiagonal n (zr k x) * g)) = K (h, g)) →
    ∫⁻ p, K p ∂μ.prod (qm k n n) = ∫⁻ p, K p.swap ∂μ.prod (qm k n n)
def St_P : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) S M a (φ : G k n → ℂ) χ (Φ : (Fin (n * n) → Ad k) → ℂ) (v : Pl k) (ρ : ℝ → ℂ), 0 < n → Vec S M a φ → IsChar χ →
  Continuous Φ → HasCompactSupport Φ → (∀ x : Matrix (Fin n) (Fin n) (Ad k), pv v x.det = 0 → Φ (vec x) = 0 ∧ ft Φ (vec x) = 0) →
  Measurable ρ → Integrable (fun y : G k n => Φ (vec y.val) * ρ (lnd y)) Measure.haar →
  Integrable (fun y : G k n => ft Φ (vec y.valᵀ) * (ρ (-lnd y) * exp (n * lnd y))) Measure.haar →
  ∫ y, Φ (vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * ρ (lnd y) ∂Measure.haar =
    ∫ y, ft Φ (vec y.valᵀ) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * (ρ (-lnd y) * exp (n * lnd y)) ∂Measure.haar
def St_herm : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (ϖ : (kv v)ˣ) (l : Fin n → ℕ), Unif v ϖ → ∃ U : Finset (GL (Fin n) (kv v) ⧸ KO v n),
  (U.card : ℝ) = ∏ i, q v ^ ((n - 1 - i.val) * l i) ∧ ∀ x : GL (Fin n) (kv v), (x : _ ⧸ KO v n) ∈ U ↔
    Inv x ∧ ∃ y, ∃ κ ∈ KO v n, Uni y ∧ x = y * dg (fun i => ϖ ^ l i) * κ
def TamagawaUnramifiedZeta : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (ϖ : (kv v)ˣ) (a : Multiset ℂ) ω (X : ℂ), Unif v ϖ → a.card = n → a.prod ≠ 0 → Zon ϖ a ω →
  (∀ z ∈ a, ‖z * (X * (√(q v) : ℂ) ^ ((n : ℤ) - 1))‖ < 1) → HasSum (fun x : GL (Fin n) (kv v) ⧸ KO v n =>
    if Inv x.out then ω x.out * X ^ od (GeneralLinearGroup.det x.out).val else 0) (eulerFactorPolynomial a (X * (√(q v) : ℂ) ^ ((n : ℤ) - 1)))⁻¹
def St_eul : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (S : Finset (Pl k)) (H : G k n → ℂ) (E : Pl k → ℂ) (L : ℂ), Integrable H Measure.haar →
  (∀ v ∉ S, ∃ c : GL (Fin n) (kv v) → ℂ, (∀ x y, gv v y ∈ KO v n → H (finitePlaceEmbedding v x * y) = c x * H y) ∧
    HasSum (fun x : _ ⧸ KO v n => c x.out) (E v)) → HasProd (fun v : {v // v ∉ S} => E v) L →
  ∫ y, H y ∂Measure.haar = L * ∫ y in IntegralAwayFrom S, H y ∂Measure.haar
def St_arch : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ), ∃ κ : ℝ, 0 < κ ∧ ∀ W g : G k n → ℂ, Measurable W → Measurable g → (∀ x y, W (jE x * y) = W y) →
  Integrable (fun y => W y * g (jE (glInfiniteComponent y))) Measure.haar → ∫ y, W y * g (jE (glInfiniteComponent y)) ∂Measure.haar =
    κ * (∫ y in {y | ‖(glInfiniteComponent y).val - 1‖ ≤ 1 / 2}, W y ∂Measure.haar) * ∫ y in IntegralAwayFrom ∅, g (jE (glInfiniteComponent y)) ∂Measure.haar
def St_A : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (f : G k n → ℂ) (R : ℝ), Bc f → f 1 ≠ 0 → ∃ ε b, Bump ε b ∧ ∀ A : ℂ → ℂ, (∀ s, A s = ∫ y in IntegralAwayFrom ∅,
  b (vec (glInfiniteComponent y).val) * f (jE (glInfiniteComponent y)) * exp (s * lnd (jE (glInfiniteComponent y))) ∂Measure.haar) → Differentiable ℂ A ∧ ∀ s, ‖s‖ ≤ R → A s ≠ 0

end GeneralLinearForms.MatrixZetaIntegrals
