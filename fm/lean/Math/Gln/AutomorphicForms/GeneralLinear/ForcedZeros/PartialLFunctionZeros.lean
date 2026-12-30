import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.RankinSelbergGivenVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ForcedZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def ForcedZerosFromRays (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (r : ℕ → ℕ → Prop) : Prop := ∀ (v : Pl k) (c d : Form k) α α', r d.n c.n → Ray v c α → Ray v d α' →
  ∃ S₀ : Finset (Pl k), ∀ S ⊇ S₀, ∀ a b, v ∈ S → Par c S a → Par d S b → ∃ u σ₀ : ℝ, 1 ≤ σ₀ ∧ ∀ R : ℝ, 1 < R →
    ∃ B, Good (S.erase v) (ModifiedEulerFactor v (α * α') fun w => ten (a w) (b w)) (1 + u * I) σ₀ R B True
def ForcedZerosRankAtLeastTwo : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k], ForcedZerosFromRays k fun m n => m ≤ n ∧ 2 ≤ n
def St_z2 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (c d : Form k) α α', Ray v c α → Ray v d α' → ∃ S₀ : Finset (Pl k), ∀ S ⊇ S₀, ∀ a b, v ∈ S → Par c S a → Par d S b →
  ∃ u' : ℝ, ∀ (H : ℂ → ℂ) (u : ℝ), DifferentiableOn ℂ H {s | 0 < s.re} → IsEuler S (fun w => eulerFactorPolynomial (ten (a w) (b w))) (fun s => H s / (s - 1 - u * I)) →
  ∀ s : ℂ, 0 < s.re → s ≠ 1 + u' * I → α * α' * qs v s = 1 → H s = 0

def WhittakerCoefficientBasePoint : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (D : (Ad k)ˣ) (S : Set (Pl k)) η a t (φ : AdelicBoundedContinuous k n) y₀, c ≠ 0 → IsDif D → In η S a φ → (∀ v ∉ S, (a v).prod ≠ 0) →
  Base c D S t → co c 0 φ y₀ ≠ 0 → ∃ g, IsTrivialOff S g ∧ (∀ v ∈ S, gv v g = gv v y₀) ∧ co c 0 φ (dg t * g) ≠ 0
def St_smoothR : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) η (S : Finset (Pl k)) (v : Pl k) (a : Sys k) (φ : AdelicBoundedContinuous k n) g Mv α, In η S a φ → Lev {v} Mv φ →
  (∀ y, gv v y = 1 → IsWhittakerRayAt v c φ α y) → co c 0 φ g ≠ 0 → ∃ (M : (Ad k)ˣ) (φ' : AdelicBoundedContinuous k n), IsModulus₂ (S.erase v) M ∧ In η S a φ' ∧ Lev {v}ᶜ M φ' ∧ Lev {v} Mv φ' ∧ IsSmoothVector₃ φ' ∧ co c 0 φ' g ≠ 0 ∧
  ∀ y, gv v y = 1 → IsWhittakerRayAt v c φ' α y
structure IsCuspidalVectorWithRay {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} (v : Pl k) (c : k) (α : ℂ) (S : Finset (Pl k)) (a : Sys k) (t : Fin n → (Ad k)ˣ) (η : (Ad k)ˣ →* ℂ) (M₁ Mv : (Ad k)ˣ) (φ : AdelicBoundedContinuous k n) : Prop where
  ch : IsChar η
  md : IsModulus₂ (S.erase v) M₁
  mdv : IsModulus₂ {v} Mv
  mem : In η S a φ
  sm : IsSmoothVector₃ φ
  lev : Lev {v}ᶜ M₁ φ ∧ Lev {v} Mv φ
  w0 : co c 0 φ (dg t) ≠ 0
  prod : ∀ u ∉ S, (a u).prod ≠ 0
  ray : ∀ y, gv v y = 1 → IsWhittakerRayAt v c φ α y
def ExistsPreparedVectorOfRay : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (c : k) (f : Form k) α, c ≠ 0 → ClassHasWhittakerRay v c f α → ∃ S₀ : Finset (Pl k), ∀ S ⊇ S₀, ∀ a D t, v ∈ S → Par f S a → IsDif D →
  Base c D S t → ∃ η M₁ Mv, ∃ φ : AdelicBoundedContinuous k f.n, IsCuspidalVectorWithRay v c α S a t η M₁ Mv φ

section
variable {k : Type} [Field k] [NumberField k]
def HasMirabolicSupportShape (v : Pl k) (α : ℂ) (n l : ℕ) (Mb : (Ad k)ˣ) (ϑ : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop := ∃ U : Set (GL (Fin n) (v.adicCompletion k)), (∀ η ∈ U, InPrincipalCongruenceSubgroup₂ v Mb η) ∧
  (∃ b, ∃ η ∈ U, IsUnipotentFromRow 1 b ∧ InPrincipalCongruenceSubgroup₂ v Mb b ∧ b * η = 1) ∧ ∀ g, IsUnipotentFromRow l g → ((∀ b, ∀ η ∈ U, IsUnipotentFromRow 1 b → g ≠ b * η) → ϑ g = 0) ∧ ∀ b, ∀ η ∈ U, IsUnipotentFromRow 1 b → g = b * η →
    ((∀ i : Fin n, i.val = 0 → 1 < Valued.v (b.val i i)) → ϑ g = 0) ∧
    ∀ j : ℕ, (∀ i : Fin n, i.val = 0 → Valued.v (b.val i i) = WithZero.exp (-(j : ℤ))) → ϑ g = psi (ev v (sup 0 b)) * (α / √(q v) ^ (n - 1)) ^ j
structure Lc (v : Pl k) (m : ℕ) (z₀ : ℂ) (C₀ : GL (Fin m) (v.adicCompletion k) → ℂ) : Prop where
  nn : ∀ y x, Uni y → C₀ (y * x) = C₀ x
  lev : ∃ M : (Ad k)ˣ, ∀ x y, InPrincipalCongruenceSubgroup₂ v M y → C₀ (x * y) = C₀ x
  bd : ∃ B : ℝ, ∀ x, ‖C₀ x‖ ≤ B
  sup : ∀ x, C₀ x ≠ 0 → ∃ y t, ∃ κ ∈ KO v m, Uni y ∧ Valued.v t.val ≤ 1 ∧ x = y * blockScalarDiagonal 1 t * κ
  ray : ∀ (t : (v.adicCompletion k)ˣ) (j : ℕ), ∀ κ ∈ KO v m, Valued.v t.val = WithZero.exp (-(j : ℤ)) → C₀ (blockScalarDiagonal 1 t * κ) = z₀ ^ j * C₀ κ
  pos : (∀ κ ∈ KO v m, ∃ r : ℝ, 0 ≤ r ∧ C₀ κ = r) ∧ C₀ 1 = 1
end

def LocalFactorGeometricSeries : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (m : ℕ) (κ₀ : ℝ) (z₀ z : ℂ) C₀, 0 < m → Lc v m z₀ C₀ → z₀ * (q v : ℂ) ^ (m - 1) * ((q v ^ κ₀ : ℝ) : ℂ) = z →
  LocalMeanTorusSeriesCondition v κ₀ C₀ fun Y => 1 - z * Y
def PrescribedLevelWhittakerVectors : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) η (S : Finset (Pl k)) (v : Pl k) (A : Sys k) (M₁ Mv : (Ad k)ˣ) (𝒢 : Set (GL (Fin n) (v.adicCompletion k))) (ϑ : GL (Fin n) (v.adicCompletion k) → ℂ),
  (∀ u ∉ S, (A u).card = n) → ∃ V : Submodule ℂ (AdelicBoundedContinuous k n), IsClosed (V : Set (AdelicBoundedContinuous k n)) ∧ (∀ w ∈ V, ∀ y, RightTranslationOperator₂ (jE y) w ∈ V) ∧
  ∀ w, w ∈ V ↔ In η S A w ∧ Lev {v}ᶜ M₁ w ∧ Lev {v} Mv w ∧ ∀ g ∈ 𝒢, ∀ y, gv v y = 1 → co 1 0 w (y * finitePlaceEmbedding v g) = ϑ g * co 1 0 w y
def CutoffAtRayPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n l : ℕ) (v : Pl k) α (S : Finset (Pl k)) a (D : (Ad k)ˣ) t η M₁ Mv (Mb : (Ad k)ˣ) (φ : AdelicBoundedContinuous k n), 2 ≤ n → 1 ≤ l → l < n → v ∈ S → IsDif D → IsModulus₂ {v} Mb → (∀ i, pv v (t i).val = 1) → IsCuspidalVectorWithRay v 1 α S a t η M₁ Mv φ →
  ∃ Mv' ϑ, ∃ φ₁ : AdelicBoundedContinuous k n, HasMirabolicSupportShape v α n l Mb ϑ ∧ IsModulus₂ {v} Mv' ∧ ‖pv v Mv'.val‖ ≤ ‖pv v Mb.val‖ ∧ In η S a φ₁ ∧ IsSmoothVector₃ φ₁ ∧ Lev {v}ᶜ M₁ φ₁ ∧ Lev {v} Mv' φ₁ ∧ co 1 0 φ₁ (dg t) ≠ 0 ∧
    ∀ g y, IsUnipotentFromRow l g → gv v y = 1 → co 1 0 φ₁ (y * finitePlaceEmbedding v g) = ϑ g * co 1 0 φ₁ y
def St_zFc : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n l : ℕ) (d : GivenVectorRankinSelbergData k m n) α α' ϑ Mb η' B φ', 2 ≤ n → (m = n ∧ l + 1 = n ∨ m < n ∧ l = m) → d.Ok → d.IsSecondCuspidalVector η' B φ' →
  (∀ w ∈ d.V, ∀ g y, IsUnipotentFromRow l g → gv d.v y = 1 → co 1 0 w (y * finitePlaceEmbedding d.v g) = ϑ g * co 1 0 w y) → HasMirabolicSupportShape d.v α n l Mb ϑ → (∀ y, gv d.v y = 1 → IsWhittakerRayAt d.v (-1) φ' α' y) → IsModulus₂ {d.v} Mb → Lev {d.v} Mb φ' →
  (∀ x : d.v.adicCompletion k, ‖x‖ ≤ ‖pv d.v Mb.val‖ → psi (ev d.v x) = 1) → ‖pv d.v d.Mv.val‖ ≤ ‖pv d.v Mb.val‖ → ‖pv d.v Mb.val‖ < 1 →
  ∃ C₀, d.IntegrandFactorsAtPlace (co (-1) 0 φ') C₀ ∧ Lc d.v m (α * α' / (√(q d.v) ^ (n - 1) * √(q d.v) ^ (m - 1))) C₀

end GeneralLinearForms.ForcedZeros
