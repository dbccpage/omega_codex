import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.Gluing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def TranslateValueAtContent (T : Finset (Pl k)) (M : (Ad k)ˣ) (A : G k n → ℂ) (c : (Ad k)ˣ) (y : G k n) : ℂ :=
  if h : ∃ γ : GL (Fin n) k, Cong T (M ^ 2) (rat γ) ∧ IsLastRowContentOff T (rat γ * y) c then A (rat h.choose * y) else 0
def IsIdealMulPrime (u : Pl k) (c c' : (Ad k)ˣ) : Prop := ‖pv u c'.val‖ = ‖pv u c.val‖ / q u ∧ ∀ v ≠ u, ‖pv v c'.val‖ = ‖pv v c.val‖
def ContentDifference (T : Finset (Pl k)) (M : (Ad k)ˣ) (A : G k n → ℂ) (c c' : (Ad k)ˣ) (y : G k n) : ℂ := TranslateValueAtContent T M A c' y - TranslateValueAtContent T M A c y
def x01 {R : Type} [CommRing R] (n : ℕ) (t : R) : GL (Fin n) R := RankinSelbergDefinitions.col 1 fun _ => t
def HasNontrivialTranslationFactor (T : Finset (Pl k)) (M : (Ad k)ˣ) (A : G k n → ℂ) : Prop := ∃ (t₀ : k) (c₀ : ℂ), c₀ ≠ 1 ∧ (∀ v ∈ T, ‖cv v t₀‖ ≤ 1) ∧
  ∀ t, (∀ v ∈ T, ‖cv v (t - t₀)‖ ≤ ‖pv v M.val‖) → ∀ y, A (rat (x01 n t) * y) = c₀ * A y
def O1 (u : Pl k) (n : ℕ) (ϖ : (u.adicCompletion k)ˣ) : Set (GL (Fin n) (u.adicCompletion k) ⧸ KO u n) :=
  MulAction.orbit (KO u n) ((blockScalarDiagonal 1 ϖ : GL (Fin n) _) : _ ⧸ KO u n)

def St_co : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (T : Finset (Pl k)) (y : G k n), 0 < n → ∃ z, IsLastRowContentOff T y z
def CongruenceTranslatePrescribedContent : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (y : G k (m + 1)) (z : (Ad k)ˣ) (u : Pl k) (ℓ : Fin (m + 1) → u.adicCompletion k),
  1 ≤ m → T.Nonempty → (∀ v ∈ T, ‖pv v M.val‖ < 1) → u ∉ T → ‖ℓ‖ = 1 → ∃ γ : GL (Fin (m + 1)) k, Cong T (M ^ 2) (rat γ) ∧ IsLastRowContentOff T (rat γ * y) z ∧
    ‖lastRow₄ (gv u (rat γ * y)) - pv u z.val • ℓ‖ < ‖pv u z.val‖
def ContentFunctionRules : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (A : G k (m + 1) → ℂ), 1 ≤ m → T.Nonempty → (∀ v ∈ T, ‖pv v M.val‖ < 1) → IsRightFixedAtFinitePlaces T A → G1 T M A →
  ∀ c y, (∀ γ : GL (Fin (m + 1)) k, Cong T (M ^ 2) (rat γ) → (IsLastRowContentOff T (rat γ * y) c → TranslateValueAtContent T M A c y = A (rat γ * y)) ∧ TranslateValueAtContent T M A c (rat γ * y) = TranslateValueAtContent T M A c y) ∧
    ∀ κ, glInfiniteComponent κ = 1 → (∀ v ∉ T, gv v κ ∈ KO v (m + 1)) → TranslateValueAtContent T M A c (y * κ) = TranslateValueAtContent T M A c y
def St_hk1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (n : ℕ) (ϖ : (u.adicCompletion k)ˣ), Unif u ϖ → 1 ≤ n → (O1 u n ϖ).Finite ∧
  (∀ h ∈ O1 u n ϖ, ∃ κ ∈ KO u n, ∃ κ' ∈ KO u n, h.out = κ * blockScalarDiagonal 1 ϖ * κ') ∧ (∀ κ ∈ KO u n, ((κ * blockScalarDiagonal 1 ϖ : GL (Fin n) _) : _ ⧸ KO u n) ∈ O1 u n ϖ) ∧
  (∀ v : Fin n → u.adicCompletion k, v ≠ 0 → (∀ h ∈ O1 u n ϖ, ‖v ᵥ* h.out.val‖ = ‖v‖ ∨ ‖v ᵥ* h.out.val‖ = ‖v‖ / q u) ∧ ∃! h, h ∈ O1 u n ϖ ∧ ‖v ᵥ* h.out.val‖ = ‖v‖ / q u) ∧
  ∀ h ∈ O1 u n ϖ, ∃ ℓ : Fin n → u.adicCompletion k, ‖ℓ‖ = 1 ∧ ∀ (v : Fin n → u.adicCompletion k) (c : u.adicCompletion k), ‖v - c • ℓ‖ < ‖c‖ → ‖v ᵥ* h.out.val‖ = ‖v‖ / q u
def GluingContentIndependence : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (n : ℕ) (ϖ : (u.adicCompletion k)ˣ) (S : Subgroup (GL (Fin n) (u.adicCompletion k))), 3 ≤ n → Unif u ϖ → KO u n ≤ S →
  (∀ κ ∈ KO u n, (blockScalarDiagonal 1 ϖ)⁻¹ * κ * blockScalarDiagonal 1 ϖ ∈ S) → ∀ x t, x⁻¹ * x01 n t * x ∈ S
def HeckeEigenfunctionContentDifference : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (A : G k (m + 1) → ℂ) (u : Pl k) ϖ (l : ℂ), 1 ≤ m → T.Nonempty → (∀ v ∈ T, ‖pv v M.val‖ < 1) →
  IsRightFixedAtFinitePlaces T A → G1 T M A → u ∉ T → Unif u ϖ → (∀ g, hecke u (blockScalarDiagonal 1 ϖ) A g = l * A g) → ∀ c c' y, IsIdealMulPrime u c c' → ∀ h ∈ O1 u (m + 1) ϖ, ∀ h' ∈ O1 u (m + 1) ϖ,
    ContentDifference T M A c c' (y * finitePlaceEmbedding u h.out) = ContentDifference T M A c c' (y * finitePlaceEmbedding u h'.out)
def ContentDifferenceUnipotentInvariance : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (A : G k (m + 1) → ℂ) (u : Pl k) ϖ (l : ℂ), 2 ≤ m → T.Nonempty → (∀ v ∈ T, ‖pv v M.val‖ < 1) →
  IsRightFixedAtFinitePlaces T A → G1 T M A → u ∉ T → Unif u ϖ → (∀ g, hecke u (blockScalarDiagonal 1 ϖ) A g = l * A g) → ∀ c c' y, IsIdealMulPrime u c c' → ∀ (x : GL (Fin (m + 1)) (u.adicCompletion k)) t,
    ContentDifference T M A c c' (y * finitePlaceEmbedding u (x⁻¹ * x01 (m + 1) t * x)) = ContentDifference T M A c c' y
def St_D0 : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (A : G k (m + 1) → ℂ) (u : Pl k) (c c' : (Ad k)ˣ), 2 ≤ m → T.Nonempty → (∀ v ∈ T, ‖pv v M.val‖ < 1) →
  Continuous A → IsRightFixedAtFinitePlaces T A → G1 T M A → HasNontrivialTranslationFactor T M A → u ∉ T → (∀ y (x : GL (Fin (m + 1)) (u.adicCompletion k)) t, ContentDifference T M A c c' (y * finitePlaceEmbedding u (x⁻¹ * x01 (m + 1) t * x)) = ContentDifference T M A c c' y) → ∀ y, ContentDifference T M A c c' y = 0
def St_ind : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (A : G k (m + 1) → ℂ), 1 ≤ m → T.Nonempty → (∀ v ∈ T, ‖pv v M.val‖ < 1) → IsRightFixedAtFinitePlaces T A → G1 T M A →
  (∀ u ∉ T, ∀ c c' y, IsIdealMulPrime u c c' → TranslateValueAtContent T M A c' y = TranslateValueAtContent T M A c y) → ∀ c c' y, TranslateValueAtContent T M A c' y = TranslateValueAtContent T M A c y
def ConverseGluingTheorem : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (A B : G k (m + 1) → ℂ), 2 ≤ m → T.Nonempty → (∀ v ∈ T, ‖pv v M.val‖ < 1) → GluingInvariances T M A B →
  Continuous A → HasNontrivialTranslationFactor T M A → (∀ u ∉ T, ∃ l : ℂ, ∀ ϖ, Unif u ϖ → ∀ g, hecke u (blockScalarDiagonal 1 ϖ) A g = l * A g) → ∀ (γ : GL (Fin (m + 1)) k) y, Cong T (M ^ 2) (rat γ) → A (rat γ * y) = A y

end GeneralLinearForms.ArchimedeanConverse
