import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.BallCoordinates
import Gln.GaussianModel.AllRanks.Limit.DivisorNorms

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open MeasureTheory Matrix
open scoped ComplexConjugate

variable {n : ℕ}

abbrev Invariants (n : ℕ) := (Fin n × Fin n → ℂ) × (Fin n × Fin n → Fin n × Fin n → ℂ)

def outerProductEntry (x : Point n) (a : Fin n × Fin n) : ℂ := x.2.1 a.1 * x.2.2 a.2

def invar (x : Point n) : Invariants n := (fun a => x.1 a.1 a.2, fun a b => outerProductEntry x a * conj (outerProductEntry x b))

def Close (ε : ℝ) (x : Point n) : Prop := ‖invar x - invar (((1 : Matrix (Fin n) (Fin n) ℂ), 0, 0) : Point n)‖ ≤ ε

def move (h γ : Matrix (Fin n) (Fin n) ℂ) (x : Point n) : Point n := (of.symm (h * of x.1 * γ), h *ᵥ x.2.1, x.2.2 ᵥ* γ)

abbrev complex : Matrix (Fin n) (Fin n) GaussianInt →+* Matrix (Fin n) (Fin n) ℂ := GaussianInt.toComplex.mapMatrix

structure Frame (n : ℕ) where
  (h h' : Matrix (Fin n) (Fin n) ℂ)
  (γ γ' : Matrix (Fin n) (Fin n) GaussianInt)
  d : ℕ
  ne : d ≠ 0
  left : h' * h = 1
  right : γ * γ' = d

def Frame.map (F : Frame n) : Point n → Point n := move F.h (complex F.γ)

def Frame.back (F : Frame n) : Point n → Point n := move F.h' ((F.d : ℂ)⁻¹ • complex F.γ')

structure Frame.EntriesBoundedBy₄ (F : Frame n) (R : ℝ) : Prop where
  h (i j) : ‖F.h i j‖ ≤ R
  h' (i j) : ‖F.h' i j‖ ≤ R
  γ (i j) : ‖complex F.γ i j‖ ≤ R
  γ' (i j) : ‖complex F.γ' i j‖ ≤ R
  d : F.d ≤ R

open Classical in
def signedBall (M : ℕ) (k : Atom n →+ ℤ) (t : Atom n) (φ : Vec n → ℝ) (x : Point n) (τ : ℝ) : ℝ :=
  (∑' s, signOf k s * atomTerm φ x (t + M • s) τ) - if τ ≤ 0 ∧ t = 0 then φ 0 else 0

def Inside (S : Set (Point n)) (x : Point n) : Prop := ∀ c d : ℂ, ‖c * d‖ = 1 → Tame (rescale c d x) → rescale c d x ∈ S

structure Labels (n : ℕ) (P : Type) [Divisors P] where
  z : P → ℝ
  unit : ∃ u ∈ units P, ∀ p, z p = max (u p) 0
  Cell : Type
  key : ℕ → Cell → ℕ
  key_lt : ∃ C : ℕ, ∀ M ≠ 0, ∀ κ, key M κ < M ^ C
  key_dvd {M M' κ κ'} : M ∣ M' → M' ≠ 0 → key M' κ = key M' κ' → key M κ = key M κ'
  At : Cell → P → Point n → Prop
  tame {κ p x} : At κ p x → 0 < z p ∧ Tame x
  unique {M κ κ' p x x'} : At κ p x → At κ' p x' → M ≠ 0 → key M κ = key M κ' →
    ∃ γ, IsUnit (1 + M • γ) ∧ ∃ c d : ℂ, ‖c‖ = 1 ∧ ‖d‖ = 1 ∧ x' = rescale c d (move 1 (complex (1 + M • γ)) x)
  rebase {M κ p x γ} : At κ p x → M ≠ 0 → IsUnit (1 + M • γ) → ∃ κ', At κ' p (move 1 (complex (1 + M • γ)) x) ∧ key M κ' = key M κ
  mirror : ∃ u ∈ units P, ∀ κ p x, At κ p x → detAt x ≠ 0 → u p = z p * (‖detAt x‖ ^ 2 * (1 + ‖yAt x‖ ^ 2))⁻¹
  green : ∃ C : ℕ, ∀ M ≠ (0 : ℕ), ∀ j t (k : Atom n →+ ℤ), (∃ e, Odd (k e)) → ‖atomVec t‖ < M → ∃ G : (Vec n → ℝ) → P → ℝ,
    (∀ φ ψ, Bump φ → Bump ψ → G (φ - ψ) = G φ - G ψ) ∧ (∀ φ c, ∀ R ≥ (2 : ℝ), M ≤ R → Small C R c φ → SizeLE (G φ) (R ^ C * c)) ∧
    ∀ φ, Bump φ → G φ ∈ units P ∧ ∀ κ p x, At κ p x → key (2 * M) κ = j →
      Integrable (signedBall M k t φ x) ∧ G φ p = z p * ∫ τ, signedBall M k t φ x τ
  tent : ∀ ε > 0, ∃ δ > 0, ∃ C : ℕ, ∀ R ≥ 2, ∀ (F : Frame n) (M j : ℕ), F.EntriesBoundedBy₄ R → M ≠ 0 → M ≤ R → ∃ D, DominatedSizeLE D (R ^ C) ∧ 0 ≤ D ∧
    (∀ κ p x, At κ p x → key M κ = j → Close δ (F.map x) → z p ≤ D p) ∧ ∀ p, 0 < D p → ∃ κ x, At κ p x ∧ key M κ = j ∧ Close ε (F.map x)
  convex {M S f w} : M ≠ 0 → LeafConvex M S f → HasWeight w f → ∃ C : ℕ, ∀ R ≥ 2, ∀ (F : Frame n) (j), F.EntriesBoundedBy₄ R →
    ∃ H, IsConvex H ∧ SizeLE H (R ^ C) ∧ ∀ κ p x, At κ p x → key (M * F.d) κ = j → Inside S (F.map x) → H p = z p * f (F.map x)

end FormsAsCovers.Infinity.Polar
