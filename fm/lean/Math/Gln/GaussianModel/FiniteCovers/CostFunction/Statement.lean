import Gln.GaussianModel.FiniteCovers.CostFunction.LowCostFlags
import Gln.GaussianModel.FiniteCovers.Entropy.Defs

noncomputable section
namespace FiniteCoverTheory.Cost.Target
open GaussianFoundations GaussianFoundations.Flag Set Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P) (G : Gauss P.c.C) (a : ℕ)

def Fits (c ε : ℝ) (𝓕 : Z → Set L.SubspaceFlag) : Prop := ∃ Y F, CellIn P.ConstW F ∧ T.FunctionalBoundedBy c Y ∧ ‖Y‖ ≤ c ∧ d2 Y (T.B.cells F) ≤ ε ∧
  ∀ z, T.B.ψ z ≠ 0 → ∀ y ∈ 𝓕 z, d2 (F z) y ≤ ε

def MarksFit : Prop := ∃ C : ℕ, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ n t : ℕ, 2 ≤ n → ε⁻¹ ^ C * Real.log n ≤ t → t ≤ n →
  ∀ (Ω I : Type) [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I] (M : Model G Ω) (φ : Ω → I → Z → ℝ),
    Fintype.card Ω ≤ 2 ^ n → Fintype.card I ≤ 2 ^ n → (∀ s i, T.IsPolynomial a (2 ^ n) (φ s i)) →
      T.Fits (ε⁻¹ ^ C) ε fun z => {y | ∃ k : Ω → I → ℤ, (∀ s i, |k s i - φ s i z| ≤ 2) ∧
        (1 - ε ^ C) * (Fintype.card I * t) ≤ ent (fun s i => (k s i : ZMod (2 ^ t))) ∧
          y = (√(Fintype.card I * t))⁻¹ • M.flag fun s i => (k s i : ZMod (2 ^ t))}

def TestFunctionCompatibility : Prop := ∀ D : ℕ, ∃ C : ℕ, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ n t : ℕ, 2 ≤ n → ε⁻¹ ^ C * Real.log n ≤ t →
  ∀ (N : ℕ) [NeZero N], (∃ n' ∈ Icc t n, N = 2 ^ n') → ∀ (I : Type) [Fintype I] [Nonempty I] (M : Model G ((Fin D → ZMod N) × (I → Fin (2 ^ t))))
    (φ : I → Fin D → Z → ℝ), Fintype.card I ≤ 2 ^ n → (∀ i j, T.IsPolynomial a (2 ^ n) (φ i j)) →
      T.Fits (ε⁻¹ ^ C) ε fun z => {y | ∃ k : (I → Fin (2 ^ t)) → Fin D → ℤ, (∀ u j, |k u j - ∑ i, (u i : ℕ) * φ i j z| ≤ 2) ∧
        y = (√(Fintype.card I * t))⁻¹ • M.neg fun s j => s.1 j + k s.2 j}

end FiniteCoverTheory.Cost.Target
