import Gln.AnabelianGeometry.RiemannExistence.CoprimeDiscriminantStatements

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open MvPolynomial

def A4P : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
    (_hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (_hh : h ≠ 0) (d : ℕ)
    (_hd : ∀ x, Nat.card (p ⁻¹' {x}) = d) (f b : Y → ℂ) (_hf : f ∈ IntegralContinuousFunctions h p) (_hb : b ∈ IntegralContinuousFunctions h p),
    (∀ k : ℕ, (fun w : NonvanishingLocus₃ h => ((hfin w).toFinset.val.map (fun y => Polynomial.X - Polynomial.C (f y))).prod.coeff k) ∈ LocalizationAwayFunctions h) ∧
    ∃ a : Fin d → NonvanishingLocus₃ h → ℂ, (∀ j, a j ∈ LocalizationAwayFunctions h) ∧ ∀ y, (((hfin (p y)).toFinset.val.map (fun y' => Polynomial.X - Polynomial.C (f y'))).prod.discr) * b y =
      ∑ j : Fin d, a j (p y) * f y ^ (j : ℕ)

def A5P : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin (n + 1)) ℂ) (_hh : h ≠ 0) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
    (_hp : IsCoveringMap p) (_hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (x : NonvanishingLocus₃ h) (k : Subfield ℂ) (_hxk : ∀ i, (x : Fin (n + 1) → ℂ) i ∈ k) (_hhk : ∀ m, h.coeff m ∈ k)
    (s : Fin n → ℂ) (_hs : AlgebraicIndependent k s)
    (_hs' : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range s)) ℂ)
    (Z : Finset ℂ) (_hZ0 : (0 : ℂ) ∉ Z)
    (_hZU : ∀ z ∈ Z, (fun i => (x : Fin (n + 1) → ℂ) i + z * (Fin.cons (1 : ℂ) s : Fin (n + 1) → ℂ) i) ∈ NonvanishingLocus₃ h),
    ∃ b ∈ IntegralContinuousFunctions h p, ∀ z ∈ Z, ∀ y y' : Y,
      (p y : Fin (n + 1) → ℂ) = (fun i => (x : Fin (n + 1) → ℂ) i + z * (Fin.cons (1 : ℂ) s : Fin (n + 1) → ℂ) i) →
      (p y' : Fin (n + 1) → ℂ) = (fun i => (x : Fin (n + 1) → ℂ) i + z * (Fin.cons (1 : ℂ) s : Fin (n + 1) → ℂ) i) →
      b y = b y' → y = y'

def CoprimePairReduction : Prop := A4P → A5P → F1r

theorem F1r_of (h4 : A4P) (h5 : A5P) (H : CoprimePairReduction) : F1r := H h4 h5

end NonPolarizableAndCovers

end
