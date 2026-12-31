import Mathlib
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
def IsArtinHasseSeries (p : ℕ) {R : Type} [CommRing R] (E : PowerSeries R) : Prop := PowerSeries.constantCoeff E = 1 ∧
  PowerSeries.X * PowerSeries.derivative (R := R) E = E * PowerSeries.mk fun n => if ∃ i, n = p ^ i then 1 else 0
def ArtinHasseSplitting : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ E : PowerSeries ℤ_[p], IsArtinHasseSeries p E ∧ ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (N : ℕ),
  let ev := fun x : R => ∑ n ∈ Finset.range N, algebraMap ℤ_[p] R (PowerSeries.coeff n E) * x ^ n
  (∀ z : R, z ^ N = 0 → ∃ π, π ^ N = 0 ∧ Associated π z ∧ ev π = 1 + z) ∧
  ∀ (k : Type) [Field k] [CharP k p] [PerfectRing k p] (φ : WittVector p k →+* R) (x : k) (f j t : ℕ) (π : R), π ^ N = 0 → ev π ^ p ^ j = 1 → 1 ≤ f → x ^ p ^ f = x →
    ((p : WittVector p k) ^ j ∣ ∑ i ∈ Finset.range f, WittVector.teichmuller p (x ^ p ^ i) - t) → IsNilpotent (p : R) →
    ∏ i ∈ Finset.range f, ev (π * φ (WittVector.teichmuller p (x ^ p ^ i))) = ev π ^ t
def Tr : Prop := ∀ (R : Type) [CommRing R] (M q n h : ℕ) (F : ℕ → MvPolynomial (Fin M) R) (μ : Finset R), 2 ≤ q → 1 ≤ n →
  (∀ m : ℕ, ∑ z ∈ μ, z ^ m = if (q ^ n - 1) ∣ m then ((q ^ n - 1 : ℕ) : R) else 0) → (∀ i a, (F i).degreeOf a < h) →
  ∑ z ∈ Fintype.piFinset (fun _ : Fin M => μ), ∏ i ∈ Finset.range n, MvPolynomial.eval (fun a => z a ^ q ^ i) (F i) =
    ((q ^ n - 1 : ℕ) : R) ^ M * (((List.range n).map fun i => (Matrix.of fun u w : Fin M → Fin h =>
      if ∀ a, (u a : ℕ) ≤ q * w a then (F i).coeff (Finsupp.equivFunOnFinite.symm fun a => q * w a - u a) else 0)).prod).trace
def Split : Prop := ∀ (R : Type) [CommRing R] (π : R) [IsAdicComplete (Ideal.span {π}) R] (si : R ≃+* R) (m m' : ℕ) (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin m') R)
  (C : Matrix (Fin m') (Fin m) R) (D : Matrix (Fin m') (Fin m') R), si π = π → IsUnit A → ∀ s : Fin m' → ℕ, (∀ i, 1 ≤ s i) → (∀ i j, π ∣ B i j) →
  ∃ (P : GL (Fin m ⊕ Fin m') R) (A' : Matrix (Fin m) (Fin m) R) (B' : Matrix (Fin m) (Fin m') R) (D' : Matrix (Fin m') (Fin m') R), IsUnit A' ∧ (∀ i j, π ∣ D' i j - D i j) ∧
    fromBlocks A B (diagonal (fun i => π ^ s i) * C) (diagonal (fun i => π ^ s i) * D) * P.val.map si = P.val * fromBlocks A' B' 0 (diagonal (fun i => π ^ s i) * D')
def Lang : Prop := ∀ (p f m : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharP R p], p.Prime → 1 ≤ f → (∀ P : Polynomial R, P.Monic → P.Splits) →
  (∀ u : GL (Fin m) R, ∃ x : GL (Fin m) R, x.val = u.val * x.val.map (· ^ p ^ f)) ∧ ∀ a : R, ∃ y, y ^ p ^ f - y = a
def GroupRingSeriesDetEqOne : Prop := ∀ (Om : Type) [Field Om] [CharZero Om] [IsAlgClosed Om] (O : Subring Om) (G : Type) [Group G] [Finite G] (D : ℕ) (u : ℕ → Matrix (Fin D) (Fin D) (MonoidAlgebra O G)), u 0 = 1 →
  (∀ d (τ : G →* GL (Fin d) Om), (Matrix.of fun a b : Fin D × Fin d => PowerSeries.mk fun n => ((u n a.1 b.1).coeff.sum fun g c => (c : Om) • (τ g).val) a.2 b.2).det = 1) →
  ∀ (R : Type) [CommRing R] [Algebra O R] d (ρ : G →* GL (Fin d) R),
    (Matrix.of fun a b : Fin D × Fin d => PowerSeries.mk fun n => ((u n a.1 b.1).coeff.sum fun g c => c • (ρ g).val) a.2 b.2).det = 1
end PadicSections.G.FunctionFieldLanglands.DworkTheory
