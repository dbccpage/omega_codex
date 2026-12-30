import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.Comparison
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGalois.GaussianPrismHomotopy
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass ArtinGalois.GaussianShuffleComparison

def sk (m n : ℕ) : ℕ := if n < m then n else n + 1

def shN {V : Type} (p p' : ℕ) (C : (ℕ → V × V) → ℂ) (x' x : ℕ → V) : ℂ :=
  ∑ A ∈ Finset.powersetCard p (Finset.range (p + p')),
    (-1) ^ ((Finset.range (p + p') \ A) ×ˢ A |>.filter fun s => s.1 < s.2).card *
    C (fun n => (x' (A.filter (· < n)).card, x (n - (A.filter (· < n)).card)))

def Coc {V : Type} (S : Set V) (M : ℕ) (C : (ℕ → V × V) → ℂ) : Prop :=
  (∀ w w' : ℕ → V × V, (∀ n < M, w n = w' n) → C w = C w') ∧
  ∀ w : ℕ → V × V, (∀ n ≤ M, (w n).1 ∈ S ∧ (w n).2 ∈ S) →
    ∑ m ∈ Finset.range (M + 1), (-1) ^ m * C (w ∘ sk m) = 0

def EilenbergZilberShuffle : Prop := ∀ (V : Type) (S : Set V) (p p' : ℕ) (C : (ℕ → V × V) → ℂ) (x'' x : ℕ → V),
  (Coc S (p + p' + 2) C → (∀ n ≤ p + 1, x'' n ∈ S) → (∀ n ≤ p' + 1, x n ∈ S) →
    ∑ j ∈ Finset.range (p + 2), (-1) ^ j * shN p (p' + 1) C (x'' ∘ sk j) x =
      (-1) ^ p * ∑ k ∈ Finset.range (p' + 2), (-1) ^ k * shN (p + 1) p' C x'' (x ∘ sk k)) ∧
  (Coc S (p + 1) C → (∀ n ≤ p + 1, x'' n ∈ S) → (∀ n ≤ p + 1, x n ∈ S) →
    (∑ j ∈ Finset.range (p + 2), (-1) ^ j * shN p 0 C (x'' ∘ sk j) x = 0) ∧
    ∑ k ∈ Finset.range (p + 2), (-1) ^ k * shN 0 p C x (x'' ∘ sk k) = 0)

def pr {V : Type} (i : ℕ) (x y : ℕ → V) : ℕ → V := fun n => if n ≤ i then x n else y (n - 1)

def Prism : Prop := ∀ (V : Type) (p : ℕ) (T : (ℕ → V) → ℂ), (∀ f f' : ℕ → V, (∀ n ≤ p, f n = f' n) → T f = T f') →
  ∀ x y : ℕ → V, ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (p + 2), (-1) ^ (i + j) * T (pr i x y ∘ sk j) =
    T y - T x - ∑ k ∈ Finset.range (p + 1), ∑ i ∈ Finset.range p, (-1) ^ (k + i) * T (pr i (x ∘ sk k) (y ∘ sk k))

def GaussCob : Prop := AllJ fun J _ _ α =>
  (∀ H : J → Matrix J J ℂ, (∀ i, (H i : J → J → ℂ) ∈ Dom J) →
    (∀ t : J → ℝ, (∀ i, 0 < t i) → Summable fun l : J → ℂ => α l ((∑ i, (t i : ℂ) • H i) *ᵥ star l) *
      Complex.exp (-ArtinSoluble.Z.K.herm (∑ i, (t i : ℂ) • H i) l l) * (Matrix.of fun i => H i *ᵥ star l).det) ∧
    IntegrableOn (ArtinSoluble.Z.K.gaussAt H α) {t : J → ℝ | ∀ i, 0 < t i}) ∧
  ∀ (g : ℕ) (o : J ≃ Fin g) (H : Fin (g + 1) → Matrix J J ℂ), (∀ i, (H i : J → J → ℂ) ∈ Dom J) →
    ∑ i : Fin (g + 1), (-1) ^ (i : ℕ) * ArtinSoluble.Z.K.gauss (fun j => H (i.succAbove (o j))) α = 0
def GaussCobN : Prop := T1a → ThetaDecayAtZero → GaussCob

def GaussEqv : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) P
  (φ : Setup.Test (K := K) (N := N)), X.IsPol P → X.IsTest φ → (∀ x, x.det = 0 → φ x = 0) →
  ∀ (g : GL (Fin N) K), ∀ u ∈ X.U, ∀ (a a' : FiniteAdelicGeneralLinear₂ K N) (x x' : X.ι → X.H), (∀ i, x i ∈ X.cone) → (∀ i, x' i ∈ X.cone) →
  ∀ v' v : X.δ → ℂ,
    ArtinSoluble.Z.K.gauss (fun i => X.form (X.act g (x i)) (x' i)) (X.frac P φ (iK K N g * a * u) a' v' v) =
      ArtinSoluble.Z.K.gauss (fun i => X.form (x i) (x' i)) (X.frac P φ a a' ((X.ρ false g)ᵀ *ᵥ v') v) ∧
    ArtinSoluble.Z.K.gauss (fun i => X.form (x i) (X.act g (x' i))) (X.frac P φ a (iK K N g * a' * u) v' v) =
      ArtinSoluble.Z.K.gauss (fun i => X.form (x i) (x' i)) (X.frac P φ a a' v' ((X.ρ true g)ᵀ *ᵥ v))

def CompHomJ : Prop := Pull → GaussCob → GaussEqv → EilenbergZilberShuffle → Prism → CompHom


end ArtinGalois.GaussianPrismHomotopy
