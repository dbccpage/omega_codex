import Mathlib
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.Coordinates.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain
open ArtinSoluble.Z.K (padicEmb idem psi Induces)
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X

def HeadBases : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (N : ℕ),
  Nonempty (Bases k K (Fin (Module.finrank k (SquareMatrix₂ N K))) N)

def HeadAbove : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  (P : Set (RamanujanSelberg.Pl k)), P.Finite → (above K P).Finite

def HeadInduces : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) (w : RamanujanSelberg.Pl K),
  Induces ι σ w → Induces ι (σ.comp (algebraMap k K)) (w.under (𝓞 k))

def HeadUp : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
  Continuous (up k K) ∧ (∀ x : k, up k K (algebraMap k _ x) = algebraMap K _ (algebraMap k K x)) ∧
  (∀ x y, up k K (x * y) = up k K x * up k K y) ∧ ∀ P : Set (RamanujanSelberg.Pl k), up k K (idem P) = idem (above K P)

def HeadPadicUp : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) (x : ArtinGalois.Z.FiniteAdeles₈ k),
  padicEmb ι σ (up k K x) = padicEmb ι (σ.comp (algebraMap k K)) x

def HeadLin : Prop := ∀ (k K n : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Fintype n]
  [DecidableEq n] (N : ℕ) (b : Module.Basis n k (SquareMatrix₂ N K)),
  (∀ (c : ArtinGalois.Z.FiniteAdeles₈ k) x, lin b (c • x) = up k K c • lin b x) ∧
  (∀ l : SquareMatrix₂ N K, (lin b fun i => algebraMap k _ (b.repr l i)) = l.map (algebraMap K _)) ∧ IsHomeomorph (lin b)

def HeadPsiLin : Prop := ∀ (k K n : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Fintype n]
  [DecidableEq n] (N : ℕ) (B : Bases k K n N) (u l : n → ArtinGalois.Z.FiniteAdeles₈ k),
  psi K (lin B.d u * lin B.b l).trace = psi k (u ⬝ᵥ l)

def HeadPt : Prop := ∀ (k K n : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Fintype n]
  [DecidableEq n] (N : ℕ) (B : Bases k K n N) (P : Set (RamanujanSelberg.Pl k)),
  IsHomeomorph (B.pt P) ∧ ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) (w : RamanujanSelberg.Pl K), Induces ι σ w →
    ∀ x r s, padicEmb ι σ (B.pt P x r s) =
      ∑ i, ι (σ ((if w ∈ above K P then B.d else B.b) i r s)) * padicEmb ι (σ.comp (algebraMap k K)) (x i)

end ArtinAllFieldsProofs.Z.X
