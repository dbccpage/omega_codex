import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.Devissage
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

variable (C) in
def nrm (w : weil K) : C := algebraMap _ C (mono 1 (recip w))

structure IsOrd (V : MatRep K.fixingSubgroup ν C) (h : ν → ℤ) : Prop where
  cont : Continuous V
  gap : Pairwise fun i j => 2 ≤ |h i - h j|
  tri : ∀ g i j, h i < h j → V g i j = 0
  wt : ∀ w : weil K, deg w.1 = 0 → ∀ i, V (weilToGalois w) i i = nrm C w ^ h i

def V2 (V : K.fixingSubgroup → Matrix ν ν C) (l : ν) (k : ℤ) : Prop :=
  ∃ x : ν → Per p C, (∀ w i, ∑ j, V (weilToGalois w) i j • w.1 • x j = (V (weilToGalois w) l l * nrm C w ^ k) • x i) ∧
    ∀ w : Weil p, ∃ i, fontaineMap (w • x i) ≠ 0

variable (C) in
def IsCts {X : Type} [TopologicalSpace X] (f : X → S) : Prop := ∀ l : S →ₗ[C] C, Continuous fun x => l (f x)

variable (C S) in
def periodTensorAction (w : Weil p) : S ⊗[C] Per p C →ₐ[S] S ⊗[C] Per p C := Crys.CrystallineLifts.tm S (MulSemiringAction.toAlgHom C _ w)

variable (C) in
def HasPeriod (W : K.fixingSubgroup → Matrix ν ν S) : Prop :=
  ∃ (k : ℕ) (X : ν → S ⊗[C] Per p C), (∀ w i, ∑ j, W (weilToGalois w) i j • periodTensorAction C S w.1 (X j) = nrm C w ^ k • X i) ∧
    ∃ (r : S →ₐ[C] C) (i : ν), Crys.CrystallineLifts.co r.toLinearMap (X i) ≠ 0

variable (C) in
structure IsTrue {N : ℕ} (U : MatRep K.fixingSubgroup (Fin (N + 1)) S) (δ : Fin (N + 1) → K.fixingSubgroup →* Sˣ)
    (χ : K.fixingSubgroup → S) : Prop where
  det : ∀ g, (U g).det = χ g * ∏ i, (δ i g : S)
  period : ∀ i ≠ Fin.last N, HasPeriod C (U.dual.twist (δ i))

end ArtinAllFields.EF.LocalAtP
