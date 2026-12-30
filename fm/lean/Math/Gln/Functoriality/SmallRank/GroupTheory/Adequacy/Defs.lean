import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.RegularNilpotentJordanForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.CocyclesModuloScalars
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q

section Vocab
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] {K : Type} [Field K]

def evalAt (g : Matrix ι ι K) (P : MvPolynomial (ι × ι) K) : K := eval (fun ij => g ij.1 ij.2) P
def zClosure (S : Set (GL ι K)) : Set (GL ι K) :=
  {g | ∀ P : MvPolynomial (ι × ι) K, (∀ s ∈ S, evalAt s.val P = 0) → evalAt g.val P = 0}
def IsDiagonalisableMatrix (g : Matrix ι ι K) : Prop := ∃ (X : GL ι K) (d : ι → K), g = X.val * Matrix.diagonal d * X⁻¹.val
def Unip (u : Matrix ι ι K) : Prop := IsNilpotent (u - 1)
def JordanC (G : Set (GL ι K)) : Prop :=
  ∀ g ∈ G, ∃ s ∈ G, ∃ u ∈ G, g = s * u ∧ s * u = u * s ∧ IsDiagonalisableMatrix s.val ∧ Unip u.val
def unipotentLog₃ (u : Matrix ι ι K) : Matrix ι ι K :=
  ∑ j ∈ Finset.range (Fintype.card ι), ((-1 : K) ^ j / ((j : K) + 1)) • (u - 1) ^ (j + 1)
def expN (x : Matrix ι ι K) : Matrix ι ι K :=
  ∑ j ∈ Finset.range (Fintype.card ι), ((j.factorial : K)⁻¹) • x ^ j
def expSeriesMatrix (y : Matrix ι ι K) : Matrix ι ι (PowerSeries K) :=
  Matrix.of fun i i' => PowerSeries.mk fun m => (m.factorial : K)⁻¹ * (y ^ m) i i'
def evalExpSeries (g y : Matrix ι ι K) (P : MvPolynomial (ι × ι) K) : PowerSeries K :=
  eval₂ PowerSeries.C (fun ij => (g.map PowerSeries.C * expSeriesMatrix y) ij.1 ij.2) P
def noriLieAlgebra (G : Set (GL ι K)) : Submodule K (Matrix ι ι K) :=
  Submodule.span K {x | ∃ u ∈ G, Unip u.val ∧ x = unipotentLog₃ u.val}
def unipotentGenerated (G : Set (GL ι K)) : Subgroup (GL ι K) := Subgroup.closure {u | u ∈ G ∧ Unip u.val}
def cosetP (g0 : GL ι K) (G : Set (GL ι K)) : Set (GL ι K) := (fun h => g0 * h) '' (unipotentGenerated G : Set (GL ι K))
def SpanAll (G : Set (GL ι K)) : Prop := Submodule.span K ((fun g : GL ι K => g.val) '' G) = ⊤
def coordS (S : Set (GL ι K)) : Set (ι × ι → K) := (fun g : GL ι K => fun ij => g.val ij.1 ij.2) '' S
def NormalisesSet (G0 S : Set (GL ι K)) : Prop := ∀ g ∈ G0, ∀ h ∈ S, g * h * g⁻¹ ∈ S
def IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K)) : Prop :=
  (∀ g ∈ G, g.val.toBlocks₂₁ = 0) ∧ Set.InjOn (fun g : GL (ι ⊕ τ) K => g.val.toBlocks₁₁) G
def pSet (G : Set (GL (ι ⊕ τ) K)) : Set (GL ι K) := {h | ∃ g ∈ G, h.val = g.val.toBlocks₁₁}
def pLin : Matrix (ι ⊕ τ) (ι ⊕ τ) K →ₗ[K] Matrix ι ι K where
  toFun x := x.toBlocks₁₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def affineBlockMatrix (g : Matrix ι ι K) (w : ι → K) : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K :=
  Matrix.fromBlocks g (Matrix.of fun i j => if j = 0 then w i else 0) 0 (Matrix.diagonal ![1, g.det⁻¹])
def affSet (G : Set (GL ι K)) (c : GL ι K → ι → K) : Set (GL (ι ⊕ Fin 2) K) :=
  {h | ∃ g ∈ G, h.val = affineBlockMatrix g.val (c g)}
def IsCoc (G : Set (GL ι K)) (c : GL ι K → ι → K) : Prop := ∀ g ∈ G, ∀ h ∈ G, c (g * h) = c g + g.val *ᵥ c h
def IsCob (G : Set (GL ι K)) (c : GL ι K → ι → K) : Prop := ∃ v, ∀ g ∈ G, c g = g.val *ᵥ v - v
def adMat {R : Type} [CommRing R] (g : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R :=
  Matrix.of fun a b => g a.1 b.1 * (if a.2 = b.2 then 1 else 0) - (if a.1 = b.1 then 1 else 0) * g b.2 a.2
def eigenspaceProjector₂ (d : ι → K) (μ : K) : Matrix ι ι K := by
  classical exact Matrix.diagonal fun i => if d i = μ then 1 else 0
def cenDim (d : ι → K) : ℕ := by
  classical exact (Finset.univ.filter fun a : ι × ι => d a.1 = d a.2).card
end Vocab

section Seq
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type} [Field K]
def upGrp (U : Ultrafilter ℕ) (π : (∀ j, k j) →+* K) (S : ∀ j, Set (GL ι (k j))) : Set (GL ι K) :=
  {h | (fun ij => h.val ij.1 ij.2) ∈ LarsenPinkRootElements.LarsenPinkInequality₂.st U π fun j => coordS (S j)}
def stGrp (U : Ultrafilter ℕ) (π : (∀ j, k j) →+* K) (S : ∀ j, Set (GL ι (k j))) : Set (ι × ι → K) :=
  LarsenPinkRootElements.LarsenPinkInequality₂.st U π fun j => coordS (S j)
def subgroupCardSeq (G : ∀ j, Subgroup (GL ι (k j))) : ℕ → ℝ := fun j => (Nat.card (G j) : ℝ)
def coordsG (G : ∀ j, Subgroup (GL ι (k j))) : ∀ j, Set (ι × ι → k j) := fun j => coordS (G j : Set (GL ι (k j)))
structure UltraproductFiniteGroups (U : Ultrafilter ℕ) (π : (∀ j, k j) →+* K) (G : ∀ j, Subgroup (GL ι (k j))) : Prop where
  up : LarsenPinkRootElements.IsUltraproduct U π
  fin : ∀ j, Finite (G j)
  det : ∀ j, ∀ g ∈ G j, g.val.det = 1
  big : Tendsto (subgroupCardSeq G) U atTop
def limitMatrix₃ (π : (∀ j, k j) →+* K) (g : ∀ j, GL ι (k j)) : Matrix ι ι K := Matrix.of fun i i' => π fun j => (g j).val i i'
end Seq

section Fin
variable {n l : ℕ} [Fact l.Prime]
def ActsIrreducibly₂ (H : Subgroup (GL (Fin n) (kl l))) : Prop :=
  ∀ V : Submodule (kl l) (Fin n → kl l), (∀ g ∈ H, ∀ v ∈ V, g.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
end Fin

end AutomorphyLifting.Q
