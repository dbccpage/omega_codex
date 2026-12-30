import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.Limit
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.PairDegree
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.KroneckerRowNorms

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

structure Loc (K : Type) [Field K] : Type 1 where
  O : Type
  [ring : CommRing O]
  σ : 𝓞 K →+* O
  f : LabelledMatrixFun O ProfileWithHeight
  hf : IsConvexDegree f
  c : ℕ
  c_ne : c ≠ 0

attribute [instance] Loc.ring

variable {K V ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]

abbrev Loc.read (L : Loc K) (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι) : PositivePrimitiveFormula L.O ProfileWithHeight ι where
  label j := (L.c : ℝ≥0) • w.label j
  eqn := w.eqn.map L.σ
  out := w.out.map L.σ
  onto e y := by
    obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_map L.σ (PositivePrimitiveFormula.surjective_rows (w := w))
      (Sum.elim e y)
    rw [fromRows_map, fromRows_mulVec] at hx
    exact ⟨x, funext fun i => congrFun hx (.inl i), funext fun i => congrFun hx (.inr i)⟩

def cost (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι) : ℝ := card w.Var + w.eqn.hadamardSize

variable (L : V → Loc K)

abbrev LatticeTuple (ι : Type) [Fintype ι] : Type 1 := ∀ v, (L v).hf.place.Sub ι

def Near (C : ℝ) (r : ι → ℝ) : Set (LatticeTuple L ι) :=
  closure {A | ∃ w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι, cost w ≤ C ∧ (∀ i, w.out.rowNorm i ≤ r i) ∧
    ∀ v, A v = lat (L v).hf ((L v).read w)}

def Bdd {I : Type} (F : I → LatticeTuple L ι) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ i, F i ∈ Near L C fun _ => C

def RayBdd (S : ∀ v, (L v).hf.place.genericFibre.Sub ι) : Prop :=
  Bdd L fun (q : ℝ × ℕ) v => twist ((L v).c * q.1) (cp (L v).hf 0 ((S v).1 ((L v).c * q.2)))

abbrev Family.degreeAtScale (X : Family K) (n : ℕ) : Loc K :=
  ⟨K, algebraMap _ _, X.J, X.thin.toIsConvexDegree, n + 1, n.succ_ne_zero⟩

abbrev Family.locAt (X : Family K) (𝔭 : HeightOneSpectrum (𝓞 K)) : Loc K :=
  ⟨𝓞 (AlgebraicClosure K), algebraMap _ _, X.Δ 𝔭, X.convex 𝔭, 0 + 1, Nat.succ_ne_zero 0⟩

abbrev Family.locs (X : Family K) : Option (HeightOneSpectrum (𝓞 K)) → Loc K
  | none => X.degreeAtScale 0
  | some 𝔭 => X.locAt 𝔭

abbrev Family.tup (X : Family K) (A : X.thin.place.Sub ι) (B : ∀ 𝔭, (X.convex 𝔭).place.Sub ι) :
    LatticeTuple X.locs ι
  | none => A
  | some 𝔭 => B 𝔭

section Place

variable {O : Type} [CommRing O] {P : PlaceModule O}

def arr (s : Bool) (Z : P.Sub ι) (v : Matrix ρ κ O) (A : κ → P.Sub Unit) : P.Sub (ι × ρ) :=
  img (onRows ι v) (colPi fun i => op s Z ((A i).pow ι))

def relativeLogVolume (s : Bool) (Z : P.Sub ι) (v : Matrix ρ κ O) (A : κ → P.Sub Unit) : ℝ :=
  val (arr s Z v A) - card ρ * val (op s Z (P.ball 0 ι))

def clamp (c : ℕ) (A : P.Sub ι) : P.Sub ι := P.ball (-(c : ℝ)) ι ⊓ A ⊔ P.ball c ι

open Classical in
def colDiag (ι : Type) (a : ρ → O) : Matrix (ι × ρ) (ι × ρ) O := diagonal fun x => a x.2

def filler {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f) (S : hf.place.genericFibre.Sub ι)
    (s : Bool) (c t : ℕ) : hf.place.Sub ι := cond s (evenSiteLattice hf S (c + t + t)) (hf.place.ball c ι)

end Place

end ExactProducts
