import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.Defs
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.DisjointProfiles
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.WeakGaussianDegrees

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

abbrev ProfileWithHeight : Type := PartitionProfile × ℝ

def Tail {O : Type} [CommRing O] (C : ℝ) (f : LabelledMatrixFun O ProfileWithHeight) : Prop :=
  ∀ g a, pairDegree f (frame g a) 0 ≤ C * laplace a

section Place

variable {O ι κ ρ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] {P : PlaceModule O}

open Classical in
def img (t : Matrix ρ κ O) (X : P.Sub κ) : P.Sub ρ :=
  if h : ∃ s : Matrix κ ρ O, t * s = 1 then X.mapSup t ((P.ball 0 ρ).infComap h.choose X)
  else P.ball 0 ρ

open Classical in
def onRows (ι : Type) (v : Matrix ρ κ O) : Matrix (ι × ρ) (ι × κ) O := (1 : Matrix ι ι O) ⊗ₖ v

def colPi {M : ValuedModule O} (E : κ → M.Sub ι) : M.Sub (ι × κ) :=
  Sub.pi ((Equiv.sigmaEquivProd κ ι).trans (.prodComm κ ι)) E

def op {L : Type*} [Lattice L] (s : Bool) (Z Y : L) : L := cond s (Z ⊔ Y) (Z ⊓ Y)

def mass (S : P.genericFibre.Sub ι) (s : Bool) : ℝ := cond s (card ι - dim S) (dim S)

variable {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f)

open Label in
def lat (w : PositivePrimitiveFormula O ProfileWithHeight ι) : hf.place.Sub ι := Premodule.toSub hf.premodule w

def cp (a : Fin 2) (X : hf.place.Sub ι) : hf.place.Sub ι := (hf.action.hom (.copy a)).app X

def evenSiteLattice (S : hf.place.genericFibre.Sub ι) (m : ℕ) : hf.place.Sub ι :=
  twist (-(m : ℝ)) (cp hf 0 (S.1 (2 * m)))

def side (s : Bool) (Z : hf.place.Sub ι) (p : ProfileWithHeight) : hf.place.Sub ι :=
  op s Z ((cp hf 1 (hf.lattice p)).pow ι)

def sideVol (s : Bool) (Z : hf.place.Sub ι) : LabelledMatrixFun O ProfileWithHeight := fun ρ _ _ _ v p =>
  val (img (onRows ι v) (colPi fun i => side hf s Z (p i))) - card ρ * val (side hf s Z 0)

def piece (S : hf.place.genericFibre.Sub ι) (s : Bool) : LabelledMatrixFun O ProfileWithHeight :=
  fun _ _ _ _ v p => limUnder (hyperfilter ℕ) fun m => sideVol hf s (evenSiteLattice hf S m) v p

def part (S : hf.place.genericFibre.Sub ι) (s : Bool) : LabelledMatrixFun O ProfileWithHeight :=
  fun _ _ _ _ v p => piece hf S s v p / mass S s

structure RayLaw (S : hf.place.genericFibre.Sub ι) : Prop where
  length : ∀ {κ : Type} [Fintype κ] (n : ℕ), ∀ Y ∈ Set.Icc (hf.place.ball n κ) (hf.place.ball 0 κ),
    val (meet hf.action.hom (S.1 n) Y) + n * (card ι * card κ) = dim S * (val Y + n * card κ)
  dim_meet : ∀ {κ : Type} [Fintype κ] (T : hf.place.genericFibre.Sub κ),
    dim (meet hf.action.genericFibre S T) = dim S * dim T

end Place

variable (K : Type) [Field K] [NumberField K] {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

structure Family : Type 1 where
  J : LabelledMatrixFun K ProfileWithHeight
  Δ : HeightOneSpectrum (𝓞 K) → LabelledMatrixFun (𝓞 (AlgebraicClosure K)) ProfileWithHeight
  thin : IsThinDegree J
  convex : ∀ 𝔭, IsConvexDegree (Δ 𝔭)
  hasOrderGE : ∀ 𝔭 (a : 𝓞 K), HasOrderGE (Δ 𝔭) (algebraMap _ _ a) (𝔭.ord (a : K))
  le : ∀ 𝔭 {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)}, v.mulVec.Surjective → ∀ p,
    Δ 𝔭 (v.mapAlgebraMap _) p ≤ J (v.mapAlgebraMap K) p

inductive Coord : Type 1
  | nu
  | glob {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (hv : v.mulVec.Surjective)
      (p : κ → ProfileWithHeight)
  | loc (𝔭 : HeightOneSpectrum (𝓞 K)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
      (v : Matrix ρ κ (𝓞 (AlgebraicClosure K))) (hv : v.mulVec.Surjective) (p : κ → ProfileWithHeight)

variable {K}

def coin : Site →₀ ℝ := .single (2, 0) √(4 / Real.log 2)

def nu {O : Type} [CommRing O] (f : LabelledMatrixFun O ProfileWithHeight) : ℝ :=
  pairDegree f (frame 1 (coin, 1)) 0 - pairDegree f (frame 1 (coin, 8)) 0 + 7

def size (v : Matrix ρ κ (𝓞 K)) : ℝ := ∑ j, Real.log (v.rowNorm j)

def defectOf (J : LabelledMatrixFun K ProfileWithHeight)
    (Δ : HeightOneSpectrum (𝓞 K) → LabelledMatrixFun (𝓞 (AlgebraicClosure K)) ProfileWithHeight)
    (P : Finset (HeightOneSpectrum (𝓞 K))) (v : Matrix ρ κ (𝓞 K)) (p : κ → ProfileWithHeight) : ℝ :=
  ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (J (v.mapAlgebraMap K) p - Δ 𝔭 (v.mapAlgebraMap _) p)

namespace Family

variable (X : Family K)

def coord : Coord K → ℝ
  | .nu => -nu X.J
  | @Coord.glob _ _ _ _ _ _ v _ p => X.J v p
  | @Coord.loc _ _ 𝔭 _ _ _ _ v _ p => X.Δ 𝔭 v p

instance instTopologicalSpace : TopologicalSpace (Family K) := .induced coord inferInstance

abbrev defect (P : Finset (HeightOneSpectrum (𝓞 K))) (v : Matrix ρ κ (𝓞 K)) (p : κ → ProfileWithHeight) : ℝ :=
  defectOf X.J X.Δ P v p

def Good : Prop := ∀ P {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  (u : Matrix ρ κ (𝓞 K)) p, X.defect P u.bordered p ≤ size u.bordered

def Tame : Prop := ∃ C : ℝ, ∀ P {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)},
  v.mulVec.Surjective → ∀ p, X.defect P v p ≤ size v + C * card κ

def Splits (t : ℝ) (X' X'' : Family K) : Prop :=
  ∀ τ, t * X'.coord τ + (1 - t) * X''.coord τ ≤ X.coord τ

def Rigid : Prop := ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ X' X'' : Family K, X'.Tame → X''.Tame →
  X.Splits t X' X'' → X'.coord = X.coord ∧ X''.coord = X.coord

def ray (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι) : X.thin.place.genericFibre.Sub ι :=
  w.eval (algebraMap _ K) X.thin.step

def rayAt (𝔭) (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι) : (X.convex 𝔭).place.genericFibre.Sub ι :=
  w.eval (algebraMap _ _) (X.convex 𝔭).step

structure IsProduct : Prop where
  good : X.Good
  nu_pos : 0 < nu X.J
  law : ∀ {ι : Type} [Fintype ι] (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι),
    RayLaw X.thin.toIsConvexDegree (X.ray w)
  lawAt : ∀ 𝔭 {ι : Type} [Fintype ι] (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι), RayLaw (X.convex 𝔭) (X.rayAt 𝔭 w)

theorem tail : Tail 1 X.J := fun g a => (X.thin.pairDegree_zero_le g a).trans_eq (one_mul _).symm

theorem tailAt (𝔭) : Tail 1 (X.Δ 𝔭) := fun g a => .trans (by
  simpa [pairDegree, fromCols_map] using
    X.le 𝔭 (1 : Matrix Unit Unit (𝓞 K)).bordered_mulVec_surjective
      (Sum.elim (fun _ => frame g a) fun _ => 0)) (X.tail g a)

variable {X} in
theorem Good.isThinFamily (h : X.Good) : IsThinFamily X.J X.Δ where
  __ := X.thin
  isConvexDegree := X.convex
  hasOrderGE := X.hasOrderGE
  le := X.le
  sum_defect_le P _ _ _ _ _ u p := by
    simpa [defectOf, size, fromCols_map, hadamardSize] using h P u p

end Family

variable (K) in
def Repair : Prop := ∀ X₀ : Family K, X₀.Tame → ∀ (F : Finset (Coord K)) (c : Coord K → ℝ),
  (∀ τ, 0 ≤ c τ) → ∃ Y : Family K, Y.Good ∧ ∑ τ ∈ F, c τ * Y.coord τ ≤ ∑ τ ∈ F, c τ * X₀.coord τ

variable (K) in
def HasProductModel : Prop :=
  ∃ A : AdelicModel K, DimensionsMultiply A.action ∧ (∀ 𝔭, LengthsMultiply (A.lattices 𝔭)) ∧
    (∀ (n : ℕ) 𝔭 ξ ζ a b,
      letI V θ c := (A.lattices 𝔭).lattice ((A.filtration (.ofCoeffs θ)).step c) n
      V (ξ + ζ) (a + b) ∈ Set.uIcc (V ξ a) (V ζ b)) ∧
    ∃ η : A.toGaussianModel.Definable → ℝ, η 0 = 0 ∧ (∀ S T, η (S + T) = η S + η T) ∧
      (∀ (g : LocalPerm) S, η (g • S) = η S) ∧
      ∀ S T x, GlobalLattices.IsBuiltFrom A.lattices (Set.range A.toGaussianModel.step)
        (GaussianModel.Definable.sub T) (GaussianModel.Definable.sub S) x → η T ≤ η S + x

end ExactProducts
