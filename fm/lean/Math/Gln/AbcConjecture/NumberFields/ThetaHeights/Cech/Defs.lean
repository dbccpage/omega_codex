module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Cech

open MvPolynomial

variable {ι : Type*} {B : Type*} [CommRing B]

abbrev MvLaurent (ι : Type*) (B : Type*) [CommRing B] := AddMonoidAlgebra B (ι → ℤ)

def exponentCast (ι : Type*) : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def toMvLaurent (ι : Type*) (B : Type*) [CommRing B] : MvPolynomial ι B →+* MvLaurent ι B :=
  AddMonoidAlgebra.mapDomainRingHom B (exponentCast ι)

def LivesOn (J : Finset ι) (f : MvLaurent ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∀ i ∉ J, 0 ≤ a i

def IsHomogeneousOf [Fintype ι] (m : ℤ) (f : MvLaurent ι B) : Prop :=
  ∀ a ∈ f.coeff.support, ∑ i, a i = m

structure IsCechCochain {κ : Type*} (n : ℕ) (c : Finset ι → κ → MvLaurent ι B) : Prop where
  card_eq : ∀ J, c J ≠ 0 → J.card = n
  livesOn : ∀ J l, LivesOn J (c J l)

def IsHomogeneousCochain [Fintype ι] {κ : Type*} (μ : κ → ℤ)
    (c : Finset ι → κ → MvLaurent ι B) : Prop :=
  ∀ J l, IsHomogeneousOf (μ l) (c J l)

def cechDiff [LinearOrder ι] {M : Type*} [AddCommGroup M] (c : Finset ι → M) (J : Finset ι) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • c (J.erase j)

structure GradedFreeComplex (ι : Type*) (B : Type*) [CommRing B] where
  rank : ℕ → ℕ
  twist : (j : ℕ) → Fin (rank j) → ℤ
  diff : (j : ℕ) → Matrix (Fin (rank j)) (Fin (rank (j + 1))) (MvPolynomial ι B)
  homogeneous : ∀ j k l, diff j k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = twist (j + 1) l - twist j k ∧ (diff j k l).IsHomogeneous n
  diff_mul_diff : ∀ j, diff j * diff (j + 1) = 0

namespace GradedFreeComplex

variable (C : GradedFreeComplex ι B)

def applyDiff (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → MvLaurent ι B) :
    Finset ι → Fin (C.rank j) → MvLaurent ι B :=
  fun J => ((C.diff j).map (toMvLaurent ι B)).mulVec (c J)

def degrees (j : ℕ) (m : ℤ) : Fin (C.rank j) → ℤ := fun l => m - C.twist j l

def piece (j : ℕ) (d : ℤ) : Submodule B (Fin (C.rank j) → MvPolynomial ι B) :=
  Submodule.pi Set.univ fun l =>
    if 0 ≤ d - C.twist j l then homogeneousSubmodule ι B (d - C.twist j l).toNat else ⊥

def baseChange {B' : Type*} [CommRing B'] (φ : B →+* B') : GradedFreeComplex ι B' where
  rank := C.rank
  twist := C.twist
  diff j := (C.diff j).map (MvPolynomial.map φ)
  homogeneous j k l h := by
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l (fun h0 => h (by simp [h0]))
    exact ⟨n, hn, hh.map φ⟩
  diff_mul_diff j := by
    rw [← Matrix.map_mul, C.diff_mul_diff, Matrix.map_zero _ (map_zero _)]

def ExactFrom (j : ℕ) (d₀ : ℤ) : Prop :=
  ∀ d, d₀ ≤ d → ∀ v ∈ C.piece (j + 1) d, (C.diff j).mulVec v = 0 →
    ∃ u, (C.diff (j + 1)).mulVec u = v

abbrev graded (d : ℤ) : Type _ :=
  C.piece 0 d ⧸ (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
    (C.piece 0 d).subtype

variable [Fintype ι] [LinearOrder ι]

def CechExactAt (q n : ℕ) (m : ℤ) : Prop :=
  ∀ (c : Finset ι → Fin (C.rank q) → MvLaurent ι B)
    (e : Finset ι → Fin (C.rank (q + 1)) → MvLaurent ι B),
    IsCechCochain n c → IsHomogeneousCochain (C.degrees q m) c → IsCechCochain (n + 1) e →
      cechDiff c = C.applyDiff q e →
      ∃ (b : Finset ι → Fin (C.rank q) → MvLaurent ι B)
        (f : Finset ι → Fin (C.rank (q + 1)) → MvLaurent ι B),
        IsCechCochain (n - 1) b ∧ IsHomogeneousCochain (C.degrees q m) b ∧
        IsCechCochain n f ∧ IsHomogeneousCochain (C.degrees (q + 1) m) f ∧
        c = cechDiff b + C.applyDiff q f

end GradedFreeComplex

open Classical in
def nonnegVertex (i₀ : ι) (a : ι → ℤ) : ι :=
  if h : ∃ i, 0 ≤ a i then h.choose else i₀

def coneHomotopy [Fintype ι] [LinearOrder ι] {κ : Type*} (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → MvLaurent ι B) : Finset ι → κ → MvLaurent ι B :=
  fun K l => AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset (Finset.univ.biUnion fun i => (c (insert i K) l).coeff.support)
      (fun a => if vertex a ∈ K then 0 else
        (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a)
      (by
        intro a ha
        by_cases hv : vertex a ∈ K
        · simp [hv] at ha
        · simp only [hv, ↓reduceIte] at ha
          exact Finset.mem_biUnion.2 ⟨vertex a, Finset.mem_univ _,
            Finsupp.mem_support_iff.2 fun h0 => ha (by simp [h0])⟩)

end AbcNumberFields.ThetaHeights.Cech
