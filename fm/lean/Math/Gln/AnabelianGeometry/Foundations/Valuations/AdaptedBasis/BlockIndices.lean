import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.CoordinateVanishing

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : ValuationSubring F}
  {S : Finset (ValuationSubring L)} {hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap F L) = A}
  {e : ValuationSubring L → ℕ}

def indexBlockNumber (x : TvI A S hS e) : ℕ := x.1.1.1 * (S.sup e + 1) + (S.sup e - indexLevel x)

def tvO (S : Finset (ValuationSubring L)) (e : ValuationSubring L → ℕ) (m : ℕ) : ValuationSubring L :=
  if h : m / (S.sup e + 1) < S.card then nthValuationRingAbove S ⟨m / (S.sup e + 1), h⟩ else ⊤

theorem indexLevel_le (x : TvI A S hS e) : indexLevel x ≤ S.sup e :=
  (Nat.le_of_lt x.2.1).trans (Finset.le_sup (f := e) (nthValuationRingAbove_mem S _))

theorem indexBlockNumber_div (x : TvI A S hS e) : indexBlockNumber x / (S.sup e + 1) = x.1.1.1 := by
  rw [indexBlockNumber, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt (by have := indexLevel_le x; omega), zero_add]

theorem tvO_indexBlockNumber (x : TvI A S hS e) : tvO S e (indexBlockNumber x) = indexValuationRing x := by
  rw [tvO, dif_pos (by rw [indexBlockNumber_div]; exact x.1.1.2)]
  congr 1
  exact Fin.ext (indexBlockNumber_div x)

theorem indexBlockNumber_eq {x y : TvI A S hS e} : indexBlockNumber x = indexBlockNumber y ↔ indexValuationRing x = indexValuationRing y ∧ indexLevel x = indexLevel y := by
  constructor
  · intro h
    have hk : x.1.1.1 = y.1.1.1 := by rw [← indexBlockNumber_div x, ← indexBlockNumber_div y, h]
    refine ⟨by rw [indexValuationRing, indexValuationRing]; congr 1; exact Fin.ext hk, ?_⟩
    have h2 := h
    rw [indexBlockNumber, indexBlockNumber, hk] at h2
    have := indexLevel_le x; have := indexLevel_le y
    omega
  · rintro ⟨h1, h2⟩
    have hk : x.1.1 = y.1.1 := nthValuationRingAbove_inj S h1
    rw [indexBlockNumber, indexBlockNumber, hk, h2]

theorem indexBlockNumber_lt {x k : TvI A S hS e} (h : indexBlockNumber x < indexBlockNumber k) : indexValuationRing k ≠ indexValuationRing x ∨ indexLevel k < indexLevel x := by
  by_cases hk : indexValuationRing k = indexValuationRing x
  · right
    have hk' : k.1.1.1 = x.1.1.1 := congrArg Fin.val (nthValuationRingAbove_inj S hk)
    rw [indexBlockNumber, indexBlockNumber, hk'] at h
    have := indexLevel_le x; have := indexLevel_le k
    omega
  · left; exact hk

end
