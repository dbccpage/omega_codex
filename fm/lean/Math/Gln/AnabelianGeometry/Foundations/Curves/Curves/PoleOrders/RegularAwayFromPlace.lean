import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.DistinctValues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.Basic

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def RegularAwayFromPlace {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (P : HPlace L FL) :
    Set FL :=
  {f | ∀ V : HPlace L FL, V ≠ P → f ∈ V.1}

structure SinglePoleData (L FL : Type u) [Field L] [Field FL] [Algebra L FL] : Type u where
  P : HPlace L FL
  t : FL
  x : FL
  m : ℕ
  t0 : P.1.valuation t ≠ 0
  t1 : P.1.valuation t < 1
  disc : ∀ f : FL, f ≠ 0 → ∃ k : ℤ, P.1.valuation f = P.1.valuation t ^ k
  res : ∀ z ∈ P.1, ∃ c : L, P.1.valuation (z - algebraMap L FL c) < 1
  const : ∀ f : FL, (∀ V : HPlace L FL, f ∈ V.1) → f ∈ Set.range (algebraMap L FL)
  xA : x ∈ RegularAwayFromPlace P
  vx : P.1.valuation x = P.1.valuation t ^ (-((m + 1 : ℕ) : ℤ))
  frac : ∀ f : FL, ∃ y ∈ Algebra.adjoin L ({x} : Set FL), y ≠ 0 ∧ y * f ∈ RegularAwayFromPlace P

variable {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (C : SinglePoleData L FL)

namespace SinglePoleData

theorem add_mem {f g : FL} (hf : f ∈ RegularAwayFromPlace C.P) (hg : g ∈ RegularAwayFromPlace C.P) :
    f + g ∈ RegularAwayFromPlace C.P := fun V hV => V.1.add_mem _ _ (hf V hV) (hg V hV)

theorem mul_mem {f g : FL} (hf : f ∈ RegularAwayFromPlace C.P) (hg : g ∈ RegularAwayFromPlace C.P) :
    f * g ∈ RegularAwayFromPlace C.P := fun V hV => V.1.mul_mem _ _ (hf V hV) (hg V hV)

theorem neg_mem {f : FL} (hf : f ∈ RegularAwayFromPlace C.P) : -f ∈ RegularAwayFromPlace C.P :=
  fun V hV => V.1.neg_mem _ (hf V hV)

theorem sub_mem {f g : FL} (hf : f ∈ RegularAwayFromPlace C.P) (hg : g ∈ RegularAwayFromPlace C.P) :
    f - g ∈ RegularAwayFromPlace C.P := by
  rw [sub_eq_add_neg]; exact C.add_mem hf (C.neg_mem hg)

theorem alg_mem (c : L) : algebraMap L FL c ∈ RegularAwayFromPlace C.P := fun V _ => V.2.1 c

theorem one_mem : (1 : FL) ∈ RegularAwayFromPlace C.P := by
  simpa using C.alg_mem 1

theorem pow_mem {f : FL} (hf : f ∈ RegularAwayFromPlace C.P) (n : ℕ) : f ^ n ∈ RegularAwayFromPlace C.P :=
  fun V hV => V.1.pow_mem (hf V hV) n

theorem smul_mem {f : FL} (hf : f ∈ RegularAwayFromPlace C.P) (c : L) : c • f ∈ RegularAwayFromPlace C.P := by
  rw [Algebra.smul_def]; exact C.mul_mem (C.alg_mem c) hf

def placeSubalgebra₄ (V : HPlace L FL) : Subalgebra L FL :=
  { V.1.toSubring with algebraMap_mem' := V.2.1 }

theorem adj_mem {y : FL} (hy : y ∈ Algebra.adjoin L ({C.x} : Set FL)) :
    y ∈ RegularAwayFromPlace C.P := by
  intro V hV
  have h : Algebra.adjoin L ({C.x} : Set FL) ≤ placeSubalgebra₄ V :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (C.xA V hV))
  exact h hy

theorem int_mem {f : FL} (hf : IsIntegral (Algebra.adjoin L ({C.x} : Set FL)) f) :
    f ∈ RegularAwayFromPlace C.P := by
  intro V hV
  obtain ⟨p, hp, hpf⟩ := hf
  let S := Algebra.adjoin L ({C.x} : Set FL)
  have hS : ∀ s ∈ S, s ∈ V.1 := fun s hs => C.adj_mem hs V hV
  let φ : S →+* V.1 := Subring.inclusion (show S.toSubring ≤ V.1.toSubring from fun s hs => hS s hs)
  have hV : IsIntegral V.1 f := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap V.1 FL).comp φ = algebraMap S FL := by ext; rfl
    rw [e]; exact hpf
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V.1) (K := FL)).1 hV
  exact y.2

theorem cval {c : L} (hc : c ≠ 0) : C.P.1.valuation (algebraMap L FL c) = 1 :=
  PadicSections.K.valuation_const_eq_one₆ C.P hc

theorem const_of_le {f : FL} (hf : f ∈ RegularAwayFromPlace C.P) (h : C.P.1.valuation f ≤ 1) :
    ∃ c : L, f = algebraMap L FL c := by
  have hP : f ∈ C.P.1 := (C.P.1.valuation_le_one_iff f).1 h
  obtain ⟨c, hc⟩ := C.const f (fun V => by
    by_cases hV : V = C.P
    · subst hV; exact hP
    · exact hf V hV)
  exact ⟨c, hc.symm⟩

theorem nonneg {f : FL} (hf : f ∈ RegularAwayFromPlace C.P) (h0 : f ≠ 0) :
    ∃ k : ℕ, C.P.1.valuation f = C.P.1.valuation C.t ^ (-(k : ℤ)) := by
  obtain ⟨k, hk⟩ := C.disc f h0
  refine ⟨(-k).toNat, ?_⟩
  by_cases hk0 : 0 < k
  · exfalso
    have hle : C.P.1.valuation f ≤ 1 := by
      rw [hk, ← zpow_zero (C.P.1.valuation C.t)]
      exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one₂ C.t0 C.t1).2 hk0.le
    obtain ⟨c, rfl⟩ := C.const_of_le hf hle
    have hc : c ≠ 0 := by rintro rfl; exact h0 (map_zero _)
    rw [C.cval hc, ← zpow_zero (C.P.1.valuation C.t)] at hk
    have := zpow_inj_of_ne_zero_of_lt_one₂ C.t0 C.t1 hk
    omega
  · rw [hk]; congr 1; omega

end SinglePoleData

end V
end PadicSections

namespace PadicSections
namespace V

open B

variable {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (C : SinglePoleData L FL)

namespace SinglePoleData

theorem t_ne : C.t ≠ 0 := by
  intro h; apply C.t0; rw [h, map_zero]

theorem classes (i : Fin (C.m + 1)) : ∃ k : ℕ, k % (C.m + 1) = i ∧
    ∃ f ∈ RegularAwayFromPlace C.P, f ≠ 0 ∧ C.P.1.valuation f = C.P.1.valuation C.t ^ (-(k : ℤ)) := by
  obtain ⟨y, hyS, hy0, hyt⟩ := C.frac C.t
  have hyA := C.adj_mem hyS
  have hyt0 : y * C.t ≠ 0 := mul_ne_zero hy0 C.t_ne
  obtain ⟨p, hp⟩ := C.nonneg hyA hy0
  obtain ⟨q, hq⟩ := C.nonneg hyt hyt0
  have hpq : (p : ℤ) = q + 1 := by
    rw [map_mul, hp, ← zpow_add_one₀ C.t0] at hq
    have := zpow_inj_of_ne_zero_of_lt_one₂ C.t0 C.t1 hq
    omega
  have hi : (i : ℕ) ≤ C.m + 1 := i.2.le
  refine ⟨(C.m + 1) * q + i, ?_, (y * C.t) ^ (C.m + 1 - i) * y ^ (i : ℕ),
    C.mul_mem (C.pow_mem hyt _) (C.pow_mem hyA _),
    mul_ne_zero (pow_ne_zero _ hyt0) (pow_ne_zero _ hy0), ?_⟩
  · rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt i.2
  · rw [map_mul, map_pow, map_pow, hq, hp, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul, ← zpow_add₀ C.t0]
    congr 1
    push_cast [Nat.cast_sub hi]
    rw [hpq]
    ring

end SinglePoleData

end V
end PadicSections
