import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace FrobeniusFixedConstants

variable {K : Type} [Field K] {p : ℕ}

theorem pow_iter {R : Type} [Monoid R] {x : R} {a : ℕ} (h : x ^ (p ^ a) = x) :
    ∀ m : ℕ, x ^ (p ^ (a * m)) = x
  | 0 => by simp
  | m + 1 => by
    rw [Nat.mul_succ, pow_add, pow_mul, pow_iter h m, h]

theorem kSet_add (hp : p.Prime) (hc : CharP (HE.Cl K) p) {x y : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) : x + y ∈ HE.kSet (K := K) p := by
  have := hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [add_pow_char_pow, pow_iter hxa b, mul_comm, pow_iter hyb a]

theorem kSet_neg (hp : p.Prime) (hc : CharP (HE.Cl K) p) {x : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) : -x ∈ HE.kSet (K := K) p := by
  have := hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha, hxa⟩ := hx
  refine ⟨a, ha, ?_⟩
  have h1 : (-1 : HE.Cl K) ^ (p ^ a) = -1 := by
    rcases hp.eq_two_or_odd' with h2 | hodd
    · subst h2
      have : (-1 : HE.Cl K) = 1 := by
        rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two]
        exact CharTwo.two_eq_zero
      rw [this, one_pow]
    · exact (hodd.pow).neg_one_pow
  rw [neg_pow, h1, hxa, neg_one_mul]

theorem kSet_inv {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) : x⁻¹ ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  exact ⟨a, ha, by rw [inv_pow, hxa]⟩

theorem kSet_mul' {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) :
    x * y ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, pow_iter hxa b, mul_comm a b, pow_iter hyb a]

def kSub (hp : p.Prime) (hc : CharP (HE.Cl K) p) : Subfield (HE.Cl K) where
  carrier := HE.kSet (K := K) p
  mul_mem' := kSet_mul'
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' := kSet_add hp hc
  zero_mem' := ⟨1, le_rfl, by rw [pow_one, zero_pow hp.ne_zero]⟩
  neg_mem' := kSet_neg hp hc
  inv_mem' := fun _ hx => kSet_inv hx

theorem mem_kF (hp : p.Prime) (hc : CharP (HE.Cl K) p) {x : HE.Cl K} (hx : x ∈ kF (K := K) p) :
    x ∈ HE.kSet (K := K) p := by
  have : kF (K := K) p ≤ kSub hp hc := Subfield.closure_le.mpr (fun _ h => h)
  exact this hx


theorem iter_pow {R : Type} [Monoid R] (N : ℕ) (y : R) :
    ∀ m : ℕ, (fun x : R => x ^ (p ^ N))^[m] y = y ^ (p ^ (N * m))
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', iter_pow N y m, ← pow_mul, ← pow_add, Nat.mul_succ]

theorem root_mem (hp : p.Prime) (hc : CharP (HE.Cl K) p) (Q : Polynomial (HE.Cl K)) (hQ : Q ≠ 0)
    (hco : ∀ i, Q.coeff i ∈ HE.kSet (K := K) p) (y : HE.Cl K) (hy : Q.eval y = 0) :
    y ∈ HE.kSet (K := K) p := by
  classical
  have := hc
  have : Fact p.Prime := ⟨hp⟩
  choose n hn hcoef using hco
  set N : ℕ := ∏ i ∈ Finset.range (Q.natDegree + 1), n i with hN
  have hN1 : 1 ≤ N := by
    rw [hN, Nat.one_le_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _; have := hn i; omega
  let φ := iterateFrobenius (HE.Cl K) p N
  have hφ : ∀ x, φ x = x ^ (p ^ N) := fun x => iterateFrobenius_def p N x
  have hfix : Q.map φ = Q := by
    ext i
    rw [Polynomial.coeff_map, hφ]
    by_cases hi : i ≤ Q.natDegree
    · have hd : n i ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
      obtain ⟨m, hm⟩ := hd
      rw [hm, pow_iter (hcoef i) m]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_pow (pow_ne_zero _ hp.ne_zero)]
  have hroot : ∀ z, Q.eval z = 0 → Q.eval (φ z) = 0 := by
    intro z hz
    have : (Q.map φ).eval (φ z) = φ (Q.eval z) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rw [hfix] at this
    rw [this, hz, map_zero]
  have hall : ∀ m, Q.eval (φ^[m] y) = 0 := by
    intro m
    induction m with
    | zero => simpa using hy
    | succ m ih => rw [Function.iterate_succ_apply']; exact hroot _ ih
  have hfin : {z | Q.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hQ
  have : Finite {z | Q.IsRoot z} := hfin.to_subtype
  let f : ℕ → {z | Q.IsRoot z} := fun m => ⟨φ^[m] y, hall m⟩
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq' : φ^[a] y = φ^[b] y := congrArg Subtype.val heq
  have hinj : ∀ m, Function.Injective (φ^[m]) := fun m => Function.Injective.iterate φ.injective m
  have hφf : (⇑φ) = fun x : HE.Cl K => x ^ (p ^ N) := funext hφ
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have : φ^[b] y = φ^[a] (φ^[b - a] y) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [this] at heq'
    have h2 := (hinj a heq').symm
    rw [hφf, iter_pow] at h2
    exact ⟨N * (b - a), Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), h2⟩
  · have : φ^[a] y = φ^[b] (φ^[a - b] y) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [this] at heq'
    have h2 := hinj b heq'
    rw [hφf, iter_pow] at h2
    exact ⟨N * (a - b), Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), h2⟩

theorem isAlgClosed_constantField (hp : p.Prime) (hc : CharP (HE.Cl K) p) : IsAlgClosed (kF (K := K) p) := by
  apply IsAlgClosed.of_exists_root
  intro P hm _
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (P.map (kF (K := K) p).subtype) (by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible ‹_›).ne')
  have hP0 : P.map (kF (K := K) p).subtype ≠ 0 := Polynomial.map_ne_zero hm.ne_zero
  have hmem : y ∈ HE.kSet (K := K) p := root_mem hp hc _ hP0 (fun i => by
    rw [Polynomial.coeff_map]; exact mem_kF hp hc (P.coeff i).2) y hy
  refine ⟨⟨y, Subfield.subset_closure hmem⟩, ?_⟩
  apply (kF (K := K) p).subtype_injective
  rw [map_zero, ← hy, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (p := P) (kF (K := K) p).subtype ⟨y, _⟩).symm

theorem isAlgebraicOverFiniteField_constantField (hp : p.Prime) (hc : CharP (HE.Cl K) p) : PadicSections.V.IsAlgebraicOverFiniteField (kF (K := K) p) := by
  intro x
  obtain ⟨n, hn, hx⟩ := mem_kF hp hc x.2
  have hx' : x ^ (p ^ n) = x := Subtype.ext (by simpa using hx)
  have h1 : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X, Polynomial.monic_X_pow_sub (by
    rw [Polynomial.degree_X]; exact_mod_cast h1), ?_⟩
  simp [hx']

end FrobeniusFixedConstants
end HR
end G
end PadicSections
