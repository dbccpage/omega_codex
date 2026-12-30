import Gln.ForMathlib.CommutativeAlgebra.WeightedNorm
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.ForMathlib.Polynomial.Multivariate.TotalDegree

open MvPolynomial Set

namespace Size

variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {S : Set R} {a b : R}

inductive IsSignedMonomialSum (S : Set R) : ℕ → ℕ → R → Prop
  | zero : IsSignedMonomialSum S 0 0 0
  | one : IsSignedMonomialSum S 1 0 1
  | neg {N d a} : IsSignedMonomialSum S N d a → IsSignedMonomialSum S N d (-a)
  | add {N N' d a b} : IsSignedMonomialSum S N d a → IsSignedMonomialSum S N' d b →
      IsSignedMonomialSum S (N + N') d (a + b)
  | mul_left {N d x a} : x ∈ S → IsSignedMonomialSum S N d a →
    IsSignedMonomialSum S N (d + 1) (x * a)
  | mono {N N' d d' a} : IsSignedMonomialSum S N d a → N ≤ N' → d ≤ d' →
    IsSignedMonomialSum S N' d' a

namespace IsSignedMonomialSum

variable {N N' d d' : ℕ}

theorem zero_of_le : IsSignedMonomialSum S N d 0 := zero.mono N.zero_le d.zero_le

theorem of_mem (ha : a ∈ S) : IsSignedMonomialSum S 1 1 a := by simpa using mul_left ha one

theorem sub (ha : IsSignedMonomialSum S N d a) (hb : IsSignedMonomialSum S N' d b) :
    IsSignedMonomialSum S (N + N') d (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

theorem mul (ha : IsSignedMonomialSum S N d a) (hb : IsSignedMonomialSum S N' d' b) :
    IsSignedMonomialSum S (N * N') (d + d') (a * b) := by
  induction ha with
  | zero => simpa using zero_of_le
  | one => simpa using hb
  | neg _ ih => simpa using ih.neg
  | add _ _ ih ih' => simpa [add_mul] using ih.add ih'
  | mul_left hx _ ih => simpa [mul_assoc, add_right_comm] using mul_left hx ih
  | mono _ hN hd ih => exact ih.mono (by gcongr) (by gcongr)

theorem sum {I : Finset ι} {n : ι → ℕ} {u : ι → R}
    (hu : ∀ i ∈ I, IsSignedMonomialSum S (n i) d (u i)) :
    IsSignedMonomialSum S (∑ i ∈ I, n i) d (∑ i ∈ I, u i) := by
  induction I using Finset.cons_induction with
  | empty => exact zero_of_le
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at hu
    simpa only [Finset.sum_cons] using hu.1.add (ih hu.2)

theorem intCast (n : ℤ) : IsSignedMonomialSum S n.natAbs 0 n := by
  have natCast (k : ℕ) : IsSignedMonomialSum S k 0 k := by
    simpa using sum (I := Finset.range k) fun _ _ => one (S := S)
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using natCast k
  · simpa using (natCast k).neg

theorem multiset_prod {m : Multiset R} (hm : ∀ x ∈ m, x ∈ S) :
    IsSignedMonomialSum S 1 m.card m.prod := by
  induction m using Multiset.induction with
  | empty => exact one
  | cons x m ih =>
    rw [Multiset.forall_mem_cons] at hm
    simpa using mul_left hm.1 (ih hm.2)

theorem pow_of_mem (ha : a ∈ S) (n : ℕ) : IsSignedMonomialSum S 1 n (a ^ n) := by
  simpa using multiset_prod (m := .replicate n a) fun _ hx => Multiset.eq_of_mem_replicate hx ▸ ha

theorem pow_mul_map (ha : IsSignedMonomialSum S N d a) {F : Type*} [FunLike F R R']
    [RingHomClass F R R'] (φ : F) {S' : Set R'} {q : R'} (hq : IsSignedMonomialSum S' N' d' q)
    (hS : ∀ x ∈ S, IsSignedMonomialSum S' N' d' (q * φ x)) :
    IsSignedMonomialSum S' (N * N' ^ d) (d * d') (q ^ d * φ a) := by
  induction ha with
  | zero => simpa using zero
  | one => simpa using one
  | neg _ ih => simpa using ih.neg
  | add _ _ ih ih' => simpa [add_mul, mul_add] using ih.add ih'
  | mul_left hx _ ih =>
    rw [map_mul]
    convert (hS _ hx).mul ih using 1 <;> ring
  | mono _ hN hd ih =>
    induction hd with
    | refl => exact ih.mono (by gcongr) le_rfl
    | step _ ih' => convert hq.mul ih' using 1 <;> simp only [Nat.succ_eq_add_one] <;> ring

theorem map {F : Type*} [FunLike F R R'] [RingHomClass F R R'] (φ : F) {S' : Set R'}
    (hN' : 0 < N') (hS : ∀ x ∈ S, IsSignedMonomialSum S' N' d' (φ x))
    (ha : IsSignedMonomialSum S N d a) :
    IsSignedMonomialSum S' (N * N' ^ d) (d * d') (φ a) := by
  simpa using ha.pow_mul_map φ (one.mono hN' d'.zero_le) (by simpa)

theorem map_of_degree_one {F : Type*} [FunLike F R R'] [RingHomClass F R R'] (φ : F) {S' : Set R'}
    (hS : ∀ x ∈ S, IsSignedMonomialSum S' 1 1 (φ x)) (ha : IsSignedMonomialSum S N d a) :
    IsSignedMonomialSum S' N d (φ a) := by
  simpa using ha.map φ one_pos hS

theorem exists_map_eq (φ : R →+* R') {a' : R'} (ha : IsSignedMonomialSum (φ '' S) N d a') :
    ∃ a, IsSignedMonomialSum S N d a ∧ φ a = a' := by
  induction ha with
  | zero => exact ⟨0, zero, map_zero φ⟩
  | one => exact ⟨1, one, map_one φ⟩
  | neg _ ih =>
    obtain ⟨a, ha, rfl⟩ := ih
    exact ⟨-a, ha.neg, map_neg φ a⟩
  | add _ _ ih ih' =>
    obtain ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩ := And.intro ih ih'
    exact ⟨a + b, ha.add hb, map_add φ a b⟩
  | mul_left hx _ ih =>
    obtain ⟨⟨x, mem, rfl⟩, a, ha, rfl⟩ := And.intro hx ih
    exact ⟨x * a, mul_left mem ha, map_mul φ x a⟩
  | mono _ hN hd ih =>
    obtain ⟨a, ha, rfl⟩ := ih
    exact ⟨a, ha.mono hN hd, rfl⟩

theorem mem_of_subset {A : Type*} [SetLike A R] [SubringClass A R] {B : A}
    (ha : IsSignedMonomialSum S N d a) (h : S ⊆ B) : a ∈ B := by
  induction ha <;> aesop

theorem totalDegree_le {U : Set (MvPolynomial τ R)} (hU : ∀ x ∈ U, x.totalDegree ≤ 1)
    {P : MvPolynomial τ R} (hP : IsSignedMonomialSum U N d P) : P.totalDegree ≤ d := by
  induction hP with
  | zero => simp
  | one => simp
  | neg _ ih => simpa using ih
  | add _ _ ih ih' => exact (totalDegree_add _ _).trans (max_le ih ih')
  | mul_left hx _ ih => exact (totalDegree_mul _ _).trans (by linarith [hU _ hx])
  | mono _ _ hd ih => exact ih.trans hd

theorem coeff {P : MvPolynomial τ R} (hP : IsSignedMonomialSum (C '' S ∪ range X) N d P)
    (m : τ →₀ ℕ) :
    IsSignedMonomialSum S N d (P.coeff m) := by
  classical
  induction hP generalizing m with
  | zero => exact zero
  | one =>
    rw [CompatibilityTheory.MvPolynomial.coeff_one]
    split_ifs
    exacts [one, zero_of_le]
  | neg _ ih => simpa using (ih m).neg
  | add _ _ ih ih' => simpa using (ih m).add (ih' m)
  | mul_left hx _ ih =>
    obtain ⟨c, hc, rfl⟩ | ⟨i, rfl⟩ := hx
    · simpa using mul_left hc (ih m)
    · rw [CompatibilityTheory.MvPolynomial.coeff_X_mul']
      split_ifs
      exacts [(ih _).mono le_rfl le_self_add, zero_of_le]
  | mono _ hN hd ih => exact (ih m).mono hN hd

theorem monomial {c : R} (hc : IsSignedMonomialSum S N d c) (m : τ →₀ ℕ) :
    IsSignedMonomialSum (C '' S ∪ range X) N (d + m.degree) (monomial m c) := by
  induction m using Finsupp.induction with
  | zero => exact hc.map_of_degree_one C fun x hx => of_mem (.inl ⟨x, hx, rfl⟩)
  | single_add i n m _ _ ih =>
    simpa [monomial_single_add, add_left_comm] using
      (pow_of_mem (mem_union_right _ (mem_range_self i)) n).mul ih

theorem seminorm_le_mul_pow {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] (ν : F)
    (one : ν 1 ≤ 1) {M : ℝ} (hM : 1 ≤ M)
    (hS : ∀ c ∈ S, ν c ≤ M) (ha : IsSignedMonomialSum S N d a) : ν a ≤ N * M ^ d := by
  induction ha with
  | zero => simp
  | one => simpa
  | neg _ ih => rwa [map_neg_eq_map]
  | add _ _ ih ih' => grw [map_add_le_add, ih, ih', Nat.cast_add, add_mul]
  | mul_left hx _ ih => grw [map_mul_le_mul, hS _ hx, ih, pow_succ', mul_left_comm]
  | mono _ hN hd ih => grw [ih, hN, hd]

end IsSignedMonomialSum

theorem isSignedMonomialSum_range_X {N d : ℕ} {P : MvPolynomial ι ℤ} :
    IsSignedMonomialSum (range X) N d P ↔
    P.totalDegree ≤ d ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ N := by
  refine ⟨fun h => ⟨h.totalDegree_le (by simp), ?_⟩, fun ⟨deg, norm⟩ => ?_⟩
  ·
    let ν : RingSeminorm (MvPolynomial ι ℤ) :=
      (normRingSeminorm ℤ).weighted 1 (fun _ ↦ zero_le_one) fun _ _ ↦ (one_mul 1).ge
    have monic (m) : ν (monomial m 1) ≤ 1 :=
      (RingSeminorm.weighted_single ..).trans_le (mul_one ‖(1 : ℤ)‖ ▸ norm_one.le)
    have norm_le : ∑ a ∈ P.support, ‖P.coeff a‖ * 1 ≤ N * 1 ^ d :=
      h.seminorm_le_mul_pow ν (monic 0) le_rfl (forall_mem_range.2 fun _ ↦ monic _)
    simpa [← Nat.cast_le (α := ℝ), Int.norm_eq_abs] using norm_le
  have term (m) (hm : m ∈ P.support) :
      IsSignedMonomialSum (range X) (P.coeff m).natAbs d (monomial m (P.coeff m)) := by
    have coefficient : IsSignedMonomialSum (∅ : Set ℤ) (P.coeff m).natAbs 0 (P.coeff m) :=
      .intCast _
    have degree_le : m.degree ≤ d := (le_totalDegree hm).trans deg
    simpa using (coefficient.monomial m).mono le_rfl ((zero_add _).trans_le degree_le)
  simpa using (IsSignedMonomialSum.sum term).mono norm le_rfl

theorem isSignedMonomialSum_range {N d : ℕ} {x : ι → R} :
    IsSignedMonomialSum (range x) N d a ↔ ∃ P : MvPolynomial ι ℤ,
      (P.totalDegree ≤ d ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ N) ∧ aeval x P = a := by
  have image : (aeval (R := ℤ) x).toRingHom '' range X = range x := by
    simp [← range_comp, Function.comp_def]
  constructor
  · intro ha
    rw [← image] at ha
    obtain ⟨P, hP, value⟩ := ha.exists_map_eq _
    exact ⟨P, isSignedMonomialSum_range_X.1 hP, value⟩
  · rintro ⟨P, hP, rfl⟩
    exact (isSignedMonomialSum_range_X.2 hP).map_of_degree_one _
      (forall_mem_range.2 fun i => .of_mem ⟨i, (aeval_X x i).symm⟩)

end Size
