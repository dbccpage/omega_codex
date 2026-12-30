import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
section

open scoped Classical
open Polynomial Finset

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank

section
variable {K : Type} [Field K] [IsAlgClosed K]

abbrev RootsOfUnityFinset₃ (K : Type) [Field K] (n : ℕ) : Finset K := nthRootsFinset n (1 : K)

omit [IsAlgClosed K] in
theorem mem_rootsOfUnityFinset_iff₂ {n : ℕ} (hn : 0 < n) {x : K} : x ∈ RootsOfUnityFinset₃ K n ↔ x ^ n = 1 := mem_nthRootsFinset hn 1

omit [IsAlgClosed K] in
theorem ne_zero_of_mem_rootsOfUnityFinset₂ {n : ℕ} (hn : 0 < n) {x : K} (h : x ∈ RootsOfUnityFinset₃ K n) : x ≠ 0 := by
  rintro rfl
  have := (mem_rootsOfUnityFinset_iff₂ hn).1 h
  rw [zero_pow hn.ne'] at this
  exact zero_ne_one this

theorem exists_prim {n : ℕ} (hn : (n : K) ≠ 0) : ∃ ζ : K, IsPrimitiveRoot ζ n := by
  have : NeZero (n : K) := ⟨hn⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot K n

theorem card_rootsOfUnityFinset₂ {n : ℕ} (hn : (n : K) ≠ 0) : (RootsOfUnityFinset₃ K n).card = n := by
  obtain ⟨ζ, h⟩ := exists_prim hn
  exact h.card_nthRootsFinset

theorem card_fib {n m : ℕ} (hn : 0 < n) (hm : (m : K) ≠ 0) {y : K} (hy : y ∈ RootsOfUnityFinset₃ K n) :
    ((RootsOfUnityFinset₃ K (n * m)).filter (fun u => u ^ m = y)).card = m := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hnm : 0 < n * m := Nat.mul_pos hn hm0
  have hy0 := ne_zero_of_mem_rootsOfUnityFinset₂ hn hy
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq y hm0
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0.ne'] at hv
    exact hy0 hv.symm
  have : (RootsOfUnityFinset₃ K (n * m)).filter (fun u => u ^ m = y) = (RootsOfUnityFinset₃ K m).image (fun w => v * w) := by
    ext u
    simp only [mem_filter, mem_image, mem_rootsOfUnityFinset_iff₂ hnm, mem_rootsOfUnityFinset_iff₂ hm0]
    constructor
    · rintro ⟨-, hu⟩
      refine ⟨u / v, ?_, by field_simp⟩
      rw [div_pow, hu, hv, div_self hy0]
    · rintro ⟨w, hw, rfl⟩
      have h1 : (v * w) ^ m = y := by rw [mul_pow, hv, hw, mul_one]
      refine ⟨?_, h1⟩
      rw [mul_comm n m, pow_mul, h1]
      exact (mem_rootsOfUnityFinset_iff₂ hn).1 hy
  rw [this, card_image_of_injective _ (mul_right_injective₀ hv0), card_rootsOfUnityFinset₂ hm]

omit [IsAlgClosed K] in
theorem pow_mem_rootsOfUnityFinset₂ {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {u : K} (h : u ∈ RootsOfUnityFinset₃ K (n * m)) :
    u ^ m ∈ RootsOfUnityFinset₃ K n := by
  rw [mem_rootsOfUnityFinset_iff₂ hn, ← pow_mul, mul_comm]
  exact (mem_rootsOfUnityFinset_iff₂ (Nat.mul_pos hn hm)).1 h

theorem sum_pow_pi {ι B : Type} [Fintype ι] [DecidableEq ι] [Semiring B] {n m : ℕ} (hn : 0 < n)
    (hm : (m : K) ≠ 0) (g : (ι → K) → B) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => RootsOfUnityFinset₃ K (n * m)), g (fun i => x i ^ m) =
      ((m ^ Fintype.card ι : ℕ) : B) * ∑ y ∈ Fintype.piFinset (fun _ : ι => RootsOfUnityFinset₃ K n), g y := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hmaps : ∀ x ∈ Fintype.piFinset (fun _ : ι => RootsOfUnityFinset₃ K (n * m)),
      (fun i => x i ^ m) ∈ Fintype.piFinset (fun _ : ι => RootsOfUnityFinset₃ K n) := fun x hx =>
    Fintype.mem_piFinset.2 fun i => pow_mem_rootsOfUnityFinset₂ hn hm0 (Fintype.mem_piFinset.1 hx i)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hf : (Fintype.piFinset (fun _ : ι => RootsOfUnityFinset₃ K (n * m))).filter (fun x => (fun i => x i ^ m) = y) =
      Fintype.piFinset (fun i : ι => (RootsOfUnityFinset₃ K (n * m)).filter (fun u => u ^ m = y i)) := by
    ext x
    simp only [mem_filter, Fintype.mem_piFinset, funext_iff]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have hc : ((Fintype.piFinset (fun _ : ι => RootsOfUnityFinset₃ K (n * m))).filter
      (fun x => (fun i => x i ^ m) = y)).card = m ^ Fintype.card ι := by
    rw [hf, Fintype.card_piFinset]
    rw [Finset.prod_congr rfl (fun i _ => card_fib hn hm (Fintype.mem_piFinset.1 hy i))]
    simp
  rw [Finset.sum_congr rfl (g := fun _ => g y)
    (fun x hx => by rw [(mem_filter.1 hx).2]), Finset.sum_const, hc, nsmul_eq_mul]
end

section split
variable {K B : Type} [AddCommMonoid B]

theorem sum_pi_cons {n : ℕ} (A : Finset K) (f : (Fin (n + 1) → K) → B) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => A), f x =
      ∑ a ∈ A, ∑ x ∈ Fintype.piFinset (fun _ : Fin n => A), f (Fin.cons a x) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (x 0, Fin.tail x)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have := Fintype.mem_piFinset.1 hx
    simp only [mem_product, Fintype.mem_piFinset]
    exact ⟨this 0, fun i => this i.succ⟩
  · rintro ⟨a, x⟩ h
    obtain ⟨h1, h2⟩ := mem_product.1 h
    refine Fintype.mem_piFinset.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h1
    · simpa using Fintype.mem_piFinset.1 h2 j
  · intro x _
    simp
  · rintro ⟨a, x⟩ _
    simp
  · intro x _
    simp

theorem sum_pi_snoc {n : ℕ} (A : Finset K) (f : (Fin (n + 1) → K) → B) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => A), f x =
      ∑ a ∈ A, ∑ x ∈ Fintype.piFinset (fun _ : Fin n => A), f (Fin.snoc (α := fun _ => K) x a) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (x (Fin.last n), Fin.init x))
    (fun p => Fin.snoc (α := fun _ => K) p.2 p.1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have := Fintype.mem_piFinset.1 hx
    simp only [mem_product, Fintype.mem_piFinset]
    exact ⟨this _, fun i => this i.castSucc⟩
  · rintro ⟨a, x⟩ h
    obtain ⟨h1, h2⟩ := mem_product.1 h
    refine Fintype.mem_piFinset.2 fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h1
    · simpa using Fintype.mem_piFinset.1 h2 j
  · intro x _
    simp
  · rintro ⟨a, x⟩ _
    simp
  · intro x _
    simp
end split
end DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
end
end
section

open scoped Classical
open Polynomial Finset

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
open DworkFamily.M

section
variable {K E : Type} [Field K] [IsAlgClosed K] [Field E]

def tcA {s : ℕ} (t : K → E) (F : (Fin s → K) → K) (H : Set (Fin s → K)) (a : Fin s → ℕ) (Q : ℕ) : E :=
  ((Nat.card H : E) * ((Q : E) - 1))⁻¹ * ∑ᶠ (ξ : Fin s → K) (_ : ξ ∈ H),
    (∏ i, t (ξ i) ^ a i)⁻¹ *
      (Nat.card {x : Fin s → K // x ≠ 0 ∧ F x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} : E)

omit [IsAlgClosed K] in
theorem pow_sub_one_eq_of_pow_eq_mul₂ {Q : ℕ} (hQ : 1 < Q) {x ξ : K} (hx : x ≠ 0) (h : x ^ Q = ξ * x) : x ^ (Q - 1) = ξ := by
  have : x ^ Q = x ^ (Q - 1) * x := by rw [← pow_succ]; congr 1; omega
  rw [this] at h
  exact mul_right_cancel₀ hx h

omit [IsAlgClosed K] in
theorem mem_W {Q m : ℕ} (hQ : 1 < Q) (hm : 0 < m) {x ξ : K} (hξ : ξ ^ m = 1) (h : x ^ Q = ξ * x) :
    x ∈ insert 0 (RootsOfUnityFinset₃ K ((Q - 1) * m)) := by
  by_cases hx : x = 0
  · simp [hx]
  · refine mem_insert_of_mem ((mem_rootsOfUnityFinset_iff₂ (Nat.mul_pos (by omega) hm)).2 ?_)
    rw [pow_mul, pow_sub_one_eq_of_pow_eq_mul₂ hQ hx h, hξ]

omit [IsAlgClosed K] in
theorem card_eq {s Q m : ℕ} (hQ : 1 < Q) (hm : 0 < m) {ξ : Fin s → K} (hξ : ∀ i, ξ i ^ m = 1)
    (F : (Fin s → K) → K) :
    (Nat.card {x : Fin s → K // x ≠ 0 ∧ F x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} : E) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s => insert 0 (RootsOfUnityFinset₃ K ((Q - 1) * m))),
        if x ≠ 0 ∧ F x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i then 1 else 0 := by
  rw [Finset.sum_boole]
  congr 1
  have e : {x : Fin s → K // x ≠ 0 ∧ F x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} ≃
      {x // x ∈ (Fintype.piFinset (fun _ : Fin s => insert 0 (RootsOfUnityFinset₃ K ((Q - 1) * m)))).filter
        (fun x => x ≠ 0 ∧ F x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i)} :=
    Equiv.subtypeEquivRight fun x => by
      simp only [mem_filter, Fintype.mem_piFinset]
      exact ⟨fun h => ⟨fun i => mem_W hQ hm (hξ i) (h.2.2 i), h⟩, fun h => h.2⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

omit [IsAlgClosed K] in
theorem coord {Q m a : ℕ} (hQ : 1 < Q) (hm : 0 < m) (T : K → E) {u : K}
    (hu : u ∈ RootsOfUnityFinset₃ K ((Q - 1) * m)) :
    ∑ ξ ∈ RootsOfUnityFinset₃ K m, (T ξ ^ a)⁻¹ * (if u ^ Q = ξ * u then 1 else 0) = (T (u ^ (Q - 1)) ^ a)⁻¹ := by
  have hQ0 : 0 < Q - 1 := by omega
  have hu0 := ne_zero_of_mem_rootsOfUnityFinset₂ (Nat.mul_pos hQ0 hm) hu
  have hmem : u ^ (Q - 1) ∈ RootsOfUnityFinset₃ K m := by
    rw [mul_comm] at hu
    exact pow_mem_rootsOfUnityFinset₂ hm hQ0 hu
  have hQe : u ^ Q = u ^ (Q - 1) * u := by rw [← pow_succ]; congr 1; omega
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · simp [hQe]
  · intro b _ hb
    rw [if_neg, mul_zero]
    intro h
    exact hb (pow_sub_one_eq_of_pow_eq_mul₂ hQ hu0 h).symm

theorem jacobi_count_closed_form {s m Q : ℕ} (hQ : 1 < Q) (hs : 0 < s) (hm : (m : K) ≠ 0) (hmQ : m ∣ Q - 1)
    (hmE : (m : E) ≠ 0) (hQE : (Q : E) - 1 ≠ 0) (T : K → E) (a : Fin s → ℕ)
    (ha : ∀ i, ∑ ξ ∈ RootsOfUnityFinset₃ K m, (T ξ ^ a i)⁻¹ = 0) :
    ((Q : E) - 1) * tcA T (DworkFamily.fer m s) {ξ | ∀ i, ξ i ^ m = 1} a Q =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin s => RootsOfUnityFinset₃ K (Q - 1)),
        if ∑ i, y i = 0 then ∏ i, (T (y i ^ ((Q - 1) / m)) ^ a i)⁻¹ else 0 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hQ0 : 0 < Q - 1 := by omega
  set Hf := Fintype.piFinset (fun _ : Fin s => RootsOfUnityFinset₃ K m) with hHf
  have hH : {ξ : Fin s → K | ∀ i, ξ i ^ m = 1} = ↑Hf := by
    ext ξ
    simp [hHf, mem_rootsOfUnityFinset_iff₂ hm0]
  have hcard : Nat.card ↑(↑Hf : Set (Fin s → K)) = m ^ s := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hHf, Fintype.card_piFinset]
    simp [card_rootsOfUnityFinset₂ hm]
  set W : Finset K := insert 0 (RootsOfUnityFinset₃ K ((Q - 1) * m)) with hW
  set V : Finset K := RootsOfUnityFinset₃ K ((Q - 1) * m) with hV
  have main : ∑ ξ ∈ Hf, (∏ i, T (ξ i) ^ a i)⁻¹ *
      (Nat.card {x : Fin s → K // x ≠ 0 ∧ DworkFamily.fer m s x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} : E) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s => V),
        if DworkFamily.fer m s x = 0 then ∏ i, (T (x i ^ (Q - 1)) ^ a i)⁻¹ else 0 := by
    have h1 : ∀ ξ ∈ Hf, (∏ i, T (ξ i) ^ a i)⁻¹ *
        (Nat.card {x : Fin s → K // x ≠ 0 ∧ DworkFamily.fer m s x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} : E) =
        ∑ x ∈ Fintype.piFinset (fun _ : Fin s => W), (if x ≠ 0 ∧ DworkFamily.fer m s x = 0 then
          ∏ i, ((T (ξ i) ^ a i)⁻¹ * (if x i ^ Q = ξ i * x i then 1 else 0)) else 0) := by
      intro ξ hξ
      have hξ' : ∀ i, ξ i ^ m = 1 := fun i => (mem_rootsOfUnityFinset_iff₂ hm0).1 (Fintype.mem_piFinset.1 hξ i)
      rw [card_eq hQ hm0 hξ', Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hc : x ≠ 0 ∧ DworkFamily.fer m s x = 0
      · rw [if_pos hc, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_ite_zero]
        simp [hc.1, hc.2]
      · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.1⟩), mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ x ∈ Fintype.piFinset (fun _ : Fin s => W),
        ∑ ξ ∈ Hf, (if x ≠ 0 ∧ DworkFamily.fer m s x = 0 then
          ∏ i, ((T (ξ i) ^ a i)⁻¹ * (if x i ^ Q = ξ i * x i then 1 else 0)) else 0) =
        if x ≠ 0 ∧ DworkFamily.fer m s x = 0 then
          ∏ i, ∑ ξ ∈ RootsOfUnityFinset₃ K m, (T ξ ^ a i)⁻¹ * (if x i ^ Q = ξ * x i then 1 else 0) else 0 := by
      intro x _
      by_cases hc : x ≠ 0 ∧ DworkFamily.fer m s x = 0
      · simp only [if_pos hc]
        rw [Finset.prod_univ_sum]
      · simp [if_neg hc]
    rw [Finset.sum_congr rfl h2]
    have hsub : Fintype.piFinset (fun _ : Fin s => V) ⊆ Fintype.piFinset (fun _ : Fin s => W) :=
      Fintype.piFinset_subset _ _ fun _ => Finset.subset_insert _ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Fintype.mem_piFinset.1 hx
      have hne : x ≠ 0 := by
        intro h
        have := ne_zero_of_mem_rootsOfUnityFinset₂ (Nat.mul_pos hQ0 hm0) (hx' ⟨0, hs⟩)
        exact this (by rw [h]; rfl)
      by_cases hf : DworkFamily.fer m s x = 0
      · rw [if_pos ⟨hne, hf⟩, if_pos hf]
        exact Finset.prod_congr rfl fun i _ => coord hQ hm0 T (hx' i)
      · rw [if_neg (fun h => hf h.2), if_neg hf]
    · intro x hxW hxV
      have : ∃ i, x i = 0 := by
        by_contra hcon
        push Not at hcon
        refine hxV (Fintype.mem_piFinset.2 fun i => ?_)
        have := Fintype.mem_piFinset.1 hxW i
        rcases mem_insert.1 this with h | h
        · exact absurd h (hcon i)
        · exact h
      obtain ⟨i, hi⟩ := this
      split_ifs with hc
      · refine Finset.prod_eq_zero (mem_univ i) ?_
        simp only [hi, mul_zero, zero_pow (by omega : Q ≠ 0)]
        simpa using ha i
      · rfl
  have push : ∑ x ∈ Fintype.piFinset (fun _ : Fin s => V),
        (if DworkFamily.fer m s x = 0 then ∏ i, (T (x i ^ (Q - 1)) ^ a i)⁻¹ else 0) =
      ((m ^ s : ℕ) : E) * ∑ y ∈ Fintype.piFinset (fun _ : Fin s => RootsOfUnityFinset₃ K (Q - 1)),
        if ∑ i, y i = 0 then ∏ i, (T (y i ^ ((Q - 1) / m)) ^ a i)⁻¹ else 0 := by
    have := sum_pow_pi (ι := Fin s) (B := E) (K := K) hQ0 hm
      (fun y => if ∑ i, y i = 0 then ∏ i, (T (y i ^ ((Q - 1) / m)) ^ a i)⁻¹ else 0)
    rw [Fintype.card_fin] at this
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this
    have : ∀ i, (x i ^ m) ^ ((Q - 1) / m) = x i ^ (Q - 1) := fun i => by
      rw [← pow_mul, Nat.mul_div_cancel' hmQ]
    simp only [DworkFamily.fer, this]
    congr
  unfold tcA
  rw [hH, finsum_mem_coe_finset, hcard, main, push]
  have hmsE : ((m ^ s : ℕ) : E) ≠ 0 := by
    push_cast
    exact pow_ne_zero _ hmE
  field_simp
end
end DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
end
end
section

open scoped Classical
open Polynomial Finset

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
open DworkFamily.M

section
variable {K E : Type} [Field K] [Field E]

theorem sum_pow_eq_self_of_additive_pow {Q : ℕ} (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q) {ι : Type}
    (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ^ Q = f i) : (∑ i ∈ s, f i) ^ Q = ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (by omega : Q ≠ 0)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hadd, h a (mem_insert_self _ _),
      ih (fun i hi => h i (mem_insert_of_mem hi))]

theorem neg_pow_eq_self_of_additive_pow {Q : ℕ} (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q) {a : K}
    (h : a ^ Q = a) : (-a) ^ Q = -a := by
  have := hadd a (-a)
  rw [add_neg_cancel, zero_pow (by omega : Q ≠ 0), h] at this
  exact (eq_neg_of_add_eq_zero_right this.symm)

theorem natCast_pow_eq_self_of_additive_pow {Q : ℕ} (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q) (n : ℕ) :
    ((n : K)) ^ Q = n := by
  induction n with
  | zero => simp [zero_pow (by omega : Q ≠ 0)]
  | succ n ih => rw [Nat.cast_succ, hadd, ih, one_pow]

theorem mem_rootsOfUnityFinset_pred_iff {Q : ℕ} (hQ : 1 < Q) {a : K} : a ∈ RootsOfUnityFinset₃ K (Q - 1) ↔ a ≠ 0 ∧ a ^ Q = a := by
  rw [mem_rootsOfUnityFinset_iff₂ (by omega)]
  have hQe : a ^ Q = a ^ (Q - 1) * a := by rw [← pow_succ]; congr 1; omega
  constructor
  · intro h
    have h0 : a ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at h
      exact zero_ne_one h
    exact ⟨h0, by rw [hQe, h, one_mul]⟩
  · rintro ⟨h0, h⟩
    rw [hQe] at h
    exact mul_right_cancel₀ h0 (by rw [h, one_mul])

structure Rho (ρ : K → E) (Q : ℕ) (h : K) : Prop where
  zero : ρ 0 = 0
  mul : ∀ a b, a ^ Q = a → b ^ Q = b → ρ (a * b) = ρ a * ρ b
  sq : ∀ a ∈ RootsOfUnityFinset₃ K (Q - 1), ρ a * ρ a = 1
  hm : h ∈ RootsOfUnityFinset₃ K (Q - 1)
  neg : ρ h = -1

variable {ρ : K → E} {Q : ℕ} {h : K}

theorem Rho.one (R : Rho ρ Q h) (hQ : 1 < Q) : ρ 1 = 1 := by
  have h1 := R.mul 1 1 (one_pow _) (one_pow _)
  have h2 := R.sq 1 ((mem_rootsOfUnityFinset_iff₂ (by omega)).2 (one_pow _))
  rw [mul_one] at h1
  rw [← h1] at h2
  exact h2

theorem prod_pow_eq_self_of_forall {Q : ℕ} {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ^ Q = f i) :
    (∏ i ∈ s, f i) ^ Q = ∏ i ∈ s, f i := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl hf

theorem Rho.prod (R : Rho ρ Q h) (hQ : 1 < Q) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ^ Q = f i) : ρ (∏ i ∈ s, f i) = ∏ i ∈ s, ρ (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using R.one hQ
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ^ Q = f i := fun i hi => hf i (mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      R.mul _ _ (hf a (mem_insert_self _ _)) (prod_pow_eq_self_of_forall s f hs), ih hs]

theorem Rho.pow (R : Rho ρ Q h) (hQ : 1 < Q) {a : K} (ha : a ^ Q = a) (n : ℕ) :
    ρ (a ^ n) = ρ a ^ n := by
  induction n with
  | zero => simpa using R.one hQ
  | succ n ih =>
    have : (a ^ n) ^ Q = a ^ n := by rw [← pow_mul, mul_comm, pow_mul, ha]
    rw [pow_succ, R.mul _ _ this ha, ih, pow_succ]

theorem Rho.pow_odd (R : Rho ρ Q h) (hQ : 1 < Q) {a : K} (ha : a ^ Q = a) {N : ℕ} (hN : Odd N) :
    ρ (a ^ N) = ρ a := by
  rw [R.pow hQ ha]
  by_cases h0 : a = 0
  · subst h0
    obtain ⟨k, rfl⟩ := hN
    simp [R.zero]
  · obtain ⟨k, rfl⟩ := hN
    have := R.sq a ((mem_rootsOfUnityFinset_pred_iff hQ).2 ⟨h0, ha⟩)
    rw [pow_succ, pow_mul, pow_two, this, one_pow, one_mul]

theorem Rho.sum [CharZero E] (R : Rho ρ Q h) (hQ : 1 < Q) : ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), ρ s = 0 := by
  have hF := (mem_rootsOfUnityFinset_pred_iff hQ).1 R.hm
  have h1 : ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), ρ s = ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), ρ (h * s) := by
    refine Finset.sum_nbij' (fun s => h⁻¹ * s) (fun s => h * s) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have := (mem_rootsOfUnityFinset_pred_iff hQ).1 hs
      refine (mem_rootsOfUnityFinset_pred_iff hQ).2 ⟨mul_ne_zero (inv_ne_zero hF.1) this.1, ?_⟩
      rw [mul_pow, inv_pow, hF.2, this.2]
    · intro s hs
      have := (mem_rootsOfUnityFinset_pred_iff hQ).1 hs
      refine (mem_rootsOfUnityFinset_pred_iff hQ).2 ⟨mul_ne_zero hF.1 this.1, ?_⟩
      rw [mul_pow, hF.2, this.2]
    · intro s _
      field_simp [hF.1]
    · intro s _
      field_simp [hF.1]
    · intro s _
      congr 1
      field_simp [hF.1]
  have h2 : ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), ρ (h * s) = - ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), ρ s := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [R.mul _ _ hF.2 ((mem_rootsOfUnityFinset_pred_iff hQ).1 hs).2, R.neg]
    ring
  rw [h2] at h1
  exact self_eq_neg.1 h1

theorem Rho.ival (R : Rho ρ Q h) (hQ : 1 < Q) {y b : K} (hy : y ∈ RootsOfUnityFinset₃ K (Q - 1)) (hb : b ^ Q = b) :
    ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), (if s ^ (Q - 2) * y - b = 0 then ρ s else 0) = ρ (y * b) := by
  have hyF := (mem_rootsOfUnityFinset_pred_iff hQ).1 hy
  have hinv : ∀ s ∈ RootsOfUnityFinset₃ K (Q - 1), s ^ (Q - 2) = s⁻¹ := by
    intro s hs
    have h1 := (mem_rootsOfUnityFinset_iff₂ (by omega)).1 hs
    have h0 := ((mem_rootsOfUnityFinset_pred_iff hQ).1 hs).1
    have : s ^ (Q - 1) = s ^ (Q - 2) * s := by rw [← pow_succ]; congr 1; omega
    rw [this] at h1
    exact eq_inv_of_mul_eq_one_left h1
  by_cases h0 : b = 0
  · subst h0
    rw [mul_zero, R.zero]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [if_neg]
    rw [hinv s hs, sub_zero]
    exact mul_ne_zero (inv_ne_zero ((mem_rootsOfUnityFinset_pred_iff hQ).1 hs).1) hyF.1
  have hmem : y / b ∈ RootsOfUnityFinset₃ K (Q - 1) :=
    (mem_rootsOfUnityFinset_pred_iff hQ).2 ⟨div_ne_zero hyF.1 h0, by rw [div_pow, hyF.2, hb]⟩
  have hbF : b ∈ RootsOfUnityFinset₃ K (Q - 1) := (mem_rootsOfUnityFinset_pred_iff hQ).2 ⟨h0, hb⟩
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · rw [if_pos (by rw [hinv _ hmem]; field_simp [hyF.1, h0]; ring)]
    have e : y * b = y / b * b * b := by field_simp [h0]
    have hyb : (y / b) ^ Q = y / b := ((mem_rootsOfUnityFinset_pred_iff hQ).1 hmem).2
    rw [e, mul_assoc, R.mul _ _ hyb (by rw [mul_pow, hb]), R.mul _ _ hb hb, R.sq b hbF, mul_one]
  · intro s hs hne
    rw [if_neg]
    intro hc
    apply hne
    rw [hinv s hs] at hc
    have hs0 := ((mem_rootsOfUnityFinset_pred_iff hQ).1 hs).1
    field_simp at hc
    field_simp [h0]
    linear_combination -hc

end
end DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
end
end
section

open scoped Classical
open Polynomial Finset

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
open DworkFamily.M

section
variable {K E : Type} [Field K] [Field E] {ρ : K → E} {Q : ℕ} {h : K} {M : ℕ}

def DworkPartialFormAllRanks (M : ℕ) (x : Fin (M + 1) → K) : K :=
  ((M + 1 : ℕ) : K) * ∏ k, x k - ∑ k : Fin M, x k.succ ^ (M + 1)

theorem dworkForm_eq_mul_pow_sub_remainder (c : K) (x : Fin (M + 1) → K) : DworkFamily.dw (M + 1) c 1 x = c * x 0 ^ (M + 1) - DworkPartialFormAllRanks M x := by
  unfold DworkFamily.dw DworkPartialFormAllRanks
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false, one_mul, mul_one]
  ring

theorem dworkForm_remainder_pow_eq_self (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q) {ξ x : Fin (M + 1) → K}
    (hξ : ∀ k, ξ k ^ (M + 1) = 1) (hp : ∏ k, ξ k = 1) (tw : ∀ i, x i ^ Q = ξ i * x i) :
    (DworkPartialFormAllRanks M x) ^ Q = DworkPartialFormAllRanks M x := by
  unfold DworkPartialFormAllRanks
  have h1 : (∏ k, x k) ^ Q = ∏ k, x k := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl (fun i _ => tw i), Finset.prod_mul_distrib, hp, one_mul]
  have h2 : (∑ k : Fin M, x k.succ ^ (M + 1)) ^ Q = ∑ k : Fin M, x k.succ ^ (M + 1) :=
    sum_pow_eq_self_of_additive_pow hQ hadd _ _ fun k _ => by
      rw [← pow_mul, mul_comm, pow_mul, tw, mul_pow, hξ, one_mul]
  rw [sub_eq_add_neg, hadd, neg_pow_eq_self_of_additive_pow hQ hadd h2, mul_pow, natCast_pow_eq_self_of_additive_pow hQ hadd, h1]

def WeightedFibreParameterCount (ρ : K → E) (Q M : ℕ) (x : Fin (M + 1) → K) : E :=
  ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), if DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1 x = 0 then ρ s else 0

theorem weightedFibreParameterCount_eq_zero [CharZero E] (R : Rho ρ Q h) (hQ : 1 < Q) {x : Fin (M + 1) → K} (hx : x 0 = 0) :
    WeightedFibreParameterCount ρ Q M x = 0 := by
  unfold WeightedFibreParameterCount
  simp only [dworkForm_eq_mul_pow_sub_remainder, hx, zero_pow (Nat.succ_ne_zero M), mul_zero, zero_sub, neg_eq_zero]
  by_cases hb : DworkPartialFormAllRanks M x = 0
  · simpa [hb] using R.sum hQ
  · simp [hb]

theorem pow_mem_rootsOfUnityFinset_of_twisted_fixed (hQ : 1 < Q) {N : ℕ} {u ξ : K} (hu : u ≠ 0) (tw : u ^ Q = ξ * u) (hξ : ξ ^ N = 1) :
    u ^ N ∈ RootsOfUnityFinset₃ K (Q - 1) := by
  rw [mem_rootsOfUnityFinset_iff₂ (by omega), ← pow_mul, mul_comm, pow_mul, pow_sub_one_eq_of_pow_eq_mul₂ hQ hu tw, hξ]

theorem weightedFibreParameterCount_eq_of_ne_zero (R : Rho ρ Q h) (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    {ξ x : Fin (M + 1) → K} (hξ : ∀ k, ξ k ^ (M + 1) = 1) (hp : ∏ k, ξ k = 1)
    (tw : ∀ i, x i ^ Q = ξ i * x i) (hx : x 0 ≠ 0) :
    WeightedFibreParameterCount ρ Q M x = ρ (x 0 ^ (M + 1) * DworkPartialFormAllRanks M x) := by
  unfold WeightedFibreParameterCount
  simp only [dworkForm_eq_mul_pow_sub_remainder]
  exact R.ival hQ (pow_mem_rootsOfUnityFinset_of_twisted_fixed hQ hx (tw 0) (hξ 0)) (dworkForm_remainder_pow_eq_self hQ hadd hξ hp tw)

def upd (c : K) (x : Fin (M + 1) → K) : Fin (M + 1) → K := Fin.cons (c * x 0) (Fin.tail x)

omit [Field K] in
theorem scaleCoord_scaleCoord_of_mul_eq_one [Field K] {c d : K} (hc : c * d = 1) (x : Fin (M + 1) → K) : upd c (upd d x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [upd, ← mul_assoc, hc]
  · simp [upd, Fin.tail]

theorem prod_scale_coord (c : K) (x : Fin (M + 1) → K) : ∏ k, upd c x k = c * ∏ k, x k := by
  simp [upd, Fin.prod_univ_succ, Fin.tail, mul_assoc]

theorem dworkForm_remainder_scale_coord {c : K} {x : Fin (M + 1) → K} (hp : ∏ k, x k = 0) : DworkPartialFormAllRanks M (upd c x) = DworkPartialFormAllRanks M x := by
  unfold DworkPartialFormAllRanks
  rw [prod_scale_coord, hp]
  simp [upd, Fin.tail]

theorem A1zero [CharZero E] (R : Rho ρ Q h) (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    (hodd : Odd (M + 1)) {ξ : Fin (M + 1) → K} (hξ : ∀ k, ξ k ^ (M + 1) = 1) (hp : ∏ k, ξ k = 1) :
    ∑ x ∈ (Fintype.piFinset (fun _ : Fin (M + 1) => insert 0 (RootsOfUnityFinset₃ K ((Q - 1) * (M + 1))))).filter
      (fun x => (∀ i, x i ^ Q = ξ i * x i) ∧ x 0 ≠ 0 ∧ ∏ k, x k = 0),
      ρ (x 0 ^ (M + 1) * DworkPartialFormAllRanks M x) = 0 := by
  set A := (Fintype.piFinset (fun _ : Fin (M + 1) => insert 0 (RootsOfUnityFinset₃ K ((Q - 1) * (M + 1))))).filter
      (fun x => (∀ i, x i ^ Q = ξ i * x i) ∧ x 0 ≠ 0 ∧ ∏ k, x k = 0) with hA
  have hF := (mem_rootsOfUnityFinset_pred_iff hQ).1 R.hm
  have hpos : 0 < M + 1 := Nat.succ_pos M
  have hmem : ∀ c : K, c ^ Q = c → c ≠ 0 → ∀ x ∈ A, upd c x ∈ A := by
    intro c hcQ hc0 x hx
    obtain ⟨h1, h2, h3, h4⟩ : x ∈ _ ∧ _ ∧ _ ∧ _ := by
      have := mem_filter.1 hx
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
    have tw : ∀ i, upd c x i ^ Q = ξ i * upd c x i := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [upd, Fin.cons_zero]
        rw [mul_pow, hcQ, h2 0]
        ring
      · simpa [upd, Fin.tail] using h2 j.succ
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, tw, ?_, ?_⟩
    · exact mem_W hQ hpos (hξ i) (tw i)
    · simpa [upd] using ⟨hc0, h3⟩
    · rw [prod_scale_coord, h4, mul_zero]
  have hh : h * h⁻¹ = 1 := mul_inv_cancel₀ hF.1
  have hhi : h⁻¹ * h = 1 := inv_mul_cancel₀ hF.1
  have hiQ : h⁻¹ ^ Q = h⁻¹ := by rw [inv_pow, hF.2]
  have e1 : ∑ x ∈ A, ρ (x 0 ^ (M + 1) * DworkPartialFormAllRanks M x) =
      ∑ x ∈ A, ρ (upd h x 0 ^ (M + 1) * DworkPartialFormAllRanks M (upd h x)) :=
    Finset.sum_nbij' (upd h⁻¹) (upd h) (hmem _ hiQ (inv_ne_zero hF.1)) (hmem _ hF.2 hF.1)
      (fun x _ => scaleCoord_scaleCoord_of_mul_eq_one hh x) (fun x _ => scaleCoord_scaleCoord_of_mul_eq_one hhi x) (fun x _ => by rw [scaleCoord_scaleCoord_of_mul_eq_one hh])
  have e2 : ∑ x ∈ A, ρ (upd h x 0 ^ (M + 1) * DworkPartialFormAllRanks M (upd h x)) =
      - ∑ x ∈ A, ρ (x 0 ^ (M + 1) * DworkPartialFormAllRanks M x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨-, h2, h3, h4⟩ := mem_filter.1 hx
    have hB : DworkPartialFormAllRanks M x ^ Q = DworkPartialFormAllRanks M x := dworkForm_remainder_pow_eq_self hQ hadd hξ hp h2
    have hy := (mem_rootsOfUnityFinset_pred_iff hQ).1 (pow_mem_rootsOfUnityFinset_of_twisted_fixed hQ h3 (h2 0) (hξ 0))
    rw [dworkForm_remainder_scale_coord h4]
    simp only [upd, Fin.cons_zero]
    rw [mul_pow, mul_assoc, R.mul _ _ (by rw [← pow_mul, mul_comm, pow_mul, hF.2])
      (by rw [mul_pow, hy.2, hB]), R.pow_odd hQ hF.2 hodd, R.neg]
    ring
  rw [e2] at e1
  exact self_eq_neg.1 e1

theorem twisted_count_eq_rootsOfUnity_sum [CharZero E] (R : Rho ρ Q h) (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    (hodd : Odd (M + 1)) {ξ : Fin (M + 1) → K} (hξ : ∀ k, ξ k ^ (M + 1) = 1) (hp : ∏ k, ξ k = 1) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (M + 1) => insert 0 (RootsOfUnityFinset₃ K ((Q - 1) * (M + 1)))),
      (if x ≠ 0 ∧ ∀ i, x i ^ Q = ξ i * x i then WeightedFibreParameterCount ρ Q M x else 0) =
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₃ K ((Q - 1) * (M + 1))),
      (if ∀ i, x i ^ Q = ξ i * x i then ρ (x 0 ^ (M + 1) * DworkPartialFormAllRanks M x) else 0) := by
  have hpos : 0 < (Q - 1) * (M + 1) := Nat.mul_pos (by omega) (Nat.succ_pos M)
  set PW := Fintype.piFinset (fun _ : Fin (M + 1) => insert 0 (RootsOfUnityFinset₃ K ((Q - 1) * (M + 1)))) with hPW
  have h1 : ∀ x ∈ PW, (if x ≠ 0 ∧ ∀ i, x i ^ Q = ξ i * x i then WeightedFibreParameterCount ρ Q M x else 0) =
      if (∀ i, x i ^ Q = ξ i * x i) ∧ x 0 ≠ 0 then ρ (x 0 ^ (M + 1) * DworkPartialFormAllRanks M x) else 0 := by
    intro x _
    by_cases h0 : x 0 = 0
    · rw [if_neg (show ¬ ((∀ i, x i ^ Q = ξ i * x i) ∧ x 0 ≠ 0) from fun c => c.2 h0)]
      split_ifs with c
      · exact weightedFibreParameterCount_eq_zero R hQ h0
      · rfl
    · have hne : x ≠ 0 := fun c => h0 (by rw [c]; rfl)
      by_cases tw : ∀ i, x i ^ Q = ξ i * x i
      · rw [if_pos ⟨hne, tw⟩, if_pos ⟨tw, h0⟩]
        exact weightedFibreParameterCount_eq_of_ne_zero R hQ hadd hξ hp tw h0
      · rw [if_neg (fun c => tw c.2), if_neg (fun c => tw c.1)]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_filter_add_sum_filter_not _ (fun x => ∏ k, x k = 0)]
  have h2 := A1zero R hQ hadd hodd hξ hp
  have e1 : (PW.filter (fun x => (∀ i, x i ^ Q = ξ i * x i) ∧ x 0 ≠ 0)).filter
      (fun x => ∏ k, x k = 0) = PW.filter (fun x => (∀ i, x i ^ Q = ξ i * x i) ∧ x 0 ≠ 0 ∧ ∏ k, x k = 0) := by
    ext x
    simp only [mem_filter]
    tauto
  have e2 : (PW.filter (fun x => (∀ i, x i ^ Q = ξ i * x i) ∧ x 0 ≠ 0)).filter
      (fun x => ¬ ∏ k, x k = 0) = (Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₃ K ((Q - 1) * (M + 1)))).filter
        (fun x => ∀ i, x i ^ Q = ξ i * x i) := by
    ext x
    simp only [mem_filter, hPW, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨h3, h4, -⟩, h5⟩
      refine ⟨fun i => ?_, h4⟩
      rcases mem_insert.1 (h3 i) with c | c
      · exact absurd (Finset.prod_eq_zero (mem_univ i) c) h5
      · exact c
    · rintro ⟨h3, h4⟩
      have hne : ∀ i, x i ≠ 0 := fun i => ne_zero_of_mem_rootsOfUnityFinset₂ hpos (h3 i)
      exact ⟨⟨fun i => mem_insert_of_mem (h3 i), h4, hne 0⟩, Finset.prod_ne_zero_iff.2 fun i _ => hne i⟩
  rw [e1, e2, h2, zero_add]
end
end DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
end
end
section

open scoped Classical
open Polynomial Finset

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
open DworkFamily.M

section
variable {K E : Type} [Field K] [Field E] {ρ : K → E} {Q : ℕ} {h : K} {M : ℕ}

def DworkSideSummandAllRanks (ρ c1 : K → E) (L : Fin (M + 1) → ℕ) (z : K) (y : Fin M → K) : E :=
  ρ z * ρ (((M + 1 : ℕ) : K) * z - ∑ k, y k) * ∏ k, (ρ (y k) * (c1 (y k) ^ L k.succ)⁻¹)

theorem sub_pow_eq_self_of_additive_pow (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q) {a b : K} (ha : a ^ Q = a)
    (hb : b ^ Q = b) : (a - b) ^ Q = a - b := by
  rw [sub_eq_add_neg, hadd, neg_pow_eq_self_of_additive_pow hQ hadd hb, ha]

theorem sum_firstCoord_eq_rootsOfUnity_sum (R : Rho ρ Q h) (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    (hodd : Odd (M + 1)) (hNQ : (M + 1) ∣ Q - 1) (t : K → E) (L : Fin (M + 1) → ℕ) (hL : L 0 = 0)
    (x : Fin M → K) (hx : x ∈ Fintype.piFinset (fun _ : Fin M => RootsOfUnityFinset₃ K ((Q - 1) * (M + 1)))) :
    ∑ a ∈ RootsOfUnityFinset₃ K ((Q - 1) * (M + 1)),
      (if (∏ k, (Fin.cons a x : Fin (M + 1) → K) k) ^ (Q - 1) = 1 then
        (∏ i, t ((Fin.cons a x : Fin (M + 1) → K) i ^ (Q - 1)) ^ L i)⁻¹ *
          ρ ((Fin.cons a x : Fin (M + 1) → K) 0 ^ (M + 1) * DworkPartialFormAllRanks M (Fin.cons a x)) else 0) =
    ∑ z ∈ RootsOfUnityFinset₃ K (Q - 1), DworkSideSummandAllRanks ρ (fun y => t (y ^ ((Q - 1) / (M + 1)))) L z (fun k => x k ^ (M + 1)) := by
  have hQ0 : 0 < Q - 1 := by omega
  have hpos : 0 < (Q - 1) * (M + 1) := Nat.mul_pos hQ0 (Nat.succ_pos M)
  have hx' := Fintype.mem_piFinset.1 hx
  set p := ∏ k, x k with hpdef
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ne_zero_of_mem_rootsOfUnityFinset₂ hpos (hx' i)
  have hpV : p ^ ((Q - 1) * (M + 1)) = 1 := by
    rw [hpdef, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => (mem_rootsOfUnityFinset_iff₂ hpos).1 (hx' i)
  have hprod : ∀ a : K, ∏ k, (Fin.cons a x : Fin (M + 1) → K) k = a * p := fun a => by
    simp [Fin.prod_univ_succ, hpdef]
  simp only [hprod]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun a => a * p) (fun z => z / p) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact (mem_rootsOfUnityFinset_iff₂ hQ0).2 (mem_filter.1 ha).2
  · intro z hz
    have hz1 := (mem_rootsOfUnityFinset_iff₂ hQ0).1 hz
    refine mem_filter.2 ⟨(mem_rootsOfUnityFinset_iff₂ hpos).2 ?_, ?_⟩
    · rw [div_pow, hpV, div_one, pow_mul, hz1, one_pow]
    · rw [div_mul_cancel₀ _ hp0, hz1]
  · intro a _
    exact mul_div_cancel_right₀ a hp0
  · intro z _
    exact div_mul_cancel₀ z hp0
  · intro a ha
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    have ha1' := (mem_rootsOfUnityFinset_iff₂ hpos).1 ha1
    have ha0 := ne_zero_of_mem_rootsOfUnityFinset₂ hpos ha1
    have hz : a * p ∈ RootsOfUnityFinset₃ K (Q - 1) := (mem_rootsOfUnityFinset_iff₂ hQ0).2 ha2
    have hzQ := ((mem_rootsOfUnityFinset_pred_iff hQ).1 hz).2
    have hyF : ∀ k, x k ^ (M + 1) ∈ RootsOfUnityFinset₃ K (Q - 1) := fun k => by
      rw [mul_comm] at hpos
      have := hx' k
      rw [mul_comm] at this
      exact (mem_rootsOfUnityFinset_iff₂ hQ0).2 (by rw [← pow_mul]; exact (mem_rootsOfUnityFinset_iff₂ hpos).1 this)
    have hyQ : ∀ k, (x k ^ (M + 1)) ^ Q = x k ^ (M + 1) := fun k => ((mem_rootsOfUnityFinset_pred_iff hQ).1 (hyF k)).2
    have haN : a ^ (M + 1) ∈ RootsOfUnityFinset₃ K (Q - 1) :=
      (mem_rootsOfUnityFinset_iff₂ hQ0).2 (by rw [← pow_mul, mul_comm]; exact ha1')
    have haQ := ((mem_rootsOfUnityFinset_pred_iff hQ).1 haN).2
    have hB : DworkPartialFormAllRanks M (Fin.cons a x) = ((M + 1 : ℕ) : K) * (a * p) - ∑ k, x k ^ (M + 1) := by
      unfold DworkPartialFormAllRanks
      rw [hprod]
      simp
    have hBQ : (((M + 1 : ℕ) : K) * (a * p) - ∑ k, x k ^ (M + 1)) ^ Q =
        ((M + 1 : ℕ) : K) * (a * p) - ∑ k, x k ^ (M + 1) :=
      sub_pow_eq_self_of_additive_pow hQ hadd (by rw [mul_pow, natCast_pow_eq_self_of_additive_pow hQ hadd, hzQ])
        (sum_pow_eq_self_of_additive_pow hQ hadd _ _ fun k _ => hyQ k)
    have hρ1 : ρ (a * p) = ρ (a ^ (M + 1)) * ∏ k, ρ (x k ^ (M + 1)) := by
      rw [← R.pow_odd hQ hzQ hodd, mul_pow, hpdef, ← Finset.prod_pow,
        R.mul _ _ haQ (prod_pow_eq_self_of_forall _ _ fun k _ => hyQ k), R.prod hQ _ _ fun k _ => hyQ k]
    have hsq : (∏ k, ρ (x k ^ (M + 1))) * ∏ k, ρ (x k ^ (M + 1)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k _ => R.sq _ (hyF k)
    have hρ2 : ρ (a ^ (M + 1)) = ρ (a * p) * ∏ k, ρ (x k ^ (M + 1)) := by
      rw [hρ1, mul_assoc, hsq, mul_one]
    have ht : ∀ k, t ((x k ^ (M + 1)) ^ ((Q - 1) / (M + 1))) = t (x k ^ (Q - 1)) := fun k => by
      rw [← pow_mul, Nat.mul_div_cancel' hNQ]
    unfold DworkSideSummandAllRanks
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hL, pow_zero, one_mul, ht]
    rw [hB, R.mul _ _ haQ hBQ, hρ2, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    ring

theorem sum_mul_sum_comm_weighted {S X : Type} (A : Finset S) (B : Finset X) (u : S → E) (C : E) (a : X → E)
    (f : S → X → E) :
    ∑ s ∈ A, u s * (C * ∑ ξ ∈ B, a ξ * f s ξ) = C * ∑ ξ ∈ B, a ξ * ∑ s ∈ A, u s * f s ξ := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [IsAlgClosed K]

theorem card_Hf (hN : ((M + 1 : ℕ) : K) ≠ 0) :
    ((Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₃ K (M + 1))).filter
      (fun ξ => ∏ k, ξ k = 1)).card = (M + 1) ^ M := by
  have hpos : 0 < M + 1 := Nat.succ_pos M
  rw [Finset.card_filter, sum_pi_cons, Finset.sum_comm]
  have : ∀ ξ ∈ Fintype.piFinset (fun _ : Fin M => RootsOfUnityFinset₃ K (M + 1)),
      ∑ a ∈ RootsOfUnityFinset₃ K (M + 1), (if ∏ k, (Fin.cons a ξ : Fin (M + 1) → K) k = 1 then 1 else 0) = 1 := by
    intro ξ hξ
    have hξ' := Fintype.mem_piFinset.1 hξ
    have hp1 : (∏ k, ξ k) ^ (M + 1) = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => (mem_rootsOfUnityFinset_iff₂ hpos).1 (hξ' i)
    have hp0 : ∏ k, ξ k ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ne_zero_of_mem_rootsOfUnityFinset₂ hpos (hξ' i)
    have hmem : (∏ k, ξ k)⁻¹ ∈ RootsOfUnityFinset₃ K (M + 1) := (mem_rootsOfUnityFinset_iff₂ hpos).2 (by rw [inv_pow, hp1, inv_one])
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · simp [Fin.prod_univ_succ, hp0]
    · intro b _ hb
      rw [if_neg]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      intro hc
      exact hb (eq_inv_of_mul_eq_one_left hc)
  rw [Finset.sum_congr rfl this, Finset.sum_const, Fintype.card_piFinset]
  simp [card_rootsOfUnityFinset₂ hN]
end
end DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
end
end
section

open scoped Classical
open Polynomial Finset

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
open DworkFamily.M

section
variable {K E : Type} [Field K] [Field E] {ρ : K → E} {Q : ℕ} {h : K} {M : ℕ}
variable [IsAlgClosed K] [CharZero E]

theorem sum_eq_sum_rootsOfUnity_tuples (hQ : 1 < Q) (t : K → E) (L : Fin (M + 1) → ℕ) (w : (Fin (M + 1) → K) → E) :
    ∑ ξ ∈ (Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₃ K (M + 1))).filter (fun ξ => ∏ k, ξ k = 1),
      (∏ i, t (ξ i) ^ L i)⁻¹ *
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₃ K ((Q - 1) * (M + 1))),
        (if ∀ i, x i ^ Q = ξ i * x i then w x else 0) =
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₃ K ((Q - 1) * (M + 1))),
      (if (∏ k, x k) ^ (Q - 1) = 1 then (∏ i, t (x i ^ (Q - 1)) ^ L i)⁻¹ * w x else 0) := by
  have hpos : 0 < M + 1 := Nat.succ_pos M
  have hVpos : 0 < (Q - 1) * (M + 1) := Nat.mul_pos (by omega) hpos
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Fintype.mem_piFinset.1 hx
  have hx0 : ∀ i, x i ≠ 0 := fun i => ne_zero_of_mem_rootsOfUnityFinset₂ hVpos (hx' i)
  have htw : ∀ ξ : Fin (M + 1) → K, (∀ i, x i ^ Q = ξ i * x i) → ξ = fun i => x i ^ (Q - 1) :=
    fun ξ hξ => funext fun i => (pow_sub_one_eq_of_pow_eq_mul₂ hQ (hx0 i) (hξ i)).symm
  by_cases c : (∏ k, x k) ^ (Q - 1) = 1
  · have hmem : (fun i => x i ^ (Q - 1)) ∈
        (Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₃ K (M + 1))).filter (fun ξ => ∏ k, ξ k = 1) := by
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
      · have := hx' i
        rw [mem_rootsOfUnityFinset_iff₂ hpos, ← pow_mul]
        exact (mem_rootsOfUnityFinset_iff₂ hVpos).1 this
      · rw [Finset.prod_pow]
        exact c
    rw [if_pos c, Finset.sum_eq_single_of_mem _ hmem]
    · rw [if_pos]
      intro i
      rw [← pow_succ]
      congr 1
      omega
    · intro b _ hb
      rw [if_neg, mul_zero]
      exact fun hc => hb (htw b hc)
  · rw [if_neg c]
    refine Finset.sum_eq_zero fun ξ hξ => ?_
    rw [if_neg, mul_zero]
    intro hc
    apply c
    have h2 := (mem_filter.1 hξ).2
    rw [htw ξ hc, Finset.prod_pow] at h2
    exact h2

theorem sum_eq_iterated_sum_rootsOfUnity (R : Rho ρ Q h) (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    (hN : ((M + 1 : ℕ) : K) ≠ 0) (hodd : Odd (M + 1)) (hNQ : (M + 1) ∣ Q - 1)
    (t : K → E) (L : Fin (M + 1) → ℕ) (hL : L 0 = 0) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₃ K ((Q - 1) * (M + 1))),
      (if (∏ k, x k) ^ (Q - 1) = 1 then
      (∏ i, t (x i ^ (Q - 1)) ^ L i)⁻¹ * ρ (x 0 ^ (M + 1) * DworkPartialFormAllRanks M x) else 0) =
      (((M + 1) ^ M : ℕ) : E) * ∑ y ∈ Fintype.piFinset (fun _ : Fin M => RootsOfUnityFinset₃ K (Q - 1)),
        ∑ z ∈ RootsOfUnityFinset₃ K (Q - 1), DworkSideSummandAllRanks ρ (fun y => t (y ^ ((Q - 1) / (M + 1)))) L z y := by
  rw [sum_pi_cons, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun x hx => sum_firstCoord_eq_rootsOfUnity_sum R hQ hadd hodd hNQ t L hL x hx).trans ?_
  have := sum_pow_pi (ι := Fin M) (B := E) (K := K) (by omega : 0 < Q - 1) hN
    (fun y => ∑ z ∈ RootsOfUnityFinset₃ K (Q - 1), DworkSideSummandAllRanks ρ (fun y => t (y ^ ((Q - 1) / (M + 1)))) L z y)
  rw [Fintype.card_fin] at this
  exact this

end
end DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
end
end
