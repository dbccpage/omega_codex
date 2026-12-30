import Mathlib

open Polynomial Finset

namespace PerfectRingCohomology.PhiModuleAlgebra
universe u
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p]

theorem exists_pow_prime_eq (p : ℕ) [Fact p.Prime] (c : K) : ∃ x : K, x ^ p = c :=
  IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
theorem ex_as (p : ℕ) [Fact p.Prime] (c : K) : ∃ x : K, x ^ p - x = c := by
  have h : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ p - (X + C c) : K[X]) (by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow, degree_X_add_C]; exact_mod_cast h), degree_X_pow]
    exact_mod_cast (by omega : p ≠ 0))
  exact ⟨x, by simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_C] at hx; linear_combination hx⟩

noncomputable def GG (p : ℕ) (a : ℕ → K) : ℕ → K[X]
  | 0 => - C (a 0)
  | i + 1 => X ^ (p - 1) * GG p a i ^ p - C (a (i + 1))
omit [IsAlgClosed K] [CharP K p] in
theorem natDegree_GG_succ_pos {a : ℕ → K} {i} (h : GG p a i ≠ 0) : 0 < (GG p a (i + 1)).natDegree := by
  have h1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [GG, natDegree_sub_C, natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h), natDegree_X_pow]
  omega
omit [IsAlgClosed K] [CharP K p] in
theorem langPolynomial_ne_zero {a : ℕ → K} (h : a 0 ≠ 0) : ∀ i, GG p a i ≠ 0
  | 0 => by simpa [GG] using h
  | i + 1 => fun e => by simpa [e] using natDegree_GG_succ_pos (langPolynomial_ne_zero h i)

variable {V : Type u} [AddCommGroup V] [Module K V] {φ : V →+ V}
omit [CharP K p] in
theorem ex_fix [Module.Finite K V] (hl : ∀ (a : K) v, φ (a • v) = a ^ p • φ v) (hi : ∀ v, φ v = 0 → v = 0)
    {v : V} (hv : v ≠ 0) : ∃ y, y ≠ 0 ∧ φ y = y := by
  classical
  have h1 : 1 < p := (Fact.out : p.Prime).one_lt
  have ex : ∃ k, ∃ a : ℕ → K, (∃ i < k, a i ≠ 0) ∧ ∑ i ∈ range k, a i • φ^[i] v = 0 := by
    obtain ⟨a, h, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun h : LinearIndependent K
      fun i : Fin (Module.finrank K V + 1) => φ^[i] v => by simpa using h.fintype_card_le_finrank
    refine ⟨_, fun j => if hj : j < Module.finrank K V + 1 then a ⟨j, hj⟩ else 0, ⟨i, i.2, by simpa only [dif_pos i.2] using hi⟩, ?_⟩
    rw [← h, Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp only [dif_pos j.2]
  obtain ⟨a, ⟨i, hi1, hi2⟩, ha⟩ := Nat.find_spec ex
  have mn := fun k => Nat.find_min ex (m := k)
  generalize Nat.find ex = k at *
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have mn' : ∀ b : ℕ → K, ∑ i ∈ range k, b i • φ^[i] v = 0 → ∀ i < k, b i = 0 := fun b hb i hi =>
    by_contra fun h => mn k (by omega) ⟨b, ⟨i, hi, h⟩, hb⟩
  have am : a k ≠ 0 := fun h => hi2 (by
    rw [sum_range_succ, h, zero_smul, add_zero] at ha
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi1 with h' | rfl
    exacts [mn' a ha i h', h])
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by
    rcases k with _ | k
    · simp [am, hv] at ha
    · rfl⟩
  have a0 : a 0 ≠ 0 := fun h => by
    choose r hr using exists_pow_prime_eq (K := K) p
    have := mn' (fun i => r (a (i + 1))) (hi _ (by
      rw [sum_range_succ', h, zero_smul, add_zero] at ha
      simpa only [map_sum, hl, hr, Function.iterate_succ_apply'] using ha)) m (by omega)
    exact am (by rw [← hr (a _), this, zero_pow (by omega)])
  obtain ⟨l, hl0⟩ := IsAlgClosed.exists_root (GG p a (m + 1))
    (natDegree_pos_iff_degree_pos.1 (natDegree_GG_succ_pos (langPolynomial_ne_zero a0 m))).ne'
  have l0 : l ≠ 0 := by
    rintro rfl
    simp [GG, zero_pow (show p - 1 ≠ 0 by omega), am] at hl0
  have key : ∀ k, φ (∑ i ∈ range k, (l * (GG p a i).eval l) • φ^[i] v) -
      ∑ i ∈ range k, (l * (GG p a i).eval l) • φ^[i] v =
      l • ∑ i ∈ range (k + 1), a i • φ^[i] v + (l * (GG p a k).eval l) • φ^[k] v := fun k => by
    induction k with
    | zero => simp [GG, mul_smul]
    | succ k ih =>
      have : l ^ p = l * l ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel h1.le]
      rw [sum_range_succ, map_add, add_sub_add_comm, ih, sum_range_succ _ (k + 1), hl,
        Function.iterate_succ_apply', GG, mul_pow, this]
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      module
  refine ⟨_, fun h => ?_, sub_eq_zero.1 ((key (m + 1)).trans (by rw [ha, hl0.eq_zero]; simp))⟩
  simpa [GG, l0, a0] using mn' _ h 0 (by omega)

omit [CharP K p] in
theorem span_fix (hl : ∀ (a : K) v, φ (a • v) = a ^ p • φ v) {w : V} (hw : w ∈ Submodule.span K {y | φ y = y}) :
    ∀ c : K, (∃ x ∈ Submodule.span K {y | φ y = y}, φ x = c • w) ∧
      (∃ x ∈ Submodule.span K {y | φ y = y}, φ x - x = c • w) ∧ φ (c • w) ∈ Submodule.span K {y | φ y = y} := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    intro c
    obtain ⟨r, hr⟩ := exists_pow_prime_eq p c
    obtain ⟨s, hs⟩ := ex_as p c
    have m := fun c : K => Submodule.smul_mem _ c (Submodule.subset_span (R := K) hy)
    exact ⟨⟨_, m r, by rw [hl, hy, hr]⟩, ⟨_, m s, by rw [hl, hy, ← sub_smul, hs]⟩, by rw [hl, hy]; exact m _⟩
  | zero => exact fun c => ⟨⟨0, zero_mem _, by simp⟩, ⟨0, zero_mem _, by simp⟩, by simp⟩
  | add x y _ _ a b =>
    intro c
    obtain ⟨⟨x1, a1, a2⟩, ⟨x2, a3, a4⟩, a5⟩ := a c
    obtain ⟨⟨y1, b1, b2⟩, ⟨y2, b3, b4⟩, b5⟩ := b c
    exact ⟨⟨_, add_mem a1 b1, by rw [map_add, a2, b2, smul_add]⟩,
      ⟨_, add_mem a3 b3, by rw [map_add, smul_add, ← a4, ← b4]; abel⟩, by
        rw [smul_add, map_add]; exact add_mem a5 b5⟩
  | smul e x _ a => intro c; rw [smul_smul]; exact a _

omit [CharP K p] in
theorem lang_top [Module.Finite K V] (hl : ∀ (a : K) v, φ (a • v) = a ^ p • φ v) (hi : ∀ v, φ v = 0 → v = 0) :
    Submodule.span K {y | φ y = y} = ⊤ := by
  by_contra h
  set W := Submodule.span K {y | φ y = y}
  have s := fun w (hw : w ∈ W) => by simpa only [one_smul] using span_fix hl hw 1
  let ψ : V ⧸ W →+ V ⧸ W := QuotientAddGroup.map W.toAddSubgroup W.toAddSubgroup φ fun w hw => (s w hw).2.2
  have e : ∀ v, ψ (W.mkQ v) = W.mkQ (φ v) := fun _ => rfl
  obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 h)
  obtain ⟨y, y0, hy⟩ := ex_fix (p := p) (K := K) (φ := ψ) (fun a v => by
    obtain ⟨v, rfl⟩ := W.mkQ_surjective v
    rw [← map_smul, e, e, hl, map_smul]) (fun v hv => by
    obtain ⟨v, rfl⟩ := W.mkQ_surjective v
    obtain ⟨x, x1, x2⟩ := (s _ ((Submodule.Quotient.mk_eq_zero W).1 hv)).1
    rw [← sub_eq_zero.1 (hi (x - v) (by rw [map_sub, x2, sub_self]))]
    exact (Submodule.Quotient.mk_eq_zero W).2 x1) (v := W.mkQ v) (mt (Submodule.Quotient.mk_eq_zero W).1 hv)
  obtain ⟨y, rfl⟩ := W.mkQ_surjective y
  obtain ⟨x, x1, x2⟩ := (s _ ((Submodule.Quotient.eq W).1 hy)).2.1
  refine y0 ((Submodule.Quotient.mk_eq_zero W).2 ?_)
  have : y - x ∈ W := Submodule.subset_span (show φ _ = _ by
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, x2])
  simpa using add_mem this x1

omit [IsAlgClosed K] in
theorem int_of_pow {a : K} (h : a ^ p = a) : ∃ z : ℤ, a = z := by
  have := (Subfield.mem_bot_iff_pow_eq_self K p).2 h
  exact ((mem_bot_iff_intCast p K).1 this).imp fun _ => Eq.symm

omit [CharP K p] in
theorem lang [Module.Finite K V] (hl : ∀ (a : K) v, φ (a • v) = a ^ p • φ v) (hi : ∀ v, φ v = 0 → v = 0) :
    (∃ (r : ℕ) (b : Module.Basis (Fin r) K V), (∀ k, φ (b k) = b k) ∧
      ∀ v k, b.repr (φ v) k = b.repr v k ^ p) ∧ ∀ v, ∃ x, φ x - x = v := by
  have h := lang_top hl hi
  refine ⟨?_, fun v => ?_⟩
  · obtain ⟨s, h1, h2, h3⟩ := exists_linearIndependent K {y | φ y = y}
    have : Fintype s := (h3.set_finite_of_isNoetherian).fintype
    let b := (Module.Basis.mk h3 (by rw [Subtype.range_coe, h2, h])).reindex (Fintype.equivFin s)
    have hb : ∀ k, φ (b k) = b k := fun k => by
      simp only [b, Module.Basis.reindex_apply, Module.Basis.mk_apply]; exact h1 (Subtype.mem _)
    refine ⟨_, b, hb, fun v k => ?_⟩
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum φ]
    simp only [hl, hb]
    exact congrFun (b.repr_sum_self _) k
  · obtain ⟨x, -, hx⟩ := (span_fix hl (w := v) (h ▸ Submodule.mem_top) 1).2.1
    exact ⟨x, by simpa using hx⟩
end PerfectRingCohomology.PhiModuleAlgebra
