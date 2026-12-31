import Mathlib
namespace ArtinAllFields.EF.An.Runge
open Filter Topology
variable {A ι : Type} [CommRing A] (q : ℕ) (B P : Subring A)

def fr : Subring A where
  carrier := {x | ∃ k : ℕ, q ^ k * x ∈ B}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := by simp
  mul_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem a b⟩
  add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert add_mem (nsmul_mem a (q ^ j)) (nsmul_mem b (q ^ i)) using 1; simp only [nsmul_eq_mul]; push_cast; ring⟩

def pb : Subring A where
  carrier := {x | ∃ k : ℕ, ∀ n : ℕ, q ^ k * x ^ n ∈ B}
  zero_mem' := ⟨0, by simpa using pow_mem B.zero_mem⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨i, a⟩ => ⟨i, fun n => by rw [neg_pow, mul_left_comm]; exact mul_mem (pow_mem (by simp) _) (a n)⟩
  mul_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, fun n => by rw [pow_add, mul_pow, mul_mul_mul_comm]; exact mul_mem (a n) (b n)⟩
  add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, fun n => by
    rw [add_pow, Finset.mul_sum]
    exact sum_mem fun k _ => by convert mul_mem (mul_mem (a k) (b (n - k))) (natCast_mem B (n.choose k)) using 1; ring⟩

def clo : Subring A where
  carrier := {x | x ∈ fr q B ∧ ∀ k : ℕ, ∃ b ∈ B, x - q ^ k * b ∈ P}
  zero_mem' := ⟨zero_mem _, fun _ => ⟨0, by simp⟩⟩
  one_mem' := ⟨one_mem _, fun _ => ⟨0, by simp⟩⟩
  neg_mem' h := ⟨neg_mem h.1, fun k => by obtain ⟨b, m, e⟩ := h.2 k; exact ⟨_, neg_mem m, by convert neg_mem e using 1; ring⟩⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun k => by
    obtain ⟨b, m, e⟩ := h.2 k
    obtain ⟨b', m', e'⟩ := h'.2 k
    exact ⟨_, add_mem m m', by convert add_mem e e' using 1; ring⟩⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, fun k => by
    obtain ⟨i, a⟩ := h.1
    obtain ⟨j, a'⟩ := h'.1
    obtain ⟨b, m, e⟩ := h.2 (k + j)
    obtain ⟨b', m', e'⟩ := h'.2 (k + i)
    exact ⟨_, sub_mem (add_mem (mul_mem a m') (mul_mem a' m)) (mul_mem (pow_mem (natCast_mem B q) (k + i + j)) (mul_mem m m')),
      by convert mul_mem e e' using 1; ring⟩⟩

def late (B : ℝ → Subring A) : Subring A where
  carrier := {x | ∀ᶠ r in 𝓝[<] 1, x ∈ B r}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := by rw [Set.mem_setOf] at *; filter_upwards [a, b] with r using add_mem
  mul_mem' a b := by rw [Set.mem_setOf] at *; filter_upwards [a, b] with r using mul_mem

variable {q B P} {x : A}

theorem mem_iff_eventually_mem_subring {B : ℝ → Subring A} : x ∈ late B ↔ ∀ᶠ r in 𝓝[<] 1, x ∈ B r := .rfl
theorem le_fr : B ≤ fr q B := fun _ h => ⟨0, by simpa⟩
theorem le_powerBounded : B ≤ pb q B := fun _ h => ⟨0, by simpa using pow_mem h⟩
theorem mem_adicClosure_of_mem (h : x ∈ fr q B) (k : x ∈ P) : x ∈ clo q B P := ⟨h, fun _ => ⟨0, by simpa⟩⟩

theorem ev_fr (h : x ∈ fr q B) : ∀ᶠ k : ℕ in atTop, q ^ k * x ∈ B := by
  obtain ⟨i, h⟩ := h
  filter_upwards [eventually_ge_atTop i] with k le
  rw [← pow_sub_mul_pow _ le, mul_assoc]; exact mul_mem (pow_mem (natCast_mem B q) _) h

theorem clo_le_clo_of_le {P' : Subring A} (le : P ≤ clo q B P') : clo q B P ≤ clo q B P' := fun x h => ⟨h.1, fun k => by
  obtain ⟨b, m, e⟩ := h.2 k
  obtain ⟨b', m', e⟩ := (le e).2 k
  exact ⟨_, add_mem m m', by convert e using 1; ring⟩⟩

open MvPolynomial in
theorem idem_mem {e z : A} (id : IsIdempotentElem e) (he : e ∈ pb q B) (hz : z ∈ pb q B) (h : e + q * z ∈ P) (q0 : q ≠ 0) : e ∈ clo q B P := by
  obtain ⟨i, a⟩ := he
  obtain ⟨j, b⟩ := hz
  refine ⟨⟨i, by simpa using a 1⟩, fun k => ?_⟩
  have bd (Q : MvPolynomial (Fin 2) ℤ) : q ^ (i + j) * aeval ![e, z] Q ∈ B := by
    induction Q using induction_on' with
    | monomial u c => convert mul_mem (intCast_mem B c) (mul_mem (a (u 0)) (b (u 1))) using 1; simp [aeval_monomial]; ring
    | add _ _ a b => rw [map_add, mul_add]; exact add_mem a b
  obtain ⟨Q, hQ⟩ := dvd_sub_pow_of_dvd_sub (p := q) (a := (X 0 + (q : MvPolynomial (Fin 2) ℤ) * X 1)) (b := X 0) (by simp) (k + i + j)
  have := congrArg (aeval ![e, z]) hQ
  simp [id.pow_eq (pow_ne_zero _ q0)] at this
  refine ⟨_, neg_mem (mul_mem (natCast_mem B q) (bd Q)), ?_⟩
  convert pow_mem h (q ^ (k + i + j)) using 1
  linear_combination -this

end ArtinAllFields.EF.An.Runge
