import Mathlib
open Ideal Matrix
namespace ArtinSoluble.L.Crys
variable {R F n : Type} [CommRing R] [CommRing F]

def IsNonZeroDivisorMod (J : Ideal R) (c : R) : Prop := ∀ x, c * x ∈ J → x ∈ J

theorem IsNonZeroDivisorMod.pow {J : Ideal R} {c : R} (h : IsNonZeroDivisorMod J c) (N : ℕ) : IsNonZeroDivisorMod J (c ^ N) := by
  induction N with
  | zero => simp [IsNonZeroDivisorMod]
  | succ N ih => exact fun x k => h _ (ih _ (by rwa [← mul_assoc, ← pow_succ]))

theorem IsNonZeroDivisorMod.sup_pow {J : Ideal R} {c y : R} (hy : IsNonZeroDivisorMod J y) (h : IsNonZeroDivisorMod (span {y} ⊔ J) c) (N : ℕ) : IsNonZeroDivisorMod (span {y ^ N} ⊔ J) c := by
  induction N with
  | zero => simp [IsNonZeroDivisorMod]
  | succ N ih =>
    intro x hx
    obtain ⟨a, j, hj, e⟩ := mem_span_singleton_sup.1 hx
    obtain ⟨b, k, hk, rfl⟩ := mem_span_singleton_sup.1 (ih x (mem_span_singleton_sup.2 ⟨a * y, j, hj, by rw [← e]; ring⟩))
    have : c * b - a * y ∈ J := hy.pow N _ (by convert J.sub_mem hj (J.mul_mem_left c hk) using 1; linear_combination -e)
    obtain ⟨d, l, hl, rfl⟩ := mem_span_singleton_sup.1 (h b (mem_span_singleton_sup.2 ⟨a, _, this, by ring⟩))
    exact mem_span_singleton_sup.2 ⟨d, _, J.add_mem (J.mul_mem_right (y ^ N) hl) hk, by ring⟩

variable {O : Subring F}

def away (s : O) : Subring F where
  carrier := {x | ∃ N : ℕ, (s : F) ^ N * x ∈ O}
  one_mem' := ⟨0, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨N, h⟩ => ⟨N, by simpa using h⟩
  mul_mem' := fun ⟨N, h⟩ ⟨M, k⟩ => ⟨N + M, by convert mul_mem h k using 1; ring⟩
  add_mem' := fun ⟨N, h⟩ ⟨M, k⟩ => ⟨N + M, by
    convert add_mem (mul_mem (pow_mem s.2 M) h) (mul_mem (pow_mem s.2 N) k) using 1; ring⟩

theorem le_away (s : O) : O ≤ away s := fun x h => ⟨0, by simpa⟩

theorem away_ev {s : O} {x : F} (h : x ∈ away s) : ∀ᶠ N : ℕ in .atTop, (s : F) ^ N * x ∈ O := by
  obtain ⟨N, h⟩ := h
  filter_upwards [Filter.eventually_ge_atTop N] with M k
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le k
  convert mul_mem (pow_mem s.2 d) h using 1; ring

theorem away_mono {s s' : O} (h : s ∣ s') : away s ≤ away s' := by
  obtain ⟨d, rfl⟩ := h
  exact fun x ⟨N, h⟩ => ⟨N, by convert mul_mem (pow_mem d.2 N) h using 1; push_cast; ring⟩

theorem away_cancel {s s' : O} (h : s ∣ s') {x : F} (k : s * x ∈ away s') : x ∈ away s' := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨N, h⟩ := k
  exact ⟨N + 1, by convert mul_mem d.2 h using 1; push_cast; ring⟩

structure Coords (t : n → O) : Prop where
  unit : ∀ k, IsUnit (t k : F)
  reg : ∀ s, ∀ l ∉ s, IsNonZeroDivisorMod (span (t '' s)) (t l)
  three : ∃ k l m : n, l ≠ k ∧ m ≠ k ∧ m ≠ l

def kz [DecidableEq n] (t : n → O) (k l : n) : n → F := Pi.single k (t l : F) - Pi.single l (t k : F)

theorem koszul_vector_mem [DecidableEq n] (t : n → O) (k l j : n) : kz t k l j ∈ O := by
  refine sub_mem ?_ ?_ <;> rw [Pi.single_apply] <;> split_ifs <;> simp

@[simp] theorem dotProduct_koszul_vector [Fintype n] [DecidableEq n] (t : n → O) (k l : n) (x : n → F) : x ⬝ᵥ kz t k l = x k * t l - x l * t k := by
  simp [kz]

namespace Coords
variable {t : n → O} (h : Coords t)
include h

theorem hartogs {k l : n} (ne : l ≠ k) {x : F} (a : x ∈ away (t k)) (b : x ∈ away (t l)) : x ∈ O := by
  obtain ⟨N, a, b⟩ := ((away_ev a).and (away_ev b)).exists
  have := (IsNonZeroDivisorMod.sup_pow (J := ⊥) (y := t k) (c := t l) (by simpa using h.reg ∅ k) (by simpa using h.reg {k} l ne) N).pow N
  simp only [sup_bot_eq, IsNonZeroDivisorMod, mem_span_singleton] at this
  obtain ⟨y, e⟩ := this ⟨_, a⟩ ⟨⟨_, b⟩, by ext; push_cast; ring⟩
  rw [((h.unit k).pow N).mul_left_cancel (congrArg Subtype.val e)]
  exact y.2

theorem hartogs' (j : n) {x : F} (a : ∀ l ≠ j, x ∈ away (t l)) : x ∈ O := by
  obtain ⟨k, l, m, lk, mk, ml⟩ := h.three
  by_cases e : k = j
  · exact h.hartogs ml (a _ (e ▸ lk)) (a _ (e ▸ mk))
  by_cases f : l = j
  · exact h.hartogs mk (a _ e) (a _ (f ▸ ml))
  · exact h.hartogs lk (a _ e) (a _ f)

theorem cech (u : n → F) (hu : ∀ k l, u k - u l ∈ away (t k * t l)) :
    ∃ k l v, l ≠ k ∧ u k - v ∈ away (t k) ∧ u l - v ∈ away (t l) := by
  obtain ⟨k, l, m, lk, mk, ml⟩ := h.three
  obtain ⟨N, a, b, c⟩ := ((away_ev (hu k l)).and ((away_ev (hu k m)).and (away_ev (hu m l)))).exists
  have h1 := IsNonZeroDivisorMod.sup_pow (J := ⊥) (y := t k) (c := t l) (by simpa using h.reg ∅ k) (by simpa using h.reg {k} l lk) N
  have h2 := IsNonZeroDivisorMod.sup_pow (J := span {t l}) (y := t k) (c := t m) (by simpa using h.reg {l} k lk.symm)
    (by simpa [Set.image_pair, span_insert] using h.reg {k, l} m (by simp [mk, ml])) N
  rw [sup_bot_eq] at h1
  rw [sup_comm] at h2
  have := (h1.sup_pow h2 N).pow N ⟨_, a⟩
  simp only [← span_insert, mem_span_pair] at this
  obtain ⟨x, y, e⟩ := this ⟨⟨_, b⟩, ⟨_, c⟩, by ext; push_cast; ring⟩
  replace e := congrArg Subtype.val e
  push_cast at e
  obtain ⟨z, hz⟩ := ((h.unit k).pow N).dvd (a := (x : F))
  refine ⟨k, l, u k - z, lk, ⟨N, by simp [← hz]⟩, N, ?_⟩
  convert neg_mem y.2 using 1
  refine ((h.unit k).pow N).mul_left_cancel ?_
  rw [hz] at e
  linear_combination e

theorem gauge {I : Type} (E b : I → F) (hb : ∀ i, b i ∈ O) (un : ∀ k, ∃ i, b i = t k)
    (H : ∀ k, ∃ u, ∀ i, E i - u * b i ∈ away (t k)) : ∃ u, ∀ i, E i - u * b i ∈ O := by
  choose u hu using H
  obtain ⟨k, l, v, ne, x, y⟩ := h.cech u fun k l => by
    obtain ⟨i, e⟩ := un k
    refine away_cancel (dvd_mul_right _ _) ?_
    convert sub_mem (away_mono (dvd_mul_left _ (t k)) (hu l i)) (away_mono (dvd_mul_right _ _) (hu k i)) using 1
    rw [e]; ring
  have key (k i) (x : u k - v ∈ away (t k)) : E i - v * b i ∈ away (t k) := by
    convert add_mem (hu k i) (mul_mem x (le_away _ (hb i))) using 1; ring
  exact ⟨v, fun i => h.hartogs ne (key k i x) (key l i y)⟩

variable [Fintype n] [DecidableEq n]

theorem syzygy {E : n → O} (e : t ⬝ᵥ E = 0) (l : n) : E l ∈ span (Set.range t) := by
  refine span_mono (Set.image_subset_range _ _) (h.reg {l}ᶜ l (by simp) _ ?_)
  rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), add_eq_zero_iff_eq_neg] at e
  rw [e]
  exact neg_mem (Ideal.sum_mem _ fun k hk => mul_mem_right _ _ (subset_span ⟨k, by simpa using hk, rfl⟩))

theorem diagonal (M : Matrix n n F) (ξ : n → O)
    (hd : ∀ k l, (fun j => (t j : F)) ⬝ᵥ M *ᵥ kz t k l = (fun j => (ξ j : F)) ⬝ᵥ kz t k l)
    (H : ∀ l k j, k ≠ l → j ≠ l → j ≠ k → M j ⬝ᵥ kz t k l ∈ away (t l) ∧ M j ⬝ᵥ kz t j l - M k ⬝ᵥ kz t k l ∈ away (t l)) :
    (∀ k, ξ k ∈ span (Set.range t)) ∧ (ξ = 0 → ∃ (u : F) (v : n → F) (β : n → n → O), (∀ j k, β j k ∈ span (Set.range t)) ∧
      ∀ j k, M j k = β j k + (if j = k then u else 0) + v j * t k) := by
  have : Nontrivial n := by obtain ⟨k, l, _, e, _⟩ := h.three; exact ⟨_, _, e⟩
  obtain ⟨u, hu⟩ := h.gauge (I := n × n × n) (fun i => M i.1 ⬝ᵥ kz t i.2.1 i.2.2) (fun i => kz t i.2.1 i.2.2 i.1)
    (fun _ => koszul_vector_mem ..) (fun k => (exists_ne k).elim fun m e => ⟨(m, m, k), by simp [kz, e]⟩) fun l => by
      obtain ⟨m, hm⟩ := exists_ne l
      obtain ⟨u, e⟩ := (h.unit l).dvd (a := M m ⬝ᵥ kz t m l)
      have a (k j) (jl : j ≠ l) : M j ⬝ᵥ kz t k l - u * kz t k l j ∈ away (t l) := by
        by_cases kl : k = l
        · simp [kl, kz]
        by_cases jk : j = k
        · subst jk
          rw [show kz t j l j = t l by simp [kz, jl], mul_comm, ← e]
          by_cases jm : j = m
          · simp [jm]
          · exact (H l m j hm jl jm).2
        · simpa [kz, jl, jk] using (H l k j kl jl jk).1
      have b (k j) : M j ⬝ᵥ kz t k l - u * kz t k l j ∈ away (t l) := by
        rcases ne_or_eq j l with jl | rfl
        · exact a k j jl
        have : (fun i => (t i : F)) ⬝ᵥ (M *ᵥ kz t k j - u • kz t k j) ∈ away (t j) := by
          rw [dotProduct_sub, hd]
          exact le_away _ (by simpa [mul_comm] using (ξ k * t j - ξ j * t k).2)
        rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at this
        exact away_cancel dvd_rfl ((add_mem_cancel_right (Subring.sum_mem _ fun i hi =>
          mul_mem (le_away _ (t i).2) (a k i (Finset.ne_of_mem_erase hi)))).1 this)
      refine ⟨u, fun ⟨j, k, k'⟩ => away_cancel dvd_rfl ?_⟩
      convert sub_mem (mul_mem (le_away _ (t k').2) (b k j)) (mul_mem (le_away _ (t k).2) (b k' j)) using 1
      simp only [dotProduct_koszul_vector]
      simp only [kz, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> ring
  have (j : n) := h.gauge (fun k => M j k - if j = k then u else 0) (fun k => t k) (fun k => (t k).2) (fun k => ⟨k, rfl⟩) fun l => by
    obtain ⟨v, e⟩ := (h.unit l).dvd (a := M j l - if j = l then u else 0)
    refine ⟨v, fun k => ⟨1, ?_⟩⟩
    convert hu (j, k, l) using 1
    simp only [dotProduct_koszul_vector]
    simp only [kz, Pi.sub_apply, Pi.single_apply]
    split_ifs at e ⊢ <;> linear_combination (t k : F) * e
  choose v hv using this
  obtain ⟨β, hβ⟩ : ∃ β : n → n → O, ∀ j k, M j k = β j k + (if j = k then u else 0) + v j * t k :=
    ⟨fun j k => ⟨_, hv j k⟩, fun j k => by ring⟩
  let c (k) : O := ∑ j, t j * β j k - ξ k
  have hc (k l) : (c k : F) * t l = c l * t k := by
    have := hd k l
    rw [dotProduct_mulVec, dotProduct_koszul_vector, dotProduct_koszul_vector] at this
    simp only [vecMul, dotProduct, hβ, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    simp only [c]; push_cast
    linear_combination this
  obtain ⟨w, hw⟩ : ∃ w : O, ∀ k, c k = t k * w := by
    obtain ⟨l, m, ne⟩ := exists_pair_ne n
    obtain ⟨w, e⟩ := (h.unit l).dvd (a := (c l : F))
    have (k : n) : (c k : F) = t k * w := (h.unit l).mul_right_cancel (by rw [hc, e]; ring)
    exact ⟨⟨w, h.hartogs' l fun k _ => ⟨1, by simp [← this]⟩⟩, fun k => Subtype.ext (this k)⟩
  have ht (k) (x : O) : t k * x ∈ span (Set.range t) := mul_mem_right _ _ (subset_span ⟨k, rfl⟩)
  refine ⟨fun k => ?_, fun z => ⟨u + w, v, fun j k => β j k - if j = k then w else 0, fun j k => ?_, fun j k => ?_⟩⟩
  · convert Ideal.sub_mem _ (Ideal.sum_mem _ fun j (_ : j ∈ Finset.univ) => ht j (β j k)) (ht k w) using 1
    simp [← hw, c]
  · exact h.syzygy (E := fun j => β j k - if j = k then w else 0) (by simp [dotProduct, mul_sub, ← hw, c, z]) j
  · rw [hβ]; beta_reduce; split_ifs <;> push_cast <;> ring

end Coords
end ArtinSoluble.L.Crys
