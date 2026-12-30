import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.Exact.Classes.Cyclotomic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Classes

open Polynomial (aeval)

variable (p : ℕ) [hp : Fact p.Prime] (X : Type) [AddCommGroup X]

theorem exists_injective_addChar (n : ℕ) [NeZero n] :
    ∃ ζ : AddChar (ZMod n) (PadicAlgCl p), Function.Injective ζ :=
  let ⟨_, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) n
  ⟨.zmodChar n h.pow_eq_one, fun x y he => ZMod.val_injective n (h.pow_inj x.val_lt y.val_lt he)⟩

theorem norm_prime_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

def transforms : Subalgebra ℤ_[p] (X → PadicAlgCl p) :=
  Algebra.adjoin ℤ_[p] (Set.range fun χ : AddChar X (PadicAlgCl p) => ⇑χ)

variable {p X} {Y : Type} [AddCommGroup Y] {F F' : X → PadicAlgCl p}

theorem comp_mem_transforms (χ : AddChar Y (PadicAlgCl p)) {f : X → Y} (h : ∀ x y, f (x + y) = f x + f y) :
    (fun x => χ (f x)) ∈ transforms p X :=
  Algebra.subset_adjoin ⟨χ.compAddMonoidHom (.mk' f h), rfl⟩

theorem comp_neg_mem_transforms (h : F ∈ transforms p X) : (fun x => F (-x)) ∈ transforms p X := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨χ, rfl⟩ := h; exact comp_mem_transforms χ neg_add
  | algebraMap c => exact algebraMap_mem _ c
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem h h'

theorem sum_mem_transforms {ι : Type} {s : Finset ι} {F : ι → X → PadicAlgCl p}
    (h : ∀ i, F i ∈ transforms p X) : (fun x => ∑ i ∈ s, F i x) ∈ transforms p X :=
  Finset.sum_fn s F ▸ sum_mem fun i _ => h i

theorem exists_aeval_eq {n : ℕ} [NeZero n] {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ n) {x : X}
    (hx : n • x = 0) (h : F ∈ transforms p X) :
    ∃ P : Polynomial ℤ_[p], aeval ζ P = F x ∧ aeval ζ⁻¹ P = F (-x) := by
  induction h using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨χ, rfl⟩ := h
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := χ x) (by simp [← χ.map_nsmul_eq_pow, hx])
    exact ⟨.X ^ i, by simp [hi, χ.map_neg_eq_inv]⟩
  | algebraMap c => exact ⟨.C c, by simp⟩
  | add _ _ _ _ h h' => obtain ⟨⟨P, h⟩, Q, h'⟩ := And.intro h h'; exact ⟨P + Q, by simp [h, h']⟩
  | mul _ _ _ _ h h' => obtain ⟨⟨P, h⟩, Q, h'⟩ := And.intro h h'; exact ⟨P * Q, by simp [h, h']⟩

theorem mul_apply_neg_pow_eq {k : ℕ} (hX : Nat.card X = p ^ k) (h : F ∈ transforms p X)
    (h' : F' ∈ transforms p X) {x : X} (hx : ∃ ω, IsOfFinOrder ω ∧ F x = ω * F' x) :
    (F x * F (-x)) ^ (p - 1) = (F' x * F' (-x)) ^ (p - 1) := by
  obtain ⟨ω, hω, hx⟩ := hx
  obtain ⟨j, n, hn, hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd hω.orderOf_pos.ne' p hp.out.ne_one
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (j + k + 1))
  have h0 : p ^ (j + k + 1) • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.1
    ((addOrderOf_dvd_natCard x).trans (hX ▸ pow_dvd_pow p (by omega)))
  obtain ⟨P, hP, hP'⟩ := exists_aeval_eq hζ h0 h
  obtain ⟨Q, hQ, hQ'⟩ := exists_aeval_eq hζ h0 h'
  rw [← hP, ← hP', ← hQ, ← hQ']
  refine mul_aeval_inv_pow_eq (ω := ω) hζ hn ?_ (by rwa [hP, hQ])
  rw [← pow_mul', ← orderOf_dvd_iff_pow_eq_one, hj]
  exact mul_dvd_mul_right (pow_dvd_pow p (by omega)) n

theorem norm_sum_le [Finite X] [Fintype Y] (h : F ∈ transforms p X) (j : Y →+ X) (x : X) :
    ‖∑ y, F (x + j y)‖ ≤ ‖(Fintype.card Y : PadicAlgCl p)‖ := by
  classical
  replace h : F ∈ Submodule.span ℤ_[p] (Set.range fun χ : AddChar X (PadicAlgCl p) => ⇑χ) :=
    (Burnside.adjoin_range_toSubmodule (R := ℤ_[p])
      ⟨⟨fun χ : AddChar X (PadicAlgCl p) => ⇑χ, rfl⟩, fun _ _ => rfl⟩).le h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨χ, rfl⟩ := h
    simp only [χ.map_add_eq_mul, ← Finset.mul_sum, norm_mul, χ.norm_apply, one_mul]
    change ‖∑ y, χ.compAddMonoidHom j y‖ ≤ _
    rw [AddChar.sum_eq_ite]
    split_ifs <;> simp
  | zero => simp
  | add _ _ _ _ h h' =>
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
  | smul c _ _ h =>
    simp only [Pi.smul_apply, ← Finset.smul_sum]
    rw [← algebraMap_smul ℚ_[p], norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans h

theorem norm_le_of_forall_ne [Finite X] [Fintype Y] (h : F ∈ transforms p X) (j : Y →+ X) {x : X} {m : ℕ}
    (hY : p ^ m ∣ Fintype.card Y) (hF : ∀ y ≠ 0, ‖F (x + j y)‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m) :
    ‖F x‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m := by
  classical
  obtain ⟨c, hc⟩ := hY
  rw [show F x = ∑ y, F (x + j y) + -∑ y ∈ .erase .univ 0, F (x + j y) by simp]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_sum_le h j x).trans ?_) ?_)
  · rw [hc, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ c)
  · rw [norm_neg]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun y hy => hF y (Finset.ne_of_mem_erase hy)

theorem norm_pow_sub_pow_le {k m : ℕ} {ζ : AddChar (ZMod (p ^ (k + m))) (PadicAlgCl p)}
    (hζ : Function.Injective ζ)
    {F F' : (Fin m → ZMod p) × ZMod (p ^ (k + m)) × (Fin (k + m + 1) → ZMod p) → PadicAlgCl p}
    (h : F ∈ transforms p _) (h' : F' ∈ transforms p _)
    (hF : ∀ u ≠ 0, ∀ z, ζ z ^ p ^ k ≠ 1 → ∀ v ≠ 0, ∃ ω, IsOfFinOrder ω ∧ F (u, z, v) = ω * F' (u, z, v)) :
    ‖F 0 ^ (2 * (p - 1)) - F' 0 ^ (2 * (p - 1))‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m := by
  obtain ⟨D, hD, hDF⟩ : ∃ D ∈ transforms p _,
      ∀ x, D x = (F x * F (-x)) ^ (p - 1) - (F' x * F' (-x)) ^ (p - 1) :=
    ⟨_, sub_mem (pow_mem (mul_mem h (comp_neg_mem_transforms h)) (p - 1))
      (pow_mem (mul_mem h' (comp_neg_mem_transforms h')) (p - 1)), fun _ => rfl⟩
  obtain ⟨E, hE, hED⟩ : ∃ E ∈ transforms p _, ∀ x, E x = (∑ i ∈ .range (p ^ k), ζ x.2.1 ^ i) * D x :=
    ⟨_, mul_mem (sum_mem_transforms (s := .range (p ^ k))
      (pow_mem (comp_mem_transforms ζ (f := fun x => x.2.1) fun _ _ => rfl))) hD, fun _ => rfl⟩
  suffices ‖D 0‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m by rwa [hDF, neg_zero, ← sq, ← sq, ← pow_mul, ← pow_mul] at this
  refine norm_le_of_forall_ne hD (.inl _ _) (by simp) fun u hu => ?_
  suffices ‖E (u, 0)‖ ≤ ‖(p : PadicAlgCl p)‖ ^ (k + m) by
    refine le_of_mul_le_mul_left ?_ (pow_pos (norm_pos_iff.2 (NeZero.ne (p : PadicAlgCl p))) k)
    rw [← pow_add ‖(p : PadicAlgCl p)‖]
    simpa [hED] using this
  refine norm_le_of_forall_ne hE (.comp (.inr _ _) (.inl _ _)) (by simp) fun z hz => ?_
  refine norm_le_of_forall_ne hE (.comp (.inr _ _) (.inr _ _)) ⟨p, by simp [pow_succ]⟩ fun v hv => ?_
  suffices E (u, z, v) = 0 by simp [this]
  rw [hED]
  by_cases h1 : ζ z ^ p ^ k = 1
  · rw [geom_sum_eq ((hζ.ne hz).trans_eq ζ.map_zero_eq_one), h1, sub_self, zero_div, zero_mul]
  · rw [hDF, mul_apply_neg_pow_eq (k := m + (k + m + (k + m + 1))) (by simp [← pow_add]) h h'
      (hF u hu z h1 v hv), sub_self, mul_zero]

end MainClauses.AnabelianReciprocity.Tower.Exact.Classes
