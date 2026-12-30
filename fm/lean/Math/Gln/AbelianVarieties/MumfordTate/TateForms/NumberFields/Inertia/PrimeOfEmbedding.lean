import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open scoped NumberField

namespace MumfordTateTateForms

noncomputable section

theorem lmC5_norm_le_one {F : Type*} [NormedField F] [IsUltrametricDist F] {x : F}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  by_contra h
  push_neg at h
  obtain ⟨p, hm, hp⟩ := hx
  have hx0 : 0 < ‖x‖ := lt_trans one_pos h
  set n := p.natDegree with hn
  have key : x ^ n = - ∑ i ∈ Finset.range n, (p.coeff i : F) * x ^ i := by
    have := hp
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree] at this
    simp only [eq_intCast, Int.cast_one, one_mul] at this
    linear_combination this
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by
    intro h0; rw [h0] at key; simp at key)
  have hb : ‖∑ i ∈ Finset.range n, (p.coeff i : F) * x ^ i‖ ≤ ‖x‖ ^ k := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    rw [norm_mul, norm_pow]
    have hi' : i ≤ k := by rw [Finset.mem_range] at hi; omega
    calc ‖(p.coeff i : F)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ k :=
          mul_le_mul (IsUltrametricDist.norm_intCast_le_one F _) (pow_le_pow_right₀ h.le hi')
            (by positivity) zero_le_one
      _ = ‖x‖ ^ k := one_mul _
  have h2 : ‖x‖ ^ n ≤ ‖x‖ ^ k := by rw [← norm_pow, key, norm_neg]; exact hb
  rw [hk, pow_succ] at h2
  nlinarith [pow_pos hx0 k]

theorem lmC5_mem (σ : ℂ ≃+* ℂ) {x : ℂ} (hx : x ∈ Qb) : σ x ∈ Qb := by
  rw [mem_algebraicClosure_iff] at hx ⊢
  exact hx.algHom (σ.toRingHom.toRatAlgHom)

def lmC5_res (σ : ℂ ≃+* ℂ) : Qb ≃+* Qb where
  toFun x := ⟨σ x, lmC5_mem σ x.2⟩
  invFun x := ⟨σ.symm x, lmC5_mem σ.symm x.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

@[simp] theorem lmC5_res_coe (σ : ℂ ≃+* ℂ) (x : Qb) : ((lmC5_res σ x : Qb) : ℂ) = σ x := rfl

instance lmC5_countable : Countable Qb := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (max_le Cardinal.mk_le_aleph0 le_rfl)

instance lmC5_algClosed : IsAlgClosed Qb := IsAlgClosure.isAlgClosed ℚ

theorem lmC5_ext (τ : Qb ≃+* Qb) : ∃ σ : ℂ ≃+* ℂ, ∀ x : Qb, σ x = τ x := by
  obtain ⟨σ, hσ⟩ := ext_hom (Qb.val : Qb →+* ℂ) ((Qb.val : Qb →+* ℂ).comp τ.toRingHom)
  exact ⟨σ, fun x => hσ x⟩

theorem lmC5_int_iff (x : Qb) : x ∈ integralClosure ℤ Qb ↔ IsIntegral ℤ x :=
  mem_integralClosure_iff ℤ Qb

def integralClosureRestrict (τ : Qb ≃+* Qb) : integralClosure ℤ Qb ≃+* integralClosure ℤ Qb where
  toFun b := ⟨τ b, (lmC5_int_iff _).2 (((lmC5_int_iff _).1 b.2).map τ.toRingHom.toIntAlgHom)⟩
  invFun b := ⟨τ.symm b,
    (lmC5_int_iff _).2 (((lmC5_int_iff _).1 b.2).map τ.symm.toRingHom.toIntAlgHom)⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

@[simp] theorem coe_integralClosureRestrict (τ : Qb ≃+* Qb) (b : integralClosure ℤ Qb) :
    ((integralClosureRestrict τ b : integralClosure ℤ Qb) : Qb) = τ b := rfl

section place

variable {q : ℕ} [Fact q.Prime] (ι : Qb →+* PadicAlgCl q)

theorem norm_embedding_integralClosure_le_one (b : integralClosure ℤ Qb) : ‖ι b‖ ≤ 1 :=
  lmC5_norm_le_one (((lmC5_int_iff _).1 b.2).map ι.toIntAlgHom)

def placePrimeIdeal : Ideal (integralClosure ℤ Qb) where
  carrier := {b | ‖ι b‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Subalgebra.coe_add, map_add] at ha hb ⊢
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c b hb := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul, norm_mul] at hb ⊢
    calc ‖ι c‖ * ‖ι b‖ ≤ 1 * ‖ι b‖ :=
          mul_le_mul_of_nonneg_right (norm_embedding_integralClosure_le_one ι c) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hb

theorem mem_placePrimeIdeal_iff (b : integralClosure ℤ Qb) : b ∈ placePrimeIdeal ι ↔ ‖ι b‖ < 1 := Iff.rfl

theorem norm_eq_one_of_notMem_placePrimeIdeal {b : integralClosure ℤ Qb} (h : b ∉ placePrimeIdeal ι) : ‖ι b‖ = 1 :=
  le_antisymm (norm_embedding_integralClosure_le_one ι b) (not_lt.1 h)

instance placePrimeIdeal_isPrime : (placePrimeIdeal ι).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : integralClosure ℤ Qb) ∈ placePrimeIdeal ι := h ▸ Submodule.mem_top
    rw [mem_placePrimeIdeal_iff] at h1
    simp at h1
  mem_or_mem' {a b} hab := by
    by_contra hn
    push_neg at hn
    rw [mem_placePrimeIdeal_iff] at hab
    simp only [Subalgebra.coe_mul, map_mul, norm_mul, norm_eq_one_of_notMem_placePrimeIdeal ι hn.1, norm_eq_one_of_notMem_placePrimeIdeal ι hn.2,
      mul_one] at hab
    exact lt_irrefl _ hab

end place

end

end MumfordTateTateForms
