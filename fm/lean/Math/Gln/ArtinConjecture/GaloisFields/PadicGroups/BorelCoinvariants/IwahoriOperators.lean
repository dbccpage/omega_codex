import Gln.ArtinConjecture.GaloisFields.PadicGroups.BorelCoinvariants.DigitsMonomialUnipotentMatrices
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BorelFunctionalGoodOrdering
variable {x : LocalCorrespondence.LF} {m : ℕ}

structure IsIwahoriMatrix₃ (g : Matrix (Fin m) (Fin m) x.K) : Prop where
  int : ∀ a b, Valued.v (g a b) ≤ 1
  low : ∀ a b, b < a → Valued.v (g a b) < 1
  diagonalUnit₆ : ∀ a, Valued.v (g a a) = 1

theorem IsIwahoriMatrix₃.mul {g h : Matrix (Fin m) (Fin m) x.K} (hg : IsIwahoriMatrix₃ g) (hh : IsIwahoriMatrix₃ h) : IsIwahoriMatrix₃ (g * h) where
  int a b := by
    rw [Matrix.mul_apply]
    exact v_sum _ _ fun c _ => by rw [map_mul]; exact mul_le_one' (hg.int a c) (hh.int c b)
  low a b hab := by
    rw [Matrix.mul_apply]
    refine Valued.v.map_sum_lt one_ne_zero fun c _ => ?_
    rw [map_mul]
    rcases lt_or_ge c a with h | h
    · exact (mul_le_of_le_one_right' (hh.int c b)).trans_lt (hg.low a c h)
    · exact (mul_le_of_le_one_left' (hg.int a c)).trans_lt (hh.low c b (hab.trans_le h))
  diagonalUnit₆ a := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have e : Valued.v (g a a * h a a) = 1 := by rw [map_mul, hg.diagonalUnit₆, hh.diagonalUnit₆, one_mul]
    rw [Valuation.map_add_eq_of_lt_left, e]
    rw [e]
    refine Valued.v.map_sum_lt one_ne_zero fun c hc => ?_
    rw [map_mul]
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hc) with h' | h'
    · exact (mul_le_of_le_one_right' (hh.int c a)).trans_lt (hg.low a c h')
    · exact (mul_le_of_le_one_left' (hg.int a c)).trans_lt (hh.low c a h')

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def Fix (π : GL (Fin m) x.K →* Module.End ℂ V) (y : V) : Prop := ∀ g : GL (Fin m) x.K, IsIwahoriMatrix₃ g.val → π g y = y

def xk (k : Fin m) (c : x.K) : GL (Fin (m + 1)) x.K := tv k.castSucc k.succ c

def simpleReflectionMatrix (x : LocalCorrespondence.LF) (k : Fin m) : GL (Fin (m + 1)) x.K := pm x (Equiv.swap k.castSucc k.succ)

theorem xk_val_apply (k : Fin m) (c : x.K) (a b : Fin (m + 1)) : (xk k c).val a b =
    (if a = b then 1 else 0) + if a = k.castSucc ∧ b = k.succ then c else 0 :=
  transvectionGL_apply (Fin.castSucc_lt_succ (i := k)).ne c a b

theorem iwahori_xk_of_valuation_le_one (k : Fin m) {c : x.K} (hc : Valued.v c ≤ 1) : IsIwahoriMatrix₃ (xk k c).val where
  int a b := by rw [xk_val_apply]; refine v_add ?_ ?_ <;> split_ifs <;> simp [hc]
  low a b h := by
    rw [xk_val_apply, if_neg h.ne', if_neg]; · simp
    rintro ⟨rfl, rfl⟩; exact absurd h (Fin.castSucc_lt_succ (i := k)).le.not_gt
  diagonalUnit₆ a := by
    rw [xk_val_apply, if_pos rfl, if_neg]; · simp
    rintro ⟨h1, h2⟩; exact (Fin.castSucc_lt_succ (i := k)).ne (h1.symm.trans h2)

theorem simpleRootElement_add (k : Fin m) (c d : x.K) : xk k (c + d) = xk k c * xk k d := by
  refine Units.ext ?_
  have h := (Fin.castSucc_lt_succ (i := k)).ne
  simp only [xk, Units.val_mul, transvectionGL_val₂ h, transvection_mul_transvection_same _ _ h]

theorem simpleReflection_mul_self (k : Fin m) : simpleReflectionMatrix x k * simpleReflectionMatrix x k = 1 := by rw [simpleReflectionMatrix, ← permMatrixGL_mul₃, Equiv.swap_mul_self, pm_one]

theorem conj_apply (k : Fin m) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (a b : Fin (m + 1)) :
    ((simpleReflectionMatrix x k).val * M * (simpleReflectionMatrix x k).val) a b =
      M (Equiv.swap k.castSucc k.succ a) (Equiv.swap k.castSucc k.succ b) := by
  rw [simpleReflectionMatrix, mul_permMatrix_apply₅, permMatrix_mul_apply₇, Equiv.swap_inv]

theorem IsIwahoriMatrix₃.conj {k : Fin m} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K} (h : IsIwahoriMatrix₃ M)
    (h0 : Valued.v (M k.castSucc k.succ) < 1) : IsIwahoriMatrix₃ ((simpleReflectionMatrix x k).val * M * (simpleReflectionMatrix x k).val) where
  int a b := by rw [conj_apply]; exact h.int _ _
  diagonalUnit₆ a := by rw [conj_apply]; exact h.diagonalUnit₆ _
  low a b hab := by
    rw [conj_apply]
    by_cases e : a = k.succ ∧ b = k.castSucc
    · rw [e.1, e.2, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact h0
    · refine h.low _ _ ?_
      simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at e hab ⊢
      split_ifs <;> (try simp only [Fin.val_castSucc, Fin.val_succ]) <;> omega

def dg' (k : Fin m) (i : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (c : κ x) : x.K :=
  (i k.castSucc k.castSucc * dig c + i k.castSucc k.succ) / (i k.succ k.castSucc * dig c + i k.succ k.succ)

theorem den_one {k : Fin m} {i : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K} (h : IsIwahoriMatrix₃ i) (c : κ x) :
    Valued.v (i k.succ k.castSucc * dig c + i k.succ k.succ) = 1 := by
  rw [Valuation.map_add_eq_of_lt_right, h.diagonalUnit₆]
  rw [h.diagonalUnit₆, map_mul]
  exact (mul_le_of_le_one_right' (valuation_digit_le_one c)).trans_lt (h.low _ _ Fin.castSucc_lt_succ)

theorem dg'_int {k : Fin m} {i : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K} (h : IsIwahoriMatrix₃ i) (c : κ x) :
    Valued.v (dg' k i c) ≤ 1 := by
  rw [dg', map_div₀, den_one h, div_one]
  exact v_add (by rw [map_mul]; exact mul_le_one' (h.int _ _) (valuation_digit_le_one c)) (h.int _ _)

theorem dg'_inj {k : Fin m} {i : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K} (h : IsIwahoriMatrix₃ i) :
    Function.Injective fun c => mo (dg' k i c) := fun c d e => by
  simp only at e
  have h1 := valuation_sub_digit_residue_lt_one (dg'_int (k := k) h c)
  have h2 := valuation_sub_digit_residue_lt_one (dg'_int (k := k) h d)
  rw [← e] at h2
  have h3 : Valued.v (dg' k i c - dg' k i d) < 1 := by
    have := Valuation.map_sub Valued.v (dg' k i c - dig (mo (dg' k i c))) (dg' k i d - dig (mo (dg' k i c)))
    rw [sub_sub_sub_cancel_right] at this
    exact this.trans_lt (max_lt h1 h2)
  have nc : ∀ e : κ x, i k.succ k.castSucc * dig e + i k.succ k.succ ≠ 0 := fun e h0 => by
    have := den_one (k := k) h e; rw [h0, map_zero] at this; exact zero_ne_one this
  rw [dg', dg', div_sub_div _ _ (nc c) (nc d), map_div₀, map_mul, den_one h, den_one h, one_mul, div_one] at h3
  have hD : Valued.v (i k.castSucc k.castSucc * i k.succ k.succ - i k.castSucc k.succ * i k.succ k.castSucc) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_left, map_mul, h.diagonalUnit₆, h.diagonalUnit₆, one_mul]
    rw [map_mul, map_mul, h.diagonalUnit₆, h.diagonalUnit₆, one_mul]
    exact (mul_le_of_le_one_left' (h.int _ _)).trans_lt (h.low _ _ Fin.castSucc_lt_succ)
  refine eq_of_valuation_digit_sub_lt_one ?_
  rw [← one_mul (Valued.v (dig c - dig d)), ← hD, ← map_mul]
  convert h3 using 2
  ring

theorem move {k : Fin m} {i : GL (Fin (m + 1)) x.K} (h : IsIwahoriMatrix₃ i.val) (c : κ x) :
    ∃ i' : GL (Fin (m + 1)) x.K, IsIwahoriMatrix₃ i'.val ∧
      i * (xk k (dig c) * simpleReflectionMatrix x k) = xk k (dig (mo (dg' k i.val c))) * simpleReflectionMatrix x k * i' := by
  set d := dig (mo (dg' k i.val c)) with hd
  refine ⟨simpleReflectionMatrix x k * (xk k (-d) * i * xk k (dig c)) * simpleReflectionMatrix x k, ?_, ?_⟩
  · simp only [Units.val_mul]
    have hne := (Fin.castSucc_lt_succ (i := k)).ne
    refine IsIwahoriMatrix₃.conj (((iwahori_xk_of_valuation_le_one k (by rw [Valuation.map_neg]; exact valuation_digit_le_one _)).mul h).mul (iwahori_xk_of_valuation_le_one k (valuation_digit_le_one c))) ?_
    have e : ((xk k (-d)).val * i.val * (xk k (dig c)).val) k.castSucc k.succ =
        (dg' k i.val c - d) * (i.val k.succ k.castSucc * dig c + i.val k.succ k.succ) := by
      have nz : i.val k.succ k.castSucc * dig c + i.val k.succ k.succ ≠ 0 := fun h0 => by
        have := den_one (k := k) h c; rw [h0, map_zero] at this; exact zero_ne_one this
      simp only [xk, transvectionGL_val₂ hne]
      rw [mul_transvection_apply_same, transvection_mul_apply_same, transvection_mul_apply_same, sub_mul, dg',
        div_mul_cancel₀ _ nz]
      ring
    rw [e, map_mul, den_one h, mul_one]
    exact valuation_sub_digit_residue_lt_one (dg'_int h c)
  · have e : xk k d * simpleReflectionMatrix x k * (simpleReflectionMatrix x k * (xk k (-d) * i * xk k (dig c)) * simpleReflectionMatrix x k) =
        xk k d * (simpleReflectionMatrix x k * simpleReflectionMatrix x k) * xk k (-d) * i * xk k (dig c) * simpleReflectionMatrix x k := by group
    rw [e, simpleReflection_mul_self, mul_one, ← simpleRootElement_add, add_neg_cancel, show xk k (0 : x.K) = 1 from ?_, one_mul, mul_assoc]
    exact Units.ext (by simp [xk, transvectionGL_val₂ (Fin.castSucc_lt_succ (i := k)).ne])

def Aop (π : GL (Fin (m + 1)) x.K →* Module.End ℂ V) (k : Fin m) : Module.End ℂ V :=
  ∑ c : κ x, π (xk k (dig c) * simpleReflectionMatrix x k)

variable {π : GL (Fin (m + 1)) x.K →* Module.End ℂ V} {k : Fin m} {y : V}

theorem Aop_apply : Aop π k y = ∑ c : κ x, π (xk k (dig c) * simpleReflectionMatrix x k) y := LinearMap.sum_apply _ _ _

theorem Aop_fix (hy : Fix π y) : Fix π (Aop π k y) := fun g hg => by
  rw [Aop_apply, map_sum]
  refine Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 (dg'_inj (k := k) hg)) _ _ fun c => ?_
  obtain ⟨i', hi, e⟩ := move (k := k) hg c
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hy i' hi]

theorem sw_mul_xk_mul_sw_eq_tv (d : x.K) : simpleReflectionMatrix x k * xk k d * simpleReflectionMatrix x k = tv k.succ k.castSucc d := by
  refine Units.ext <| Matrix.ext fun a b => ?_
  rw [Units.val_mul, Units.val_mul, conj_apply, xk_val_apply, transvectionGL_apply (Fin.castSucc_lt_succ (i := k)).ne']
  simp [Equiv.swap_apply_eq_iff]

theorem iwahori_tv_of_valuation_lt_one {d : x.K} (hd : Valued.v d < 1) : IsIwahoriMatrix₃ (tv k.succ k.castSucc d).val := by
  rw [← sw_mul_xk_mul_sw_eq_tv, Units.val_mul, Units.val_mul]
  refine IsIwahoriMatrix₃.conj (iwahori_xk_of_valuation_le_one k hd.le) ?_
  rw [xk_val_apply, if_neg (Fin.castSucc_lt_succ (i := k)).ne, if_pos ⟨rfl, rfl⟩, zero_add]; exact hd

theorem lowerRoot_eq_root_mul_reflection_mul_iwahori {d : x.K} (hd : Valued.v d = 1) :
    ∃ i : GL (Fin (m + 1)) x.K, IsIwahoriMatrix₃ i.val ∧ tv k.succ k.castSucc d = xk k d⁻¹ * simpleReflectionMatrix x k * i := by
  have d0 : d ≠ 0 := fun e => by simp [e] at hd
  refine ⟨simpleReflectionMatrix x k * xk k (-d⁻¹) * tv k.succ k.castSucc d, ?_, ?_⟩
  · have hk := (Fin.castSucc_lt_succ (i := k))
    simp only [Units.val_mul, xk, simpleReflectionMatrix, transvectionGL_val₂ hk.ne, transvectionGL_val₂ hk.ne']
    have E : ∀ a b, ((pm x (Equiv.swap k.castSucc k.succ)).val * transvection k.castSucc k.succ (-d⁻¹) *
        transvection k.succ k.castSucc d) a b =
        if a = k.castSucc ∧ b = k.castSucc then d else if a = k.castSucc ∧ b = k.succ then 1 else
        if a = k.succ ∧ b = k.succ then -d⁻¹ else if a = b ∧ a ≠ k.succ then 1 else 0 := fun a b => by
      rw [Matrix.mul_assoc, permMatrix_mul_apply₇, Equiv.swap_inv]
      by_cases b1 : b = k.castSucc
      · subst b1
        rw [mul_transvection_apply_same]
        by_cases a1 : a = k.castSucc <;> by_cases a2 : a = k.succ <;>
          simp_all [transvection, Matrix.single, one_apply, Equiv.swap_apply_of_ne_of_ne, hk.ne, hk.ne', eq_comm]
      · rw [mul_transvection_apply_of_ne _ _ _ _ b1]
        by_cases a1 : a = k.castSucc <;> by_cases a2 : a = k.succ <;> by_cases b2 : b = k.succ <;>
          simp_all [transvection, Matrix.single, one_apply, Equiv.swap_apply_of_ne_of_ne, hk.ne, hk.ne', eq_comm]
    refine ⟨fun a b => ?_, fun a b hab => ?_, fun a => ?_⟩
    · rw [E]; split_ifs <;> simp [hd]
    · rw [E, if_neg, if_neg, if_neg, if_neg]
      · simp
      · rintro ⟨rfl, -⟩; exact hab.false
      · rintro ⟨rfl, rfl⟩; exact hab.false
      · rintro ⟨rfl, rfl⟩; exact hab.not_gt hk
      · rintro ⟨rfl, rfl⟩; exact hab.false
    · rw [E]; split_ifs with h1 h2 h3 h4 <;> simp [hd]
      exact absurd (by tauto) h3
  · have e : xk k d⁻¹ * simpleReflectionMatrix x k * (simpleReflectionMatrix x k * xk k (-d⁻¹) * tv k.succ k.castSucc d) =
        xk k d⁻¹ * (simpleReflectionMatrix x k * simpleReflectionMatrix x k) * xk k (-d⁻¹) * tv k.succ k.castSucc d := by group
    rw [e, simpleReflection_mul_self, mul_one, ← simpleRootElement_add, add_neg_cancel, show xk k (0 : x.K) = 1 from ?_, one_mul]
    exact Units.ext (by simp [xk, transvectionGL_val₂ (Fin.castSucc_lt_succ (i := k)).ne])

theorem Aop_sq (hy : Fix π y) :
    Aop π k (Aop π k y) = ((Fintype.card (κ x) : ℂ) - 1) • Aop π k y + (Fintype.card (κ x) : ℂ) • y := by
  have h0 : Valued.v (dig (mo (0 : x.K)) : x.K) < 1 := by
    have := valuation_sub_digit_residue_lt_one (z := (0 : x.K)) (by simp); rwa [zero_sub, Valuation.map_neg] at this
  have e : Aop π k (Aop π k y) = ∑ d : κ x, ∑ c : κ x, π (xk k (dig c) * tv k.succ k.castSucc (dig d)) y := by
    rw [Aop_apply (y := y), map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Aop_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Module.End.mul_apply, ← map_mul, ← sw_mul_xk_mul_sw_eq_tv]; congr 2; group
  rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ (mo (0 : x.K))), add_comm]
  congr 1
  · rw [Finset.sum_congr rfl (g := fun _ => Aop π k y) fun d hd => ?_]
    · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hu : Valued.v (dig d) = 1 := (valuation_digit_le_one d).eq_or_lt.resolve_right fun h => Finset.ne_of_mem_erase hd <|
      eq_of_valuation_digit_sub_lt_one ((Valuation.map_sub _ _ _).trans_lt (max_lt h h0))
    obtain ⟨i, hi, e⟩ := lowerRoot_eq_root_mul_reflection_mul_iwahori (k := k) hu
    have hi' : Valued.v (dig d)⁻¹ ≤ 1 := by rw [map_inv₀, hu, inv_one]
    conv_rhs => rw [← Aop_fix (k := k) hy (xk k (dig d)⁻¹) (iwahori_xk_of_valuation_le_one k hi'), Aop_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [e, ← mul_assoc, map_mul, Module.End.mul_apply, hy i hi, ← Module.End.mul_apply, ← map_mul, ← mul_assoc,
      ← mul_assoc, ← simpleRootElement_add, ← simpleRootElement_add, add_comm (dig c)]
  · rw [Finset.sum_congr rfl (g := fun _ => y) fun c _ => ?_, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ]
    exact hy _ (by rw [Units.val_mul]; exact (iwahori_xk_of_valuation_le_one k (valuation_digit_le_one c)).mul (iwahori_tv_of_valuation_lt_one h0))

theorem Aop_inj (hy : Fix π y) (h : Aop π k y = 0) : y = 0 := by
  have := Aop_sq (k := k) hy
  rw [h, map_zero, smul_zero, zero_add] at this
  exact (smul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end ArtinGaloisProofs.BorelFunctionalGoodOrdering
