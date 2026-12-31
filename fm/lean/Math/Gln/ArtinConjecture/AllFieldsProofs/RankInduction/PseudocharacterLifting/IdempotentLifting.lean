import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.NyssenRouquierDualNumbers
open Polynomial

section
variable {k : Type} [Field k] {m : ℕ} (lam : Fin m → k)

noncomputable def lag (j : Fin m) : k[X] :=
  C (∏ l ∈ Finset.univ.erase j, (lam j - lam l))⁻¹ * ∏ l ∈ Finset.univ.erase j, (X - C (lam l))

noncomputable def nod : k[X] := ∏ l, (X - C (lam l))

variable {lam}

theorem eval_lagrangeBasisPoly₃ (hl : Function.Injective lam) (j l : Fin m) :
    (lag lam j).eval (lam l) = if l = j then 1 else 0 := by
  unfold lag
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  by_cases h : l = j
  · subst h
    rw [if_pos rfl, inv_mul_cancel₀]
    rw [Finset.prod_ne_zero_iff]
    intro a ha
    exact sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase ha) (hl e).symm
  · rw [if_neg h]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩) (sub_self _))

theorem nodal_dvd_lagrangeBasisPoly_mul (j l : Fin m) (h : j ≠ l) : nod lam ∣ lag lam j * lag lam l := by
  unfold lag nod
  have h1 := Finset.mul_prod_erase Finset.univ (fun a => X - C (lam a)) (Finset.mem_univ j)
  have h2 := Finset.mul_prod_erase (Finset.univ.erase l) (fun a => X - C (lam a)) (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)
  rw [← h1]
  rw [← h2]
  exact ⟨C (∏ a ∈ Finset.univ.erase j, (lam j - lam a))⁻¹ * C (∏ a ∈ Finset.univ.erase l, (lam l - lam a))⁻¹ *
    ∏ a ∈ (Finset.univ.erase l).erase j, (X - C (lam a)), by ring⟩

theorem dvd_sq_sub (hl : Function.Injective lam) (j : Fin m) : nod lam ∣ lag lam j * lag lam j - lag lam j := by
  have hr : (lag lam j - 1).IsRoot (lam j) := by
    simp [IsRoot, eval_lagrangeBasisPoly₃ hl j j]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hr
  have h1 := Finset.mul_prod_erase Finset.univ (fun a => X - C (lam a)) (Finset.mem_univ j)
  have e : lag lam j * lag lam j - lag lam j = lag lam j * (lag lam j - 1) := by ring
  rw [e, hq]
  unfold nod
  rw [← h1]
  unfold lag
  exact ⟨C (∏ l ∈ Finset.univ.erase j, (lam j - lam l))⁻¹ * q, by ring⟩

theorem eq_C_mul_nodal_of_eval_eq_zero (hl : Function.Injective lam) (p : k[X]) (hdeg : p.natDegree ≤ m) (c : k)
    (hc : p.coeff m = c) (hc0 : c ≠ 0) (hr : ∀ j, p.eval (lam j) = 0) : p = C c * nod lam := by
  have hd : nod lam ∣ p := Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hl)
    fun j => dvd_iff_isRoot.2 (hr j)
  obtain ⟨q, rfl⟩ := hd
  have hmon : (nod lam).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hnd : (nod lam).natDegree = m := by
    unfold nod
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero, coeff_zero] at hc
    exact hc0 hc.symm
  rw [hmon.natDegree_mul' hq0, hnd] at hdeg
  have hq : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have h1 : (nod lam).coeff m = 1 := by
    have := hmon.coeff_natDegree
    rwa [hnd] at this
  rw [hq, coeff_mul_C, h1, one_mul] at hc
  rw [hq, hc, mul_comm]
end

section
variable {k : Type} [Field k]


noncomputable abbrev polyInl : k[X] →+* (DualNumber k)[X] := mapRingHom (TrivSqZeroExt.inlHom k k)
noncomputable abbrev polynomialFstHom : (DualNumber k)[X] →+* k[X] := mapRingHom (TrivSqZeroExt.fstHom k k k).toRingHom

theorem polyFst_polyInl (p : k[X]) : polynomialFstHom (polyInl p) = p := by
  simp only [polynomialFstHom, polyInl, coe_mapRingHom, map_map]
  conv_rhs => rw [← Polynomial.map_id (p := p)]
  congr 1
  try exact RingHom.ext fun x => by simp

theorem mul_self_eq_zero_of_polyFst_eq_zero (Q : (DualNumber k)[X]) (hQ : polynomialFstHom Q = 0) : Q * Q = 0 := by
  refine Polynomial.ext fun n => ?_
  rw [coeff_mul, coeff_zero]
  apply Finset.sum_eq_zero
  intro x _
  have h1 : (Q.coeff x.1).fst = 0 := by
    have := congrArg (fun p => coeff p x.1) hQ
    simpa using this
  have h2 : (Q.coeff x.2).fst = 0 := by
    have := congrArg (fun p => coeff p x.2) hQ
    simpa using this
  ext
  · simp [h1]
  · simp [DualNumber.snd_mul, h1, h2]

theorem dvd_sq_polyInl (P : (DualNumber k)[X]) (g h : k[X]) (hg : g = polynomialFstHom P * h) : P ∣ polyInl g ^ 2 := by
  set Q := P - polyInl (polynomialFstHom P) with hQdef
  have hQ : polynomialFstHom Q = 0 := by rw [hQdef, map_sub, polyFst_polyInl, sub_self]
  have hQQ := mul_self_eq_zero_of_polyFst_eq_zero Q hQ
  have hg' : polyInl g = (P - Q) * polyInl h := by rw [hg, map_mul, hQdef]; ring
  refine ⟨(P - 2 * Q) * polyInl h ^ 2, ?_⟩
  rw [hg']
  linear_combination (polyInl h ^ 2) * hQQ

variable {m : ℕ} {lam : Fin m → k}

noncomputable def eP (lam : Fin m → k) (j : Fin m) : (DualNumber k)[X] := polyInl (3 * lag lam j ^ 2 - 2 * lag lam j ^ 3)

theorem polyFst_eP_eq (j : Fin m) : polynomialFstHom (eP lam j) = 3 * lag lam j ^ 2 - 2 * lag lam j ^ 3 := polyFst_polyInl _

theorem dvd_idempotentPoly_sq_sub (hl : Function.Injective lam) (P : (DualNumber k)[X]) (c : k) (hc : c ≠ 0) (hP : polynomialFstHom P = C c * nod lam)
    (j : Fin m) : P ∣ eP lam j * eP lam j - eP lam j := by
  obtain ⟨h, hh⟩ := dvd_sq_sub hl j
  have hg : lag lam j * lag lam j - lag lam j = polynomialFstHom P * (C c⁻¹ * h) := by
    rw [hh, hP, show C c * nod lam * (C c⁻¹ * h) = (C c * C c⁻¹) * (nod lam * h) by ring, ← C_mul,
      mul_inv_cancel₀ hc, C_1, one_mul]
  have h1 := dvd_sq_polyInl P _ _ hg
  refine h1.trans ⟨polyInl (4 * (lag lam j * lag lam j - lag lam j) - 3), ?_⟩
  unfold eP
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring

theorem dvd_idempotentPoly_mul_of_ne (P : (DualNumber k)[X]) (c : k) (hc : c ≠ 0) (hP : polynomialFstHom P = C c * nod lam)
    (j l : Fin m) (hjl : j ≠ l) : P ∣ eP lam j * eP lam l := by
  obtain ⟨h, hh⟩ := nodal_dvd_lagrangeBasisPoly_mul (lam := lam) j l hjl
  have hg : lag lam j * lag lam l = polynomialFstHom P * (C c⁻¹ * h) := by
    rw [hh, hP, show C c * nod lam * (C c⁻¹ * h) = (C c * C c⁻¹) * (nod lam * h) by ring, ← C_mul,
      mul_inv_cancel₀ hc, C_1, one_mul]
  have h1 := dvd_sq_polyInl P _ _ hg
  refine h1.trans ⟨polyInl ((3 - 2 * lag lam j) * (3 - 2 * lag lam l)), ?_⟩
  unfold eP
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring

theorem eval_polyFst_eP (hl : Function.Injective lam) (j l : Fin m) :
    (polynomialFstHom (eP lam j)).eval (lam l) = if l = j then 1 else 0 := by
  rw [polyFst_eP_eq]
  simp only [eval_sub, eval_mul, eval_pow, eval_ofNat, eval_lagrangeBasisPoly₃ hl]
  split_ifs <;> norm_num

theorem orth_of {B : Type} [Ring B] [Algebra (DualNumber k) B] (u : B) (hl : Function.Injective lam) (P : (DualNumber k)[X])
    (hu : aeval u P = 0) (c : k) (hc : c ≠ 0) (hP : polynomialFstHom P = C c * nod lam) :
    (∀ j l, j ≠ l → aeval u (eP lam j) * aeval u (eP lam l) = 0) ∧
    ∀ j, aeval u (eP lam j) * aeval u (eP lam j) = aeval u (eP lam j) := by
  refine ⟨fun j l hjl => ?_, fun j => ?_⟩
  · obtain ⟨q, hq⟩ := dvd_idempotentPoly_mul_of_ne P c hc hP j l hjl
    rw [← map_mul, hq, map_mul, hu, zero_mul]
  · obtain ⟨q, hq⟩ := dvd_idempotentPoly_sq_sub hl P c hc hP j
    rw [← sub_eq_zero, ← map_mul, ← map_sub, hq, map_mul, hu, zero_mul]
end

end ArtinAllFieldsProofs.NyssenRouquierDualNumbers
