import Mathlib

set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentMatchAlmostAll

theorem ext_inj {A S Ω : Type} [CommRing A] [CommRing S] [IsDomain S] [Field Ω] [IsAlgClosed Ω]
    (f : A →+* S) (hi : Function.Injective f) (hint : f.IsIntegral) (e : A →+* Ω) (he : Function.Injective e) :
    ∃ g : S →+* Ω, g.comp f = e := by
  algebraize [f, e]
  have : IsDomain A := hi.isDomain f
  have : Module.IsTorsionFree A S := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Module.IsTorsionFree A Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr he
  have : Algebra.IsIntegral A S := ⟨hint⟩
  have : Algebra.IsAlgebraic A S := Algebra.IsIntegral.isAlgebraic
  exact ⟨(IsAlgClosed.lift : S →ₐ[A] Ω).toRingHom, RingHom.ext fun a => (IsAlgClosed.lift : S →ₐ[A] Ω).commutes a⟩

theorem exists_ext {A S Ω : Type} [CommRing A] [CommRing S] [IsDomain S] [Field Ω] [IsAlgClosed Ω]
    (f : A →+* S) (hi : Function.Injective f) (hint : f.IsIntegral) (e : A →+* Ω) :
    ∃ g : S →+* Ω, g.comp f = e := by
  obtain ⟨Q, hQp, hQ⟩ : ∃ Q : Ideal S, Q.IsPrime ∧ Q.comap f = RingHom.ker e := by
    algebraize [f]
    have : Algebra.IsIntegral A S := ⟨hint⟩
    have : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
    obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) (RingHom.ker e) ⊥ (by
      intro a ha
      have : f a = 0 := ha
      rw [(map_eq_zero_iff f hi).mp this]; exact zero_mem _)
    exact ⟨Q, hQp, hQ⟩
  let f' : A ⧸ RingHom.ker e →+* S ⧸ Q := Ideal.quotientMap Q f hQ.ge
  have hi' : Function.Injective f' := Ideal.quotientMap_injective' hQ.le
  have hint' : f'.IsIntegral := by
    refine RingHom.IsIntegral.tower_top (Ideal.Quotient.mk (RingHom.ker e)) f' ?_
    rw [show f'.comp (Ideal.Quotient.mk (RingHom.ker e)) = (Ideal.Quotient.mk Q).comp f from Ideal.quotientMap_comp_mk _]
    exact hint.trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
  obtain ⟨g, hg⟩ := ext_inj f' hi' hint' (RingHom.kerLift e) (RingHom.kerLift_injective e)
  refine ⟨g.comp (Ideal.Quotient.mk Q), RingHom.ext fun a => ?_⟩
  exact RingHom.congr_fun hg (Ideal.Quotient.mk _ a)

theorem map_lin {A B ι : Type} [CommRing A] [CommRing B] (h : A →+* B) (s : Finset ι) (α : ι → A) :
    (∏ m ∈ s, (1 - C (α m) * X)).map h = ∏ m ∈ s, (1 - C (h (α m)) * X) := by
  simp [Polynomial.map_prod]

theorem map_quad {A B ι : Type} [CommRing A] [CommRing B] (h : A →+* B) (s : Finset ι) (cs : ι → A) :
    (∏ m ∈ s, (1 - C (cs m) * X ^ 2)).map h = ∏ m ∈ s, (1 - C (h (cs m)) * X ^ 2) := by
  simp [Polynomial.map_prod]

theorem pairs {T Ω : Type} [CommRing T] [Field Ω] [CharZero Ω] {N b : ℕ} (α : Fin N → T) (c0 : T) (cs : Fin b → T)
    (hsq : ∀ m, α m ^ 2 = c0 ^ 2 ∨ ∃ k, α m ^ 2 = cs k) [IsDomain T] (g : T →+* Ω) (E : Subfield Ω)
    (hco : ∀ k, (∏ m, (1 - C (g (α m)) * X)).coeff k ∈ E) (i : Fin b)
    (hi0 : g (cs i) ≠ 0) (hiE : g (cs i) ∈ E) (hns : ∀ z ∈ E, z ^ 2 ≠ g (cs i))
    (hd0 : g (cs i) ≠ g c0 ^ 2) (hd : ∀ k, k ≠ i → g (cs i) ≠ g (cs k))
    (m : Fin N) (hm : α m ^ 2 = cs i) : ∃ m', α m' = -α m := by
  obtain ⟨q, hq⟩ : (∏ m, (1 - C (g (α m)) * X)) ∈ Polynomial.lifts E.subtype :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun k => ⟨⟨_, hco k⟩, rfl⟩
  rw [coe_mapRingHom] at hq
  set z := g (α m) with hz
  have hz2 : z ^ 2 = g (cs i) := by rw [hz, ← map_pow, hm]
  have hz0 : z ≠ 0 := fun h => hi0 (by rw [← hz2, h]; ring)
  let s : E := ⟨(g (cs i))⁻¹, inv_mem hiE⟩
  have irr : Irreducible (X ^ 2 - C s : E[X]) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun w hw => ?_
    refine hns _ (inv_mem w.2) ?_
    rw [inv_pow, ← SubmonoidClass.coe_pow, hw]; exact inv_inv _
  have hmin : minpoly E z⁻¹ = X ^ 2 - C s := (minpoly.eq_of_irreducible_of_monic irr
    (by simp only [map_sub, map_pow, aeval_X, aeval_C, inv_pow, hz2]; exact sub_self _) (monic_X_pow_sub_C _ two_ne_zero)).symm
  have hae : ∀ u : Ω, aeval u q = ∏ m, (1 - g (α m) * u) := fun u => by
    have e : aeval u q = (q.map E.subtype).eval u := (eval_map E.subtype u).symm
    rw [e, hq, eval_prod]; simp
  have h1 : aeval z⁻¹ q = 0 := by
    rw [hae]; exact Finset.prod_eq_zero (Finset.mem_univ m) (by rw [← hz, mul_inv_cancel₀ hz0, sub_self])
  obtain ⟨r, hr⟩ := minpoly.dvd E z⁻¹ h1
  have h2 : aeval (-z⁻¹) q = 0 := by
    rw [hr, hmin, map_mul]
    have : aeval (-z⁻¹) (X ^ 2 - C s : E[X]) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C, neg_sq, inv_pow, hz2]
      exact sub_self _
    rw [this, zero_mul]
  rw [hae, Finset.prod_eq_zero_iff] at h2
  obtain ⟨m', -, hm'⟩ := h2
  have hgz : g (α m') = -z := by
    field_simp at hm'
    linear_combination hm'
  have hg2 : g (α m') ^ 2 = g (cs i) := by rw [hgz, neg_sq, hz2]
  have hm2 : α m' ^ 2 = cs i := by
    rcases hsq m' with h | ⟨k, h⟩
    · exact absurd (by rw [← hg2, ← map_pow, h, map_pow]) hd0
    · by_cases hk : k = i
      · rw [h, hk]
      · exact absurd (by rw [← hg2, ← map_pow, h]) (hd k hk)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hm2.trans hm.symm) with h | h
  · exfalso
    rw [h, ← hz] at hgz
    exact hz0 (self_eq_neg.mp hgz)
  · exact ⟨m', h⟩

theorem coeff_lin {L : Type} [CommRing L] {N : ℕ} (α : Fin N → L) :
    (∏ m, (1 - C (α m) * X)).coeff N = ∏ m, -α m := by
  have h := coeff_prod_of_natDegree_le (Finset.univ : Finset (Fin N)) (fun m => 1 - C (α m) * X) 1
    (fun m _ => by compute_degree)
  simpa [coeff_one, coeff_X] using h

theorem natDegree_quad {L : Type} [CommRing L] {b : ℕ} (cs : Fin b → L) :
    (∏ i, (1 - C (cs i) * X ^ 2)).natDegree ≤ 2 * b := by
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans (by simp [mul_comm]))
  compute_degree

theorem coeff_top {L : Type} [CommRing L] {b : ℕ} (t : L) (cs : Fin b → L) :
    ((1 - C t * X) * ∏ i, (1 - C (cs i) * X ^ 2)).coeff (2 * b + 1) = -t * ∏ i, -cs i := by
  have h := coeff_prod_of_natDegree_le (Finset.univ : Finset (Fin b)) (fun i => 1 - C (cs i) * X ^ 2) 2
    (fun m _ => by compute_degree)
  simp only [Finset.card_univ, Fintype.card_fin, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow] at h
  rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_eq_zero_of_natDegree_lt
    ((natDegree_quad cs).trans_lt (Nat.lt_succ_self _)), mul_comm 2 b, h]
  simp

theorem squares {L : Type} [Field L] {N b : ℕ} (hN : N = 2 * b + 1) (α : Fin N → L) (c0 : L) (cs : Fin b → L)
    (h0 : c0 ≠ 0) (hc : ∀ i, cs i ≠ 0)
    (htop : (∏ m, (1 - C (α m) * X)).coeff N = ((1 - C c0 * X) * ∏ i, (1 - C (cs i) * X ^ 2)).coeff N)
    (hQ : ∏ m, (1 - C (α m ^ 2) * X) = (1 - C (c0 ^ 2) * X) * ∏ i, (1 - C (cs i) * X) ^ 2) :
    (∀ m, α m ^ 2 = c0 ^ 2 ∨ ∃ k, α m ^ 2 = cs k) ∧ ∀ i, ∃ m, α m ^ 2 = cs i := by
  subst hN
  rw [coeff_lin, coeff_top] at htop
  have hne : ∀ m, α m ≠ 0 := fun m h => by
    have : (-c0) * ∏ i, -cs i ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr h0) (Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (hc i))
    exact this (htop.symm.trans (Finset.prod_eq_zero (Finset.mem_univ m) (by rw [h, neg_zero])))
  refine ⟨fun m => ?_, fun i => ?_⟩
  · have h := congr_arg (eval (α m ^ 2)⁻¹) hQ
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ m) (by simp [mul_inv_cancel₀ (pow_ne_zero 2 (hne m))])] at h
    have hm := pow_ne_zero 2 (hne m)
    rw [eval_mul, eval_prod, eq_comm, mul_eq_zero, Finset.prod_eq_zero_iff] at h
    rcases h with h | ⟨k, -, h⟩
    · left; simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X] at h
      exact ((mul_inv_eq_one₀ hm).mp (sub_eq_zero.mp h).symm).symm
    · right; refine ⟨k, ?_⟩
      simp only [eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X] at h
      have h := pow_eq_zero_iff two_ne_zero |>.mp h
      exact ((mul_inv_eq_one₀ hm).mp (sub_eq_zero.mp h).symm).symm
  · have h := congr_arg (eval (cs i)⁻¹) hQ
    rw [eval_prod, eval_mul, eval_prod, Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
      (by simp [mul_inv_cancel₀ (hc i)]), mul_zero, Finset.prod_eq_zero_iff] at h
    obtain ⟨m, -, h⟩ := h
    refine ⟨m, ?_⟩
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X] at h
    have := hc i
    field_simp at h; linear_combination -h

theorem sign {L : Type} [Field L] {N b : ℕ} (hN : N = 2 * b + 1) (h2 : (2 : L) ≠ 0) (α : Fin N → L) (c0 : L)
    (cs : Fin b → L) (hc : ∀ i, cs i ≠ 0) (hinj : Function.Injective cs)
    (htop : (∏ m, (1 - C (α m) * X)).coeff N = ((1 - C c0 * X) * ∏ i, (1 - C (cs i) * X ^ 2)).coeff N)
    (hp : ∀ i, ∃ m m', α m ^ 2 = cs i ∧ α m' = -α m) :
    ∏ m, (1 - C (α m) * X) = (1 - C c0 * X) * ∏ i, (1 - C (cs i) * X ^ 2) := by
  subst hN
  choose m m' hm hm' using hp
  have ha : ∀ i, α (m i) ≠ 0 := fun i h => hc i (by rw [← hm i, h]; ring)
  let σ : Fin b ⊕ Fin b → Fin (2 * b + 1) := Sum.elim m m'
  have key : ∀ x, α (σ x) ^ 2 = cs (Sum.elim id id x) := by
    rintro (i | i)
    · exact hm i
    · change α (m' i) ^ 2 = cs i; rw [hm' i, neg_sq]; exact hm i
  have hne : ∀ i, α (m i) ≠ α (m' i) := fun i h => by
    rw [hm' i] at h
    exact ha i ((mul_eq_zero.mp (show (2 : L) * α (m i) = 0 by linear_combination h)).resolve_left h2)
  have hσ : Function.Injective σ := by
    intro x y h
    have e : Sum.elim id id x = Sum.elim id id y := hinj (by rw [← key, ← key, h])
    rcases x with i | i <;> rcases y with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at e <;> subst e
    · rfl
    · exact absurd (congr_arg α h) (hne i)
    · exact absurd (congr_arg α h).symm (hne i)
    · rfl
  have hcard : ((Finset.univ.image σ)ᶜ).card = 1 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hσ]; simp; omega
  obtain ⟨m0, hm0⟩ := Finset.card_eq_one.mp hcard
  have e : ∏ k, (1 - C (α k) * X) = (1 - C (α m0) * X) * ∏ i, (1 - C (cs i) * X ^ 2) := by
    rw [← Finset.prod_mul_prod_compl (Finset.univ.image σ), hm0, Finset.prod_singleton, mul_comm,
      Finset.prod_image fun x _ y _ h => hσ h, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine congr_arg _ (Finset.prod_congr rfl fun i _ => ?_)
    change (1 - C (α (m i)) * X) * (1 - C (α (m' i)) * X) = _
    rw [hm' i, ← hm i, C_neg, C_pow]; ring
  rw [e, coeff_top, coeff_top] at htop
  have h : ∏ i, -cs i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (hc i)
  rw [e, neg_inj.mp (mul_right_cancel₀ h htop)]

section mat
variable {R : Type} [CommRing R] {n : ℕ}

theorem map_charpolyRev {S : Type} [CommRing S] (h : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    M.charpolyRev.map h = (M.map h).charpolyRev := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← coe_mapRingHom, RingHom.map_det]
  congr 1; ext i j : 2
  by_cases hij : i = j <;> simp [hij]

theorem coeff_charpolyRev_card (M : Matrix (Fin n) (Fin n) R) : M.charpolyRev.coeff n = (-1) ^ n * M.det := by
  nontriviality R
  rw [← Matrix.reverse_charpoly, coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    revAt_le le_rfl, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ← mul_assoc, ← pow_add,
    Even.neg_one_pow ⟨n, rfl⟩, one_mul]

theorem charpolyRev_sq (M : Matrix (Fin n) (Fin n) R) :
    (M * M).charpolyRev.comp (X ^ 2) = M.charpolyRev * M.charpolyRev.comp (-X) := by
  let Y : Matrix (Fin n) (Fin n) R[X] := M.map C
  have hc : ∀ (N : Matrix (Fin n) (Fin n) R) (q : R[X]), N.charpolyRev.comp q = (1 - q • N.map C).det := by
    intro N q
    rw [Matrix.charpolyRev, ← coe_compRingHom_apply, RingHom.map_det]
    congr 1; ext i j : 2
    by_cases hij : i = j <;> simp [hij, X_mul_C] <;> ring
  rw [hc, hc, Matrix.charpolyRev, ← Matrix.det_mul]
  congr 1
  rw [Matrix.map_mul, neg_smul, sub_neg_eq_add, sub_mul, mul_add, mul_add, mul_one, mul_one, one_mul,
    smul_mul_smul_comm, pow_two]
  abel

theorem sq_shape [IsDomain R] {b : ℕ} (M : Matrix (Fin n) (Fin n) R) (c0 : R) (cs : Fin b → R)
    (h : M.charpolyRev = (1 - C c0 * X) * ∏ i, (1 - C (cs i) * X ^ 2)) :
    (M * M).charpolyRev = (1 - C (c0 ^ 2) * X) * ∏ i, (1 - C (cs i) * X) ^ 2 := by
  apply expand_injective (R := R) (n := 2) two_pos
  rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, charpolyRev_sq, h]
  simp only [mul_comp, prod_comp, pow_comp, sub_comp, one_comp, C_comp, X_comp, neg_sq, C_pow,
    Finset.prod_pow]
  ring

end mat
end ArtinGaloisProofs.DescentMatchAlmostAll
