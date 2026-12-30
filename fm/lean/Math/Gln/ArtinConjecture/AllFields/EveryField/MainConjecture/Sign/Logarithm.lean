import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.RingDefs
noncomputable section
namespace ArtinAllFields.EF.MC.CharacterRelations
open ArtinSoluble Iwasawa Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {C C' R R' : Type} [CommRing C] [CommRing C'] [CommRing R] [CommRing R'] [PComplete p R] [PComplete p R']

variable (p) in
theorem dvd_pow_sub (n : ℕ) : (p : ℤ[X]) ^ (n + 1) ∣ (1 + (p : ℤ[X]) * X) ^ p ^ n - 1 := by
  have (C : Type) [CommRing C] (z : C) : (p : C) ^ (n + 1) ∣ (1 + p * z) ^ p ^ n - 1 := by
    simpa only [one_pow] using dvd_sub_pow_of_dvd_sub (p := p) (a := 1 + p * z) (b := 1) (by simp) n
  exact this ℤ[X] X

variable (p) in
def lp (n : ℕ) (z : C) : C := aeval z (dvd_pow_sub p n).choose

theorem lp_spec (n) (z : C) : (1 + p * z) ^ p ^ n = 1 + p ^ (n + 1) * lp p n z := by
  simpa [sub_eq_iff_eq_add', lp] using congrArg (aeval z) (dvd_pow_sub p n).choose_spec

theorem map_lp (f : C →+* C') (n z) : f (lp p n z) = lp p n (f z) := (aeval_algHom_apply f.toIntAlgHom z _).symm

variable (C) in
theorem exists_cover : ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : CharZero D) (f : D →+* C), Function.Surjective f :=
  ⟨MvPolynomial C ℤ, inferInstance, inferInstance, inferInstance, (MvPolynomial.aeval id).toRingHom, fun x => ⟨.X x, by simp⟩⟩

theorem lp_add (n) : ∀ z w : C, lp p n (z + w + p * z * w) = lp p n z + lp p n w + p ^ (n + 1) * lp p n z * lp p n w := by
  obtain ⟨D, _, _, _, f, su⟩ := exists_cover C
  refine su.forall₂.2 fun z w => ?_
  simp only [← map_natCast f, ← map_pow, ← map_mul, ← map_add, ← map_lp]
  have := lp_spec (p := p) n (z + w + p * z * w)
  rw [show 1 + p * (z + w + p * z * w) = (1 + p * z) * (1 + p * w) by ring, mul_pow, lp_spec, lp_spec] at this
  exact congrArg f (mul_left_cancel₀ (pow_ne_zero (n + 1) (NeZero.ne (p : D))) (by linear_combination -this))

theorem lp_congr {z w : C} (e : p * z = p * w) (n) : p * lp p n z = p * lp p n w := by
  obtain ⟨c, h⟩ : z - w ∣ lp p n z - lp p n w := by simpa only [lp, ← eval_map_algebraMap] using sub_dvd_eval_sub z w _
  linear_combination p * h + c * e

variable [odd : Fact (p ≠ 2)]

theorem lp_succ (n) : ∀ z : C, (p : C) ^ (n + 1) ∣ lp p (n + 1) z - lp p n z := by
  obtain ⟨D, _, _, _, f, su⟩ := exists_cover C
  refine su.forall.2 fun z => ?_
  simp only [← map_natCast f, ← map_pow, ← map_sub, ← map_lp]
  have e := lp_spec (p := p) (n + 1) z
  rw [pow_succ p, pow_mul, lp_spec] at e
  have three : 3 ≤ p := lt_of_le_of_ne hp.1.two_le odd.1.symm
  obtain ⟨y, h⟩ := ZMod.exists_one_add_mul_pow_prime_eq (u := (p : D) ^ (n + 1)) (v := p ^ (n + 1)) hp.1 dvd_rfl
    (.trans ⟨p ^ n, by ring⟩ (pow_dvd_pow _ three)) (lp p n z)
  exact map_dvd f ⟨y, mul_left_cancel₀ (pow_ne_zero (n + 2) (NeZero.ne (p : D))) (by linear_combination h - e)⟩

theorem lp_mod (z : C) : ∀ n, (p : C) ∣ lp p n z - z
  | 0 => by
    obtain ⟨D, _, _, _, f, su⟩ := exists_cover C
    obtain ⟨z, rfl⟩ := su z
    have : z = lp p 0 z := by simpa [hp.1.ne_zero] using lp_spec (p := p) 0 z
    simp [← map_lp, ← this]
  | n + 1 => by simpa using ((dvd_pow_self _ n.succ_ne_zero).trans (lp_succ (p := p) n z)).add (lp_mod z n)

omit hp odd [PComplete p R] in
theorem dvd_form (ℓ : C →+ R) {n : ℕ} {z} (h : (p : C) ^ n ∣ z) : (p : R) ^ n ∣ ℓ z := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨ℓ c, by simp only [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul]⟩

scoped instance complete_p : IsAdicComplete (Ideal.span {(p : R)}) R := ‹PComplete p R›.1

omit odd in
theorem eq_of_dvd {x y : R} (h : ∀ n : ℕ, (p : R) ^ n ∣ x - y) : x = y :=
  sub_eq_zero.1 (IsHausdorff.haus' (I := Ideal.span {(p : R)}) _ (by simpa [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h))

variable (p) in
def lg (ℓ : C →+ R) (y : C) : R := Classical.epsilon fun x => ∀ z, y - 1 = p * z → ∀ n, (p : R) ^ n ∣ ℓ (p * lp p n z) - x

variable (ℓ : C →+ R) {y y' z : C}

theorem pow_dvd_partialLog_sub_formLog (e : y - 1 = p * z) (n) : (p : R) ^ n ∣ ℓ (p * lp p n z) - lg p ℓ y := by
  refine Classical.epsilon_spec (p := fun x => ∀ z, y - 1 = p * z → ∀ n, (p : R) ^ n ∣ ℓ (p * lp p n z) - x) ?_ z e n
  have iff (n : ℕ) (a b : R) : a ≡ b [SMOD (Ideal.span {(p : R)} ^ n • ⊤ : Submodule R R)] ↔ (p : R) ^ n ∣ a - b := by
    simp [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨x, h⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : R)}) (fun n => ℓ (p * lp p n z)) ((AdicCompletion.isAdicCauchy_iff (Ideal.span {(p : R)}) R fun n => ℓ (p * lp p n z)).2 fun n => by
    rw [iff, dvd_sub_comm, ← ℓ.map_sub, ← mul_sub]
    exact dvd_form ℓ (((pow_dvd_pow _ n.le_succ).trans (lp_succ n z)).mul_left _))
  exact ⟨x, fun w k n => lp_congr (e.symm.trans k) n ▸ (iff ..).1 (h n)⟩

theorem lg_eq (e : y - 1 = p * z) {x} (h : ∀ n, (p : R) ^ n ∣ ℓ (p * lp p n z) - x) : lg p ℓ y = x :=
  eq_of_dvd (p := p) fun n => by simpa using (h n).sub (pow_dvd_partialLog_sub_formLog ℓ e n)

theorem formLog_map {ℓ' : C' →+ R'} (f : C →+* C') (g : R →+ R') (e : ∀ c, ℓ' (f c) = g (ℓ c)) (h : (p : C) ∣ y - 1) : lg p ℓ' (f y) = g (lg p ℓ y) :=
  h.elim fun z h => lg_eq ℓ' (z := f z) (by simpa using congrArg f h) fun n => by simpa [← e, map_lp] using dvd_form g (pow_dvd_partialLog_sub_formLog ℓ h n)

theorem formLog_eq_sum_smul {ι : Type} (s : Finset ι) (c : ι → ℤ) (k : ι → C →+ R) (e : ∀ z, ℓ z = ∑ i ∈ s, c i • k i z) (h : (p : C) ∣ y - 1) :
    lg p ℓ y = ∑ i ∈ s, c i • lg p (k i) y :=
  h.elim fun z h => lg_eq ℓ h fun n => by
    simpa [e, mul_sub] using Finset.dvd_sum (s := s) fun i _ => (pow_dvd_partialLog_sub_formLog (k i) h n).mul_left (c i)

theorem formLog_mul (h : (p : C) ∣ y - 1) (h' : (p : C) ∣ y' - 1) : lg p ℓ (y * y') = lg p ℓ y + lg p ℓ y' := by
  obtain ⟨z, h⟩ := h
  obtain ⟨w, h'⟩ := h'
  refine lg_eq ℓ (z := z + w + p * z * w) (by linear_combination y' * h + (1 + p * z) * h') fun n => ?_
  convert ((pow_dvd_partialLog_sub_formLog ℓ h n).add (pow_dvd_partialLog_sub_formLog ℓ h' n)).add (dvd_form ℓ (z := p * (p ^ (n + 1) * lp p n z * lp p n w)) ⟨p * p * lp p n z * lp p n w, by ring⟩) using 1
  simp only [lp_add, mul_add, map_add]; abel

theorem formLog_one : lg p ℓ 1 = 0 := by simpa using formLog_mul (p := p) ℓ (y := 1) (y' := 1)

theorem formLog_prod {ι : Type} (s : Finset ι) {y : ι → C} (h : ∀ i, (p : C) ∣ y i - 1) :
    (p : C) ∣ ∏ i ∈ s, y i - 1 ∧ lg p ℓ (∏ i ∈ s, y i) = ∑ i ∈ s, lg p ℓ (y i) := by
  induction s using Finset.cons_induction with
  | empty => simp [formLog_one]
  | cons i s _ k =>
    rw [Finset.prod_cons, Finset.sum_cons, formLog_mul ℓ (h i) k.1, k.2]
    simpa using dvd_mul_sub_mul (h i) k.1

theorem formLog_pow (h : (p : C) ∣ y - 1) (n : ℕ) : (p : C) ∣ y ^ n - 1 ∧ lg p ℓ (y ^ n) = n • lg p ℓ y := by
  simpa using formLog_prod ℓ (.range n) fun _ => h

theorem mem_of_formLog_mem [CA.IsCNL R] {ι : Type} (ℓ : ι → C →+ R) (cut : ∀ J : Ideal R, ∃ S : Subring C, ∀ z, z ∈ S ↔ ∀ i, ℓ i z ∈ J) {J : Ideal R}
    (h : (p : C) ∣ y - 1) (H : ∀ i, lg p (ℓ i) y ∈ J) (i) : ℓ i y ∈ J := by
  obtain ⟨z, h⟩ := h
  have lin (i : ι) (z : C) : ℓ i (p * z) = ℓ i z * p := by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul']
  have key (n : ℕ) : ∀ i, ℓ i (p * z) ∈ Ideal.span {(p : R) ^ n} ⊔ J := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨S, hS⟩ := cut (Submodule.comap (LinearMap.mulRight R (p : R)) (Ideal.span {(p : R) ^ n} ⊔ J))
      simp only [Submodule.mem_comap, LinearMap.mulRight_apply, ← lin] at hS
      obtain ⟨w, e⟩ := lp_mod (p := p) (⟨z, (hS z).2 ih⟩ : S) (n + 1)
      replace e : lp p (n + 1) z = p * w + z := by
        have := congrArg S.subtype e
        rwa [map_sub, map_lp, map_mul, map_natCast, sub_eq_iff_eq_add] at this
      intro i
      obtain ⟨a, b, hb, e₁⟩ := Ideal.mem_span_singleton_sup.1 ((hS _).1 w.2 i)
      obtain ⟨c, e₂⟩ := pow_dvd_partialLog_sub_formLog (ℓ i) h (n + 1)
      rw [e, mul_add, map_add, lin] at e₂
      exact Ideal.mem_span_singleton_sup.2 ⟨c - a, _, J.sub_mem (H i) (J.mul_mem_left p hb), by linear_combination -e₂ - p * e₁⟩
  obtain ⟨S, hS⟩ := cut J
  rw [← Submodule.sub_mem_iff_left _ ((hS 1).1 S.one_mem i), ← map_sub, h, ← Submodule.Quotient.mk_eq_zero]
  refine IsHausdorff.haus' (I := IsLocalRing.maximalIdeal R) _ fun n => SModEq.zero.2 ?_
  obtain ⟨a, b, hb, e⟩ := Ideal.mem_span_singleton_sup.1 (key n i)
  rw [← e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero J).2 hb, add_zero, mul_comm, ← smul_eq_mul, Submodule.Quotient.mk_smul]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p R) n) trivial

end ArtinAllFields.EF.MC.CharacterRelations
