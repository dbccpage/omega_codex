import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl

noncomputable section
namespace ModularityOverCMFields
namespace RootOfUnityPowerSums
variable {R : Type} [CommRing R] [IsDomain R]

theorem one_sub_pow_dvd {l : ℕ} (hl : l.Prime) (hU : ∀ d : ℕ, ¬ l ∣ d → IsUnit (d : R)) {u : R} {N : ℕ}
    (hN : 0 < N) (h : u ^ N = 1) (h1 : u ≠ 1) : (1 - u) ^ (l - 1) ∣ (l : R) := by
  have hfin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, h⟩
  obtain ⟨m, hm⟩ : ∃ m, m = orderOf u := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ hfin.orderOf_pos
  have hm1 : m ≠ 1 := fun e => h1 (orderOf_eq_one_iff.1 (hm ▸ e))
  have P : IsPrimitiveRoot u m := hm ▸ IsPrimitiveRoot.orderOf u
  have : NeZero m := ⟨hm0.ne'⟩
  have key : eval 1 (cyclotomic m R) = ∏ μ ∈ primitiveRoots m R, (1 - μ) := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots P, eval_prod]; simp
  have each : ∀ μ ∈ primitiveRoots m R, 1 - u ∣ 1 - μ := by
    intro μ hμ
    have hμ' := (mem_primitiveRoots hm0).1 hμ
    obtain ⟨i, -, rfl⟩ := P.eq_pow_of_pow_eq_one hμ'.pow_eq_one
    simpa using sub_dvd_pow_sub_pow (1 : R) u i
  have D : (1 - u) ^ m.totient ∣ eval 1 (cyclotomic m R) := by
    rw [key, ← P.card_primitiveRoots, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ each
  have hφ : 0 < m.totient := Nat.totient_pos.2 hm0
  have unitCase : IsUnit (eval 1 (cyclotomic m R)) → (1 - u) ^ (l - 1) ∣ (l : R) := fun hu => by
    have : IsUnit (1 - u) := isUnit_of_dvd_unit ((dvd_pow_self _ hφ.ne').trans D) hu
    exact (this.pow _).dvd
  by_cases hpp : ∃ p k, p.Prime ∧ p ^ k = m
  · obtain ⟨p, k, hp, e⟩ := hpp
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
      rcases k with _ | j
      · exact absurd (by simpa using e.symm) hm1
      · exact ⟨j, rfl⟩
    have := Fact.mk hp
    have ev : eval 1 (cyclotomic m R) = p := by rw [← e]; exact eval_one_cyclotomic_prime_pow j
    by_cases hpl : p = l
    · subst hpl
      rw [ev] at D
      refine (pow_dvd_pow _ ?_).trans D
      rw [← e, Nat.totient_prime_pow_succ hp]
      exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
    · exact unitCase (ev ▸ hU p (fun hd => hpl ((Nat.prime_dvd_prime_iff_eq hl hp).1 hd).symm))
  · refine unitCase ?_
    rw [eval_one_cyclotomic_not_prime_pow]
    · exact isUnit_one
    · intro p hp k e; exact hpp ⟨p, k, hp, e⟩

theorem sub_pow_dvd {l : ℕ} (hl : l.Prime) (hU : ∀ d : ℕ, ¬ l ∣ d → IsUnit (d : R)) {a b : R} {N : ℕ}
    (hN : 0 < N) (ha : a ^ N = 1) (hb : b ^ N = 1) (hab : a ≠ b) : (a - b) ^ (l - 1) ∣ (l : R) := by
  have aa : a * a ^ (N - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hN]; exact ha
  have hu : (b * a ^ (N - 1)) ^ N = 1 := by
    rw [mul_pow, hb, one_mul, ← pow_mul, mul_comm, pow_mul, ha, one_pow]
  have h1 : b * a ^ (N - 1) ≠ 1 := fun e => hab (by linear_combination (-a) * e + b * aa)
  refine (pow_dvd_pow_of_dvd ⟨a ^ (N - 1), ?_⟩ _).trans (one_sub_pow_dvd hl hU hN hu h1)
  linear_combination -aa

omit [IsDomain R] in
theorem lin_ext (z c : Fin 4 → R) (L : R) (hp : ∀ n : ℕ, ∃ x, ∑ i, z i ^ n - ∑ i, c i ^ n = L * x) (f : R[X]) :
    ∃ x, ∑ i, f.eval (z i) - ∑ i, f.eval (c i) = L * x := by
  induction f using Polynomial.induction_on' with
  | add p q h₁ h₂ =>
    obtain ⟨x, hx⟩ := h₁
    obtain ⟨y, hy⟩ := h₂
    exact ⟨x + y, by simp only [eval_add, Finset.sum_add_distrib]; linear_combination hx + hy⟩
  | monomial n a =>
    obtain ⟨x, hx⟩ := hp n
    exact ⟨a * x, by simp only [eval_monomial, ← Finset.mul_sum]; linear_combination a * hx⟩

omit [IsDomain R] in
theorem sum_eval [DecidableEq R] (z : Fin 4 → R) (g : R → R) (t : R) (hg : ∀ i, z i ≠ t → g (z i) = 0) :
    ∑ i, g (z i) = ((Finset.univ.val.map z).count t : R) * g t := by
  have e : ∀ i ∈ (Finset.univ : Finset (Fin 4)), g (z i) = if t = z i then g t else 0 := fun i _ => by
    split_ifs with h
    · rw [← h]
    · exact hg i (Ne.symm h)
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Multiset.count_map]
  rfl

theorem multiset_eq_of_powerSum_congr [CharZero R] {l : ℕ} (hl : l.Prime) (hU : ∀ d : ℕ, ¬ l ∣ d → IsUnit (d : R))
    (hnl : ¬ IsUnit (l : R)) (h8 : 8 < l) (z c : Fin 4 → R) {N : ℕ} (hN : 0 < N)
    (hz : ∀ i, z i ^ N = 1 ∧ c i ^ N = 1)
    (hp : ∀ n : ℕ, ∃ x, ∑ i, z i ^ n - ∑ i, c i ^ n = (l : R) * x) :
    Finset.univ.val.map z = Finset.univ.val.map c := by
  classical
  refine Multiset.ext.2 fun t => ?_
  by_contra hne
  obtain ⟨A, hA⟩ : ∃ A : Finset R, A = Finset.univ.image z ∪ Finset.univ.image c := ⟨_, rfl⟩
  have hAroot : ∀ s ∈ A, s ^ N = 1 := by
    intro s hs
    rw [hA, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hs
    rcases hs with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · exact (hz i).1
    · exact (hz i).2
  have htA : t ∈ A := by
    by_contra hn
    have n1 : t ∉ Finset.univ.val.map z := fun h => by
      obtain ⟨i, -, e⟩ := Multiset.mem_map.1 h
      exact hn (hA ▸ Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e⟩))
    have n2 : t ∉ Finset.univ.val.map c := fun h => by
      obtain ⟨i, -, e⟩ := Multiset.mem_map.1 h
      exact hn (hA ▸ Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e⟩))
    exact hne (by rw [Multiset.count_eq_zero_of_notMem n1, Multiset.count_eq_zero_of_notMem n2])
  have hcard : (A.erase t).card ≤ 7 := by
    have h1 : (Finset.univ.image z).card ≤ 4 := by simpa using Finset.card_image_le (s := Finset.univ) (f := z)
    have h2 : (Finset.univ.image c).card ≤ 4 := by simpa using Finset.card_image_le (s := Finset.univ) (f := c)
    have h3 := Finset.card_union_le (Finset.univ.image z) (Finset.univ.image c)
    rw [Finset.card_erase_of_mem htA, hA]
    omega
  obtain ⟨f, hf⟩ : ∃ f : R[X], f = ∏ s ∈ A.erase t, (X - C s) := ⟨_, rfl⟩
  have ev : ∀ s, f.eval s = ∏ r ∈ A.erase t, (s - r) := fun s => by rw [hf, eval_prod]; simp
  have van : ∀ s ∈ A, s ≠ t → f.eval s = 0 := fun s hs h => by
    rw [ev]; exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, hs⟩) (sub_self s)
  obtain ⟨x, hx⟩ := lin_ext z c (l : R) hp f
  rw [sum_eval z (fun s => f.eval s) t fun i =>
        van _ (hA ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      sum_eval c (fun s => f.eval s) t fun i =>
        van _ (hA ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))] at hx
  have c1 : (Finset.univ.val.map z).count t ≤ 4 := by
    simpa using Multiset.count_le_card t (Finset.univ.val.map z)
  have c2 : (Finset.univ.val.map c).count t ≤ 4 := by
    simpa using Multiset.count_le_card t (Finset.univ.val.map c)
  have small : ∀ d : ℕ, 0 < d → d ≤ 4 → IsUnit (d : R) := fun d h0 h4 =>
    hU d (Nat.not_dvd_of_pos_of_lt h0 (by omega))
  have hunit : IsUnit (((Finset.univ.val.map z).count t : R) - ((Finset.univ.val.map c).count t : R)) := by
    rcases lt_or_gt_of_ne hne with h | h
    · have := (small _ (Nat.sub_pos_of_lt h) (by omega)).neg
      rwa [Nat.cast_sub h.le, neg_sub] at this
    · have := small _ (Nat.sub_pos_of_lt h) (by omega)
      rwa [Nat.cast_sub h.le] at this
  have hdiv : (l : R) ∣ f.eval t := by
    refine (hunit.dvd_mul_left).1 ⟨x, ?_⟩
    linear_combination hx
  have h5 : (f.eval t) ^ (l - 1) ∣ (l : R) ^ (A.erase t).card := by
    rw [ev, ← Finset.prod_pow, ← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr => ?_
    obtain ⟨h₁, h₂⟩ := Finset.mem_erase.1 hr
    exact sub_pow_dvd hl hU hN (hAroot t htA) (hAroot r h₂) (Ne.symm h₁)
  have h6 := (pow_dvd_pow_iff (Nat.cast_ne_zero.2 hl.ne_zero) hnl).1 ((pow_dvd_pow_of_dvd hdiv _).trans h5)
  omega

omit [IsDomain R] in
theorem unit_of_not_dvd [IsLocalRing R] {l : ℕ} (hl : l.Prime) (hnl : ¬ IsUnit (l : R)) (d : ℕ) (hd : ¬ l ∣ d) :
    IsUnit (d : R) := by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hd)
  have e' : (a : R) * l + (b : R) * d = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) e
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one e' with h | h
  · exact absurd (isUnit_of_mul_isUnit_right h) hnl
  · exact isUnit_of_mul_isUnit_right (by rwa [mul_comm] at h)

theorem not_unit (l : ℕ) [Fact l.Prime] : ¬ IsUnit (l : Ol l) := by
  rintro ⟨w, hw⟩
  have hl : l.Prime := Fact.out
  have h1 : (l : Ol l) * ((w⁻¹ : (Ol l)ˣ) : Ol l) = 1 := by rw [← hw]; simp
  have h2 : (l : Ql l) * (((w⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
    exact_mod_cast congrArg (Subtype.val) h1
  have h3 := congrArg (Valued.v : Valuation (Ql l) NNReal) h2
  rw [map_mul, map_one, PadicAlgCl.valuation_p] at h3
  have h4 : (Valued.v : Valuation (Ql l) NNReal) (((w⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) ≤ 1 :=
    ((w⁻¹ : (Ol l)ˣ) : Ol l).2
  have h5 : 1 / (l : NNReal) < 1 := by
    rw [div_lt_one (by exact_mod_cast hl.pos)]
    exact_mod_cast hl.one_lt
  exact absurd h3 (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' h4) h5))

end RootOfUnityPowerSums

theorem rtU : LocalGlobalTorsion.T.RtU := fun l _ z c h8 ⟨_, hN, hz⟩ hp =>
  RootOfUnityPowerSums.multiset_eq_of_powerSum_congr Fact.out (RootOfUnityPowerSums.unit_of_not_dvd Fact.out (RootOfUnityPowerSums.not_unit l)) (RootOfUnityPowerSums.not_unit l) h8 z c hN hz hp

end ModularityOverCMFields
