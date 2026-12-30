import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Decomposition

namespace AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_rootOfUnity_sub_one_inv_le {l : ℕ} {lam : ℂ_[p]} (hl : lam ^ p ^ l = 1) (h1 : lam ≠ 1) :
    ‖lam - 1‖⁻¹ ≤ pRpowInvSubOne p := by
  have hp1 : (1 : ℝ) < p := one_lt_cast_prime_real
  have hpos : 0 < orderOf lam := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
    ⟨p ^ l, pow_pos hp.out.pos l, hl⟩)
  obtain ⟨i, hil, hi⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hl)
  have hprim : IsPrimitiveRoot lam (p ^ i) := by rw [← hi]; exact IsPrimitiveRoot.orderOf lam
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      exact absurd (by simpa using hprim.pow_eq_one) h1
    · exact h0
  have hn := normRootOfUnitySubOne_holds p i hi1 lam hprim
  set s := ‖lam - 1‖ with hs
  have hs0 : 0 < s := by
    rw [hs, norm_pos_iff, sub_ne_zero]; exact h1
  have hs1 : s ≤ 1 := by
    have hl1 : ‖lam‖ = 1 := norm_eq_one_of_pow_eq_one₂ (pow_ne_zero l hp.out.ne_zero) hl
    rw [hs, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max lam (-1)).trans ?_
    rw [hl1, norm_neg, norm_one, max_self]
  have htot : p - 1 ≤ Nat.totient (p ^ i) := by
    rw [Nat.totient_prime_pow hp.out (by omega)]
    exact Nat.le_mul_of_pos_left _ (pow_pos hp.out.pos _)
  have hsp : (p : ℝ)⁻¹ ≤ s ^ (p - 1) := by
    rw [← hn]; exact pow_le_pow_of_le_one hs0.le hs1 htot
  have hp10 : (p - 1 : ℕ) ≠ 0 := by have := hp.out.two_le; omega
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  have hroot : (p : ℝ)⁻¹ ^ (1 / ((p : ℝ) - 1)) ≤ s := by
    have h := Real.rpow_le_rpow (by positivity) hsp (by positivity : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast hs0.le hp10, hcast] at h
    rw [one_div]; exact h
  have hone : pRpowInvSubOne p * (p : ℝ)⁻¹ ^ (1 / ((p : ℝ) - 1)) = 1 := by
    rw [pRpowInvSubOne, ← Real.mul_rpow (by positivity) (by positivity), mul_inv_cancel₀ (by positivity),
      Real.one_rpow]
  have key : 1 ≤ pRpowInvSubOne p * s := by
    calc (1 : ℝ) = pRpowInvSubOne p * (p : ℝ)⁻¹ ^ (1 / ((p : ℝ) - 1)) := hone.symm
      _ ≤ pRpowInvSubOne p * s := mul_le_mul_of_nonneg_left hroot (by
          have := pRpowInvSubOne_ge1 (p := p); linarith)
  rw [inv_le_iff_one_le_mul₀ hs0]
  linarith [key, mul_comm s (pRpowInvSubOne p)]

theorem galois_smul_pow_smul_eq_pow_succ (γ : baseGaloisGroup p) (i : ℕ) (x : ℂ_[p]) :
    γ • ((γ ^ i) • x) = (γ ^ (i + 1)) • x := by
  rw [← AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_mul_smul, pow_succ']

theorem galois_pow_smul_eq_of_smul_eq (γ : baseGaloisGroup p) {b : ℂ_[p]} (hb : γ • b = b) (i : ℕ) :
    (γ ^ i) • b = b := by
  induction i with
  | zero => rw [pow_zero]; exact AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_one_smul b
  | succ i ih => rw [← galois_smul_pow_smul_eq_pow_succ, ih, hb]

section Zeta

variable {ζ : ℕ → ℂ_[p]} (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)

include hζ in
theorem exists_component_eq_sub_smul_norm_le (hp3 : 3 ≤ p) {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) (γ : baseGaloisGroup p)
    (hγ : ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ))) {M : ℝ} {k : ℕ} (hk0 : k ≠ 0)
    (hkN : k < p ^ (n - l)) {a : ℂ_[p]} (ha : a ∈ cyclotomicLayer p (ζ l)) (haM : ‖a‖ ≤ M) :
    ∃ V ∈ cyclotomicTowerClosure p, ζ n ^ k * a = V - γ • V ∧ ‖V‖ ≤ pRpowInvSubOne p * M := by
  have hp1 : (1 : ℝ) < p := one_lt_cast_prime_real
  have hp2 : p ≠ 2 := by omega
  set z := ζ n ^ k with hz
  have hzn : z ^ p ^ n = 1 := by
    rw [hz, ← pow_mul, mul_comm, pow_mul, (hζ n).pow_eq_one, one_pow]
  have hzl : z ^ p ^ l ≠ 1 := by
    intro h1
    rw [hz, ← pow_mul, (hζ n).pow_eq_one_iff_dvd] at h1
    have he : p ^ n = p ^ (n - l) * p ^ l := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [he] at h1
    have := Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos l) h1
    exact hk0 (Nat.eq_zero_of_dvd_of_lt this hkN)
  obtain ⟨j, hjn, hj⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hzn)
  have hzp : IsPrimitiveRoot z (p ^ j) := by rw [← hj]; exact IsPrimitiveRoot.orderOf z
  have hlj : l < j := by
    by_contra hc'
    push_neg at hc'
    apply hzl
    have e : p ^ l = p ^ j * p ^ (l - j) := by rw [← pow_add, Nat.add_sub_cancel' hc']
    rw [e, pow_mul, hzp.pow_eq_one, one_pow]
  set t := j - l - 1 with ht
  set σ : baseGaloisGroup p := γ ^ (p ^ t) with hσ
  have hχσ : ‖cyclotomicCharValue p σ - 1‖ = (p : ℝ) ^ (-((j - 1 : ℕ) : ℤ)) := by
    have e1 : cyclotomicCharValue p σ = cyclotomicCharValue p γ ^ (p ^ t) := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertiaCyclotomicChar_pow γ (p ^ t)
    rw [e1, AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.lifting_the_exponent_norm_pow_prime_pow_sub_one hp2 hl hγ t]
    congr 3; omega
  have hzpl : IsPrimitiveRoot (z ^ p ^ l) (p ^ (j - l)) := by
    have := isPrimitiveRoot_pow_prime_pow_sub (p := p) (Nat.sub_le j l) hzp
    rwa [Nat.sub_sub_self hlj.le] at this
  have hfix : σ • (z ^ p ^ l) = z ^ p ^ l := by
    refine ((AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.fixesRootOfUnityIff_holds (p := p)) (j - l) _ hzpl σ).2 ?_
    rw [hχσ]
    exact zpow_le_zpow_right₀ hp1.le (by omega)
  have hmove : σ • z ≠ z := by
    intro hf
    have h2 := ((AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.fixesRootOfUnityIff_holds (p := p)) j z hzp σ).1 hf
    rw [hχσ] at h2
    have h3 := (zpow_le_zpow_iff_right₀ hp1).1 h2
    omega
  have hz0 : z ≠ 0 := hzp.ne_zero (pow_ne_zero _ hp.out.ne_zero)
  set lam := σ • z * z⁻¹ with hlam
  have hlam_l : lam ^ p ^ l = 1 := by
    rw [hlam, mul_pow, ← AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_pow, hfix, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hz0)]
  have hsz : σ • z = lam * z := by rw [hlam, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
  have hlam1 : lam ≠ 1 := by
    intro h1
    apply hmove
    rw [hsz, h1, one_mul]
  have hlamK : lam ∈ cyclotomicLayer p (ζ l) := mem_cyclotomicLayer_of_pow_eq_one₂ hζ hlam_l
  have h1l : 1 - lam ≠ 0 := sub_ne_zero.2 (Ne.symm hlam1)
  set b := a * (1 - lam)⁻¹ with hb
  have hbK : b ∈ cyclotomicLayer p (ζ l) := mul_mem ha (inv_mem (sub_mem (one_mem _) hlamK))
  have hγb : γ • b = b := smul_eq_of_mem_cyclotomicLayer_of_level hζ γ (le_of_eq hγ) hbK
  have hσb : σ • b = b := galois_pow_smul_eq_of_smul_eq γ hγb _
  have hz1 : ‖z‖ = 1 := norm_eq_one_of_pow_eq_one₂ (pow_ne_zero n hp.out.ne_zero) hzn
  have hM0 : 0 ≤ M := (norm_nonneg a).trans haM
  have hri := pRpowInvSubOne_ge1 (p := p)
  have hbn : ‖z * b‖ ≤ pRpowInvSubOne p * M := by
    rw [norm_mul, hz1, one_mul, hb, norm_mul, norm_inv, norm_sub_rev 1 lam]
    calc ‖a‖ * ‖lam - 1‖⁻¹ ≤ M * pRpowInvSubOne p :=
          mul_le_mul haM (norm_rootOfUnity_sub_one_inv_le hlam_l hlam1) (inv_nonneg.2 (norm_nonneg _)) hM0
      _ = pRpowInvSubOne p * M := mul_comm _ _
  refine ⟨∑ i ∈ Finset.range (p ^ t), (γ ^ i) • (z * b), ?_, ?_, ?_⟩
  · refine (cyclotomicClosureSubfield (p := p)).sum_mem (fun i _ => ?_)
    exact cyclotomicTowerClosure_smul_mem _ ((cyclotomicClosureSubfield (p := p)).mul_mem (rootOfUnity_mem_cyclotomicTowerClosure hzn)
      (cyclotomicLayer_zeta_mem_cyclotomicTowerClosure hζ hbK))
  · rw [baseGaloisGroup_smul_sum]
    simp_rw [galois_smul_pow_smul_eq_pow_succ]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun i => (γ ^ i) • (z * b)), pow_zero,
      AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_one_smul, ← hσ, AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_smul_mul₂, hσb, hsz, hb]
    field_simp
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i _ => ?_)
    rw [norm_baseGaloisGroup_smul_padicComplex]
    exact hbn

include hζ hc in
theorem exists_eq_sub_smul_norm_le_of_components (hp3 : 3 ≤ p) {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) (γ : baseGaloisGroup p)
    (hγ : ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ))) {M : ℝ} {y : ℂ_[p]}
    (hy : IsBoundedComponentSum ζ l n M y) :
    ∃ V ∈ cyclotomicTowerClosure p, y = V - γ • V ∧ ‖V‖ ≤ pRpowInvSubOne p * M := by
  obtain ⟨a, haK, ha0, haM, rfl⟩ := hy
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (haM 0)
  have hri := pRpowInvSubOne_ge1 (p := p)
  refine Finset.sum_induction _ (fun y => ∃ V ∈ cyclotomicTowerClosure p, y = V - γ • V ∧ ‖V‖ ≤ pRpowInvSubOne p * M)
    ?_ ?_ ?_
  · rintro y y' ⟨V, hV, rfl, hVn⟩ ⟨V', hV', rfl, hV'n⟩
    refine ⟨V + V', (cyclotomicClosureSubfield (p := p)).add_mem hV hV', ?_, ?_⟩
    · rw [AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_add_padicComplex]; ring
    · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hVn hV'n)
  · exact ⟨0, (cyclotomicClosureSubfield (p := p)).zero_mem, by rw [AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_smul_zero₄, sub_zero],
      by rw [norm_zero]; positivity⟩
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨0, (cyclotomicClosureSubfield (p := p)).zero_mem, by rw [ha0, mul_zero, AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_smul_zero₄,
        sub_zero], by rw [norm_zero]; positivity⟩
    · exact exists_component_eq_sub_smul_norm_le hζ hp3 hl h γ hγ hk0 (Finset.mem_range.1 hk) (haK k) (haM k)

end Zeta

end

end AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower
