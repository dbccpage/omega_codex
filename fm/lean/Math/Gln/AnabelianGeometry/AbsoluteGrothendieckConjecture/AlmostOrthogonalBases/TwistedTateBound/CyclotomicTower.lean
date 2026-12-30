import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Projection

noncomputable section

namespace AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower Finset

variable {p : ℕ} [hp : Fact (Nat.Prime p)] {ζ : ℕ → ℂ_[p]}

def padicIntToCp (a : ℤ_[p]) : ℂ_[p] := algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p])

def scaledGaloisPow (a : ℤ_[p]) (γ : padicInertiaSubgroup p) (N : ℕ) (x : ℂ_[p]) : ℂ_[p] :=
  padicIntToCp a ^ N * ((γ ^ N) • x)

theorem padicInt_norm_eq_one_of_norm_sub_one_le {a : ℤ_[p]} (ha : ‖a - 1‖ ≤ (p : ℝ)⁻¹) : ‖a‖ = 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hq : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have e : a = (a - 1) + 1 := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; linarith),
    norm_one, max_eq_right (by linarith)]

theorem padicIntToCp_norm {a : ℤ_[p]} (ha : ‖a‖ = 1) : ‖padicIntToCp a‖ = 1 := by
  rw [padicIntToCp, padicComplex_norm_algebraMap, PadicInt.padic_norm_e_of_padicInt, ha]

theorem padicIntToCp_sub_norm (a : ℤ_[p]) : ‖padicIntToCp a - 1‖ = ‖a - 1‖ := by
  have e : padicIntToCp a - 1 = algebraMap ℚ_[p] ℂ_[p] ((a - 1 : ℤ_[p]) : ℚ_[p]) := by
    rw [padicIntToCp, PadicInt.coe_sub, PadicInt.coe_one, map_sub, map_one]
  rw [e, padicComplex_norm_algebraMap, PadicInt.padic_norm_e_of_padicInt]

theorem padicIntToCp_pow (a : ℤ_[p]) (N : ℕ) : padicIntToCp a ^ N = padicIntToCp (a ^ N) := by
  rw [padicIntToCp, padicIntToCp, PadicInt.coe_pow, map_pow]

theorem inertia_smul_padicIntToCp (a : ℤ_[p]) (δ : padicInertiaSubgroup p) : δ • padicIntToCp a = padicIntToCp a :=
  padicAbsGalois_subgroup_smul_algebraMap (padicInertiaSubgroup p) δ _

theorem padicIntToCp_mem (z : ℂ_[p]) (a : ℤ_[p]) : padicIntToCp a ∈ completedMaxUnramifiedAdjoin p z :=
  algebraMap_mem_adjoinUnramifiedClosure z _

theorem scaledGaloisPow_one (a : ℤ_[p]) (γ : padicInertiaSubgroup p) (x : ℂ_[p]) :
    scaledGaloisPow a γ 1 x = padicIntToCp a * (γ • x) := by
  rw [scaledGaloisPow, pow_one, pow_one]

theorem scaledGaloisPow_succ (a : ℤ_[p]) (γ : padicInertiaSubgroup p) (N : ℕ) (x : ℂ_[p]) :
    scaledGaloisPow a γ (N + 1) x = scaledGaloisPow a γ N (scaledGaloisPow a γ 1 x) := by
  rw [scaledGaloisPow_one, scaledGaloisPow, scaledGaloisPow, padicInertiaSubgroup_smul_mul₂, inertia_smul_padicIntToCp, pow_succ, pow_succ,
    padicInertiaSubgroup_mul_smul]
  ring

theorem scaledGaloisPow_sub (a : ℤ_[p]) (γ : padicInertiaSubgroup p) (N : ℕ) (x y : ℂ_[p]) :
    scaledGaloisPow a γ N (x - y) = scaledGaloisPow a γ N x - scaledGaloisPow a γ N y := by
  rw [scaledGaloisPow, scaledGaloisPow, scaledGaloisPow, inertia_smul_sub, mul_sub]

theorem scaledGaloisPow_norm {a : ℤ_[p]} (ha : ‖a‖ = 1) (γ : padicInertiaSubgroup p) (N : ℕ) (x : ℂ_[p]) :
    ‖scaledGaloisPow a γ N x‖ = ‖x‖ := by
  rw [scaledGaloisPow, norm_mul, norm_pow, padicIntToCp_norm ha, one_pow, one_mul]
  exact sub_isom (padicInertiaSubgroup p) (γ ^ N) x

theorem norm_scaledGaloisPow_sub_le {a : ℤ_[p]} (ha : ‖a‖ = 1) (γ : padicInertiaSubgroup p) (N : ℕ) (x : ℂ_[p]) :
    ‖scaledGaloisPow a γ N x - x‖ ≤ ‖scaledGaloisPow a γ 1 x - x‖ := by
  induction N with
  | zero =>
    rw [scaledGaloisPow, pow_zero, pow_zero, one_mul, padicInertiaSubgroup_one_smul, sub_self, norm_zero]
    exact norm_nonneg _
  | succ N ih =>
    have e : scaledGaloisPow a γ (N + 1) x - x =
        scaledGaloisPow a γ N (scaledGaloisPow a γ 1 x - x) + (scaledGaloisPow a γ N x - x) := by
      rw [scaledGaloisPow_succ, scaledGaloisPow_sub]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    rw [scaledGaloisPow_norm ha]

theorem scaledGaloisPow_mem (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (a : ℤ_[p]) (γ : padicInertiaSubgroup p)
    (N j : ℕ) {y : ℂ_[p]} (hy : y ∈ completedMaxUnramifiedAdjoin p (ζ j)) : scaledGaloisPow a γ N y ∈ completedMaxUnramifiedAdjoin p (ζ j) := by
  refine mul_mem (pow_mem (padicIntToCp_mem _ _) _) ?_
  exact smul_mem_adjoinUnramifiedClosure hζ (γ ^ N) j hy

theorem scaledGaloisPow_one_preserves_hasNoConstantTerm (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    {j m : ℕ} (hjm : j ≤ m) (a : ℤ_[p]) (γ : padicInertiaSubgroup p) {v : ℂ_[p]} (hv : hasNoConstantTerm ζ j m v) :
    hasNoConstantTerm ζ j m (scaledGaloisPow a γ 1 v) := by
  rw [scaledGaloisPow_one]
  exact hasNoConstantTerm_mul (padicIntToCp_mem _ _) (hasNoConstantTerm_smul hζ hc hjm γ hv)

theorem projection_comm_scaledGaloisPow (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)
    (hT : isCyclotomicPowerBasisTower p ζ) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (a : ℤ_[p]) (γ : padicInertiaSubgroup p)
    {y r q : ℂ_[p]} (hr : r ∈ completedMaxUnramifiedAdjoin p (ζ j)) (hyr : hasNoConstantTerm ζ j m (y - r))
    (hq : q ∈ completedMaxUnramifiedAdjoin p (ζ j)) (hyq : hasNoConstantTerm ζ j m ((scaledGaloisPow a γ 1 y - y) - q)) :
    q = scaledGaloisPow a γ 1 r - r := by
  have hmem : (scaledGaloisPow a γ 1 r - r) - q ∈ completedMaxUnramifiedAdjoin p (ζ j) :=
    sub_mem (sub_mem (scaledGaloisPow_mem hζ a γ 1 j hr) hr) hq
  have hV : hasNoConstantTerm ζ j m ((scaledGaloisPow a γ 1 r - r) - q) := by
    have h1 := hasNoConstantTerm_sub hyq (hasNoConstantTerm_sub (scaledGaloisPow_one_preserves_hasNoConstantTerm hζ hc hjm a γ hyr) hyr)
    have e : (scaledGaloisPow a γ 1 y - y) - q - (scaledGaloisPow a γ 1 (y - r) - (y - r)) =
        (scaledGaloisPow a γ 1 r - r) - q := by
      rw [scaledGaloisPow_sub]; ring
    rwa [e] at h1
  have := hasNoConstantTerm_unique hT hj hjm hmem hV
  exact (sub_eq_zero.1 this).symm

theorem padicInt_norm_pow_sub_one_le₂ (a : ℤ_[p]) (N : ℕ) : ‖a ^ N - 1‖ ≤ ‖a - 1‖ := by
  obtain ⟨u, hu⟩ := sub_dvd_pow_sub_pow a 1 N
  rw [one_pow] at hu
  rw [hu, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one u)

theorem norm_le_cyclotomic_tower_step (hp2 : p ≠ 2) (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j))
    (hc : ∀ j, ζ (j + 1) ^ p = ζ j) (hT : isCyclotomicPowerBasisTower p ζ) {n i m : ℕ} (hn : 1 ≤ n) (hni : n ≤ i)
    (him : i + 1 ≤ m) (γ : padicInertiaSubgroup p) (hγ : ‖(inertiaCyclotomicChar p γ : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(n : ℤ)))
    {a : ℤ_[p]} (ha : ‖a - 1‖ ≤ (p : ℝ)⁻¹)
    {x : ℂ_[p]} (hx : x ∈ completedMaxUnramifiedAdjoin p (ζ (i + 1))) (hxV : hasNoConstantTerm ζ i m x) :
    ‖x‖ ≤ (p : ℝ) ^ 2 * ‖scaledGaloisPow a γ 1 x - x‖ := by
  have ha1 := padicInt_norm_eq_one_of_norm_sub_one_le ha
  have hi : 1 ≤ i := hn.trans hni
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hV1 : hasNoConstantTerm ζ i (i + 1) x := by
    obtain ⟨r, hr, -, hxr⟩ := exists_hasNoConstantTerm_sub_norm_le hT hi (by omega) hx
    have hr0 : r = 0 := by
      apply hasNoConstantTerm_unique hT hi (by omega : i ≤ m) hr
      have := hasNoConstantTerm_sub hxV (hasNoConstantTerm_up hc him hxr)
      rwa [sub_sub_cancel] at this
    rwa [hr0, sub_zero] at hxr
  obtain ⟨b0, hb0, hb00, hxa⟩ := hV1
  rw [Nat.add_sub_cancel_left, pow_one] at hxa
  set N := p ^ (i - n) with hN
  have hχ' : ‖(inertiaCyclotomicChar p (γ ^ N) : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(i : ℤ)) := by
    rw [inertiaCyclotomicChar_pow, lifting_the_exponent_norm_pow_prime_pow_sub_one hp2 hn hγ, Nat.add_sub_cancel' hni]
  have hfixi : (γ ^ N) • ζ i = ζ i := by
    rw [inertiaCyclotomicChar_cyc i (ζ i) (hζ i).pow_eq_one, toZMod_one hχ'.le, zmod_prime_pow_val_one hi, pow_one]
  have hfix : ∀ y ∈ completedMaxUnramifiedAdjoin p (ζ i), (γ ^ N) • y = y := fun y hy => smul_eq_self_of_mem_adjoinUnramifiedClosure (γ ^ N) hfixi hy
  set η := (γ ^ N) • ζ (i + 1) * (ζ (i + 1))⁻¹ with hηdef
  have hη : (γ ^ N) • ζ (i + 1) = η * ζ (i + 1) := by
    rw [hηdef, mul_assoc, inv_mul_cancel₀ (primitiveRoot_tower_ne_zero hζ _), mul_one]
  have hηp : η ^ p = 1 := by
    rw [hηdef, mul_pow, ← inertia_smul_pow, hc, hfixi, inv_pow, hc, mul_inv_cancel₀ (primitiveRoot_tower_ne_zero hζ _)]
  have hη1 : η ≠ 1 := by
    intro h1
    rw [h1, one_mul, inertiaCyclotomicChar_cyc (i + 1) (ζ (i + 1)) (hζ (i + 1)).pow_eq_one] at hη
    have : NeZero (p ^ (i + 1)) := ⟨(pow_pos hp.out.pos _).ne'⟩
    have hlt := ZMod.val_lt (PadicInt.toZModPow (i + 1) (inertiaCyclotomicChar p (γ ^ N) : ℤ_[p]))
    have h2 : (PadicInt.toZModPow (i + 1) (inertiaCyclotomicChar p (γ ^ N) : ℤ_[p])).val = 1 := by
      apply (hζ (i + 1)).pow_inj hlt (Nat.one_lt_pow (by omega) hp.out.one_lt)
      rw [pow_one]; exact hη
    have h3 : PadicInt.toZModPow (i + 1) (inertiaCyclotomicChar p (γ ^ N) : ℤ_[p]) = 1 := by
      apply ZMod.val_injective
      rw [h2, zmod_prime_pow_val_one (by omega)]
    have h4 := of_toZMod_one h3
    rw [hχ'] at h4
    have h5 : (p : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) < (p : ℝ) ^ (-(i : ℤ)) :=
      zpow_lt_zpow_right₀ hp1 (by push_cast; omega)
    linarith
  have hηprim : IsPrimitiveRoot η p := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime hηp hη1)
  have hηK : η ∈ completedMaxUnramifiedAdjoin p (ζ i) := by
    have : NeZero (p ^ 1) := ⟨(pow_pos hp.out.pos _).ne'⟩
    obtain ⟨e, -, he⟩ := (hζ 1).eq_pow_of_pow_eq_one (by rw [pow_one]; exact hηp)
    rw [← he]
    exact completedMaxUnramifiedAdjoin_mono hc hi (pow_mem (self_mem_adjoinUnramifiedClosure _) _)
  set cN := padicIntToCp a ^ N with hcN
  have hcNK : cN ∈ completedMaxUnramifiedAdjoin p (ζ i) := pow_mem (padicIntToCp_mem _ _) _
  have hcN1 : ‖cN - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [hcN, padicIntToCp_pow, padicIntToCp_sub_norm]
    exact (padicInt_norm_pow_sub_one_le₂ a N).trans ha
  set z := scaledGaloisPow a γ N x - x with hz
  have hzsum : z = ∑ k ∈ range p, ((cN * η ^ k - 1) * b0 k) * ζ (i + 1) ^ k := by
    rw [hz, scaledGaloisPow, hxa]
    have hs : (γ ^ N) • ∑ k ∈ range p, b0 k * ζ (i + 1) ^ k =
        ∑ k ∈ range p, (γ ^ N) • (b0 k * ζ (i + 1) ^ k) :=
      Finset.smul_sum (r := ((γ ^ N : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
    rw [hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [padicInertiaSubgroup_smul_mul₂, inertia_smul_pow, hfix _ (hb0 k), hη, ← hcN]
    ring
  have hzK : z ∈ completedMaxUnramifiedAdjoin p (ζ (i + 1)) := sub_mem (scaledGaloisPow_mem hζ a γ N _ hx) hx
  have hzn : ‖z‖ ≤ ‖scaledGaloisPow a γ 1 x - x‖ := norm_scaledGaloisPow_sub_le ha1 γ N x
  obtain ⟨b, hb, hzb, hbn⟩ := exists_eq_sum_mul_pow_norm_coeff_le hT hi (by omega : i ≤ i + 1) hzK
  rw [Nat.add_sub_cancel_left, pow_one] at hzb
  have hba : ∀ k < p, b k = (cN * η ^ k - 1) * b0 k := by
    intro k hk
    have key := coeff_eq_zero_of_sum_mul_pow_eq_zero hT hi (by omega : i ≤ i + 1) (fun k => b k - (cN * η ^ k - 1) * b0 k)
      (fun k => sub_mem (hb k)
        (mul_mem (sub_mem (mul_mem hcNK (pow_mem hηK _)) (one_mem _)) (hb0 k)))
      (by
        rw [Nat.add_sub_cancel_left, pow_one]
        show ∑ k ∈ range p, (b k - (cN * η ^ k - 1) * b0 k) * ζ (i + 1) ^ k = 0
        rw [Finset.sum_congr rfl
            (fun k _ => sub_mul (b k) ((cN * η ^ k - 1) * b0 k) (ζ (i + 1) ^ k)),
          Finset.sum_sub_distrib, ← hzb, ← hzsum, sub_self]) k
      (by rwa [Nat.add_sub_cancel_left, pow_one])
    exact sub_eq_zero.1 key
  have hak : ∀ k ∈ range p, ‖b0 k * ζ (i + 1) ^ k‖ ≤
      (p : ℝ) ^ 2 * ‖scaledGaloisPow a γ 1 x - x‖ := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [norm_mul, norm_pow, norm_rootOfUnity_eq_one (pow_pos hp.out.pos _) (hζ (i + 1)).pow_eq_one,
      one_pow, mul_one]
    by_cases hk0 : k = 0
    · rw [hk0, hb00, norm_zero]; positivity
    have hcop : k.Coprime p :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2
        fun h => hk0 (Nat.eq_zero_of_dvd_of_lt h hk))
    have hprim := prim_norm hp2 (hηprim.pow_of_coprime k hcop)
    have hη1' : ‖η ^ k‖ = 1 :=
      norm_rootOfUnity_eq_one hp.out.pos (by rw [← pow_mul, mul_comm, pow_mul, hηp, one_pow])
    have hlow : (p : ℝ)⁻¹ < ‖cN * η ^ k - 1‖ := by
      have e : η ^ k - 1 = (cN * η ^ k - 1) - η ^ k * (cN - 1) := by ring
      have h1 : ‖η ^ k - 1‖ ≤ max ‖cN * η ^ k - 1‖ ‖η ^ k * (cN - 1)‖ := by
        rw [e, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
        rw [norm_neg]
      rw [norm_mul, hη1', one_mul] at h1
      rcases le_max_iff.1 h1 with h | h
      · exact hprim.trans_le h
      · linarith
    have hbk := hbn k
    rw [hba k hk, norm_mul] at hbk
    have ha_nn := norm_nonneg (b0 k)
    have h6 : ‖b0 k‖ * (p : ℝ)⁻¹ ≤ (p : ℝ) * ‖scaledGaloisPow a γ 1 x - x‖ := by
      calc ‖b0 k‖ * (p : ℝ)⁻¹ ≤ ‖cN * η ^ k - 1‖ * ‖b0 k‖ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hlow.le ha_nn
        _ ≤ (p : ℝ) * ‖z‖ := hbk
        _ ≤ (p : ℝ) * ‖scaledGaloisPow a γ 1 x - x‖ := by gcongr
    have hp0 : (0 : ℝ) < p := by positivity
    calc ‖b0 k‖ = (‖b0 k‖ * (p : ℝ)⁻¹) * p := by field_simp
      _ ≤ ((p : ℝ) * ‖scaledGaloisPow a γ 1 x - x‖) * p := by gcongr
      _ = (p : ℝ) ^ 2 * ‖scaledGaloisPow a γ 1 x - x‖ := by ring
  conv_lhs => rw [hxa]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hak

theorem norm_le_twisted_coboundary_cyclotomic (hp2 : p ≠ 2) (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j))
    (hc : ∀ j, ζ (j + 1) ^ p = ζ j) (hT : isCyclotomicPowerBasisTower p ζ) {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (γ : padicInertiaSubgroup p) (hγ : ‖(inertiaCyclotomicChar p γ : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(n : ℤ)))
    {a : ℤ_[p]} {k : ℕ} (ha : ‖a - 1‖ ≤ (p : ℝ)⁻¹)
    (hak : (p : ℝ) ^ (-((n + k : ℕ) : ℤ)) ≤ ‖a - 1‖) {t : ℂ_[p]} (ht : t ∈ completedMaxUnramifiedAdjoin p (ζ m)) :
    ‖t‖ ≤ (p : ℝ) ^ (n + k + 3) * ‖padicIntToCp a * (γ • t) - t‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by positivity
  set s := scaledGaloisPow a γ 1 t - t with hs
  have hs' : padicIntToCp a * (γ • t) - t = s := by rw [hs, scaledGaloisPow_one]
  rw [hs']
  have hsK : s ∈ completedMaxUnramifiedAdjoin p (ζ m) := sub_mem (scaledGaloisPow_mem hζ a γ 1 m ht) ht
  have hRex : ∀ j, ∃ r : ℂ_[p], 1 ≤ j → j ≤ m →
      r ∈ completedMaxUnramifiedAdjoin p (ζ j) ∧ hasNoConstantTerm ζ j m (t - r) := by
    intro j
    by_cases h : 1 ≤ j ∧ j ≤ m
    · obtain ⟨r, hr, -, hV⟩ := exists_hasNoConstantTerm_sub_norm_le hT h.1 h.2 ht
      exact ⟨r, fun _ _ => ⟨hr, hV⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose R hR using hRex
  have hQex : ∀ j, ∃ q : ℂ_[p], 1 ≤ j → j ≤ m →
      q ∈ completedMaxUnramifiedAdjoin p (ζ j) ∧ ‖q‖ ≤ p * ‖s‖ ∧ hasNoConstantTerm ζ j m (s - q) := by
    intro j
    by_cases h : 1 ≤ j ∧ j ≤ m
    · obtain ⟨q, hq, hqn, hV⟩ := exists_hasNoConstantTerm_sub_norm_le hT h.1 h.2 hsK
      exact ⟨q, fun _ _ => ⟨hq, hqn, hV⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Q hQ using hQex
  have hRQ : ∀ j, 1 ≤ j → j ≤ m → Q j = scaledGaloisPow a γ 1 (R j) - R j := fun j h1 h2 =>
    projection_comm_scaledGaloisPow hζ hc hT h1 h2 a γ (hR j h1 h2).1 (hR j h1 h2).2 (hQ j h1 h2).1
      (hQ j h1 h2).2.2
  have hRm : R m = t := by
    have h1 : 1 ≤ m := hn.trans hnm
    have := hasNoConstantTerm_unique hT h1 le_rfl (sub_mem ht (hR m h1 le_rfl).1) (hR m h1 le_rfl).2
    exact (sub_eq_zero.1 this).symm
  have hA : ‖R n‖ ≤ (p : ℝ) ^ (n + k + 1) * ‖s‖ := by
    have hfixn : γ • ζ n = ζ n := by
      rw [inertiaCyclotomicChar_cyc n (ζ n) (hζ n).pow_eq_one, toZMod_one hγ.le, zmod_prime_pow_val_one hn,
        pow_one]
    have hRnK := (hR n hn hnm).1
    have hfix : γ • R n = R n := smul_eq_self_of_mem_adjoinUnramifiedClosure γ hfixn hRnK
    have hQn := (hQ n hn hnm).2.1
    rw [hRQ n hn hnm, scaledGaloisPow_one, hfix, ← sub_one_mul, norm_mul, padicIntToCp_sub_norm] at hQn
    have hpn : (p : ℝ) ^ (n + k) * (p : ℝ) ^ (-((n + k : ℕ) : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hp0.ne')]
    have hRn0 := norm_nonneg (R n)
    calc ‖R n‖ = (p : ℝ) ^ (n + k) * ((p : ℝ) ^ (-((n + k : ℕ) : ℤ)) * ‖R n‖) := by
          rw [← mul_assoc, hpn, one_mul]
      _ ≤ (p : ℝ) ^ (n + k) * (‖a - 1‖ * ‖R n‖) := by gcongr
      _ ≤ (p : ℝ) ^ (n + k) * (p * ‖s‖) := by gcongr
      _ = (p : ℝ) ^ (n + k + 1) * ‖s‖ := by ring
  have hB : ∀ j ∈ range (m - n), ‖R (n + (j + 1)) - R (n + j)‖ ≤ (p : ℝ) ^ 3 * ‖s‖ := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hi : 1 ≤ n + j := by omega
    have him : n + j + 1 ≤ m := by omega
    rw [← add_assoc]
    have hR1 := hR (n + j + 1) (by omega) him
    have hR0 := hR (n + j) hi (by omega)
    have hx : R (n + j + 1) - R (n + j) ∈ completedMaxUnramifiedAdjoin p (ζ (n + j + 1)) :=
      sub_mem hR1.1 (completedMaxUnramifiedAdjoin_mono hc (by omega) hR0.1)
    have hxV : hasNoConstantTerm ζ (n + j) m (R (n + j + 1) - R (n + j)) := by
      have := hasNoConstantTerm_sub hR0.2 (hasNoConstantTerm_down hT hc hi him hR1.2)
      rwa [sub_sub_sub_cancel_left] at this
    have hst := norm_le_cyclotomic_tower_step hp2 hζ hc hT hn (by omega : n ≤ n + j) him γ hγ ha hx hxV
    have e : scaledGaloisPow a γ 1 (R (n + j + 1) - R (n + j)) - (R (n + j + 1) - R (n + j)) =
        Q (n + j + 1) - Q (n + j) := by
      rw [hRQ _ (by omega) him, hRQ _ hi (by omega), scaledGaloisPow_sub]; ring
    rw [e] at hst
    have hQd : ‖Q (n + j + 1) - Q (n + j)‖ ≤ p * ‖s‖ := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (hQ _ (by omega) him).2.1
      · rw [norm_neg]; exact (hQ _ hi (by omega)).2.1
    calc _ ≤ (p : ℝ) ^ 2 * ‖Q (n + j + 1) - Q (n + j)‖ := hst
      _ ≤ (p : ℝ) ^ 2 * (p * ‖s‖) := by gcongr
      _ = (p : ℝ) ^ 3 * ‖s‖ := by ring
  have htele := Finset.sum_range_sub (fun j => R (n + j)) (m - n)
  simp only [Nat.add_sub_cancel' hnm, add_zero, hRm] at htele
  have ht' : t = R n + ∑ j ∈ range (m - n), (R (n + (j + 1)) - R (n + j)) := by
    rw [htele]; ring
  have hs0 := norm_nonneg s
  have h3 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (n + k + 3) := pow_le_pow_right₀ hp1.le (by omega)
  have h1 : (p : ℝ) ^ (n + k + 1) ≤ (p : ℝ) ^ (n + k + 3) := pow_le_pow_right₀ hp1.le (by omega)
  rw [ht']
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact hA.trans (by gcongr)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
    exact (hB j hj).trans (by gcongr)

end AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound
