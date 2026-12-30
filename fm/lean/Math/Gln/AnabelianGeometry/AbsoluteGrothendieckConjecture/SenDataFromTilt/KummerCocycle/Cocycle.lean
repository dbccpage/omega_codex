import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

variable (p) in
def pPowerRootOfP : ℕ → ℂ_[p]
  | 0 => (p : ℂ_[p])
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (pPowerRootOfP n) hp.out.pos)

theorem pPowerRootOfP_zero : pPowerRootOfP p 0 = p := rfl

theorem pPowerRootOfP_succ (n : ℕ) : pPowerRootOfP p (n + 1) ^ p = pPowerRootOfP p n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (pPowerRootOfP p n) hp.out.pos)

theorem pPowerRootOfP_pow (n : ℕ) : pPowerRootOfP p n ^ (p ^ n) = p := by
  induction n with
  | zero => simp [pPowerRootOfP_zero]
  | succ n ih => rw [pow_succ', pow_mul, pPowerRootOfP_succ, ih]

theorem padicComplex_natCast_prime_ne_zero : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

theorem pPowerRootOfP_ne (n : ℕ) : pPowerRootOfP p n ≠ 0 := by
  intro h
  have := pPowerRootOfP_pow (p := p) n
  rw [h, zero_pow (pow_pos hp.out.pos n).ne'] at this
  exact padicComplex_natCast_prime_ne_zero this.symm

variable (p) in
theorem padicComplex_exists_isPrimitiveRoot_pow_one : ∃ ξ : ℂ_[p], IsPrimitiveRoot ξ (p ^ 1) := by
  have : HasEnoughRootsOfUnity (PadicAlgCl p) (p ^ 1) := hasEnoughRootsOfUnity_padicAlgCl_prime_pow 1
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ 1)
  exact ⟨_, hξ.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective⟩

variable (p) in
def compatRootOfUnity : ℕ → ℂ_[p]
  | 0 => 1
  | 1 => Classical.choose (padicComplex_exists_isPrimitiveRoot_pow_one p)
  | n + 2 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (compatRootOfUnity (n + 1)) hp.out.pos)

theorem compatRootOfUnity_one : IsPrimitiveRoot (compatRootOfUnity p 1) (p ^ 1) :=
  Classical.choose_spec (padicComplex_exists_isPrimitiveRoot_pow_one p)

theorem compatRootOfUnity_succ (n : ℕ) : compatRootOfUnity p (n + 1) ^ p = compatRootOfUnity p n := by
  rcases n with _ | n
  · have h := (compatRootOfUnity_one (p := p)).pow_eq_one
    rw [pow_one] at h
    rw [h]; rfl
  · exact Classical.choose_spec
      (IsAlgClosed.exists_pow_nat_eq (compatRootOfUnity p (n + 1)) hp.out.pos)

theorem isPrimitiveRoot_pow_succ_of_pow_eq {ξ η : ℂ_[p]} {k : ℕ} (hk : 1 ≤ k) (hη : IsPrimitiveRoot η (p ^ k))
    (h : ξ ^ p = η) : IsPrimitiveRoot ξ (p ^ (k + 1)) := by
  have h1 : ξ ^ (p ^ (k + 1)) = 1 := by rw [pow_succ', pow_mul, h, hη.pow_eq_one]
  have hne : ξ ^ (p ^ k) ≠ 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ', pow_mul, h]
    exact hη.pow_ne_one_of_pos_of_lt (pow_pos hp.out.pos j).ne'
      (Nat.pow_lt_pow_right hp.out.one_lt (by omega))
  obtain ⟨i, hi, hio⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one h1)
  have hik : i = k + 1 := by
    by_contra hne'
    apply hne
    rw [← orderOf_dvd_iff_pow_eq_one, hio]
    exact pow_dvd_pow p (by omega)
  rw [hik] at hio
  rw [← hio]
  exact IsPrimitiveRoot.orderOf ξ

theorem compatRootOfUnity_prim (n : ℕ) : IsPrimitiveRoot (compatRootOfUnity p n) (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact IsPrimitiveRoot.one
  | succ n ih =>
    rcases n with _ | n
    · exact compatRootOfUnity_one
    · exact isPrimitiveRoot_pow_succ_of_pow_eq (by omega) ih (compatRootOfUnity_succ (n + 1))

theorem padicInertiaSubgroup_smul_def (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ • x = (σ : padicAbsGaloisGroup p) • x := rfl

theorem padicInertiaSubgroup_smul_natCast (σ : padicInertiaSubgroup p) (m : ℕ) : σ • (m : ℂ_[p]) = m := by
  rw [padicInertiaSubgroup_smul_def]
  exact map_natCast (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (σ : padicAbsGaloisGroup p)) m

theorem padicInertiaSubgroup_smul_mul (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y :=
  map_mul (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem smul_mul_grp (σ τ : padicInertiaSubgroup p) (x : ℂ_[p]) : (σ * τ) • x = σ • (τ • x) := by
  rw [padicInertiaSubgroup_smul_def, padicInertiaSubgroup_smul_def, padicInertiaSubgroup_smul_def, Subgroup.coe_mul]
  exact mul_smul _ _ _

theorem padicInertiaSubgroup_smul_pow (σ : padicInertiaSubgroup p) (x : ℂ_[p]) (m : ℕ) : σ • (x ^ m) = (σ • x) ^ m :=
  map_pow (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x m

theorem exists_compatRootOfUnity_pow_eq_smul_div (σ : padicInertiaSubgroup p) (n : ℕ) :
    ∃ i < p ^ n, compatRootOfUnity p n ^ i = σ • pPowerRootOfP p n / pPowerRootOfP p n := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.out.pos n).ne'⟩
  apply (compatRootOfUnity_prim n).eq_pow_of_pow_eq_one
  rw [div_pow, ← padicInertiaSubgroup_smul_pow, pPowerRootOfP_pow, padicInertiaSubgroup_smul_natCast, div_self padicComplex_natCast_prime_ne_zero]

def kummerExponent (σ : padicInertiaSubgroup p) (n : ℕ) : ℕ := Classical.choose (exists_compatRootOfUnity_pow_eq_smul_div σ n)

theorem kummerExponent_lt (σ : padicInertiaSubgroup p) (n : ℕ) : kummerExponent σ n < p ^ n :=
  (Classical.choose_spec (exists_compatRootOfUnity_pow_eq_smul_div σ n)).1

theorem kummerExponent_spec (σ : padicInertiaSubgroup p) (n : ℕ) :
    σ • pPowerRootOfP p n = compatRootOfUnity p n ^ kummerExponent σ n * pPowerRootOfP p n := by
  have h := (Classical.choose_spec (exists_compatRootOfUnity_pow_eq_smul_div σ n)).2
  unfold kummerExponent
  rw [h, div_mul_cancel₀ _ (pPowerRootOfP_ne n)]

theorem compatRootOfUnity_pow_inj (n a b : ℕ) (h : compatRootOfUnity p n ^ a = compatRootOfUnity p n ^ b) :
    (a : ZMod (p ^ n)) = b := by
  have hpr := compatRootOfUnity_prim (p := p) n
  have hfin : IsOfFinOrder (compatRootOfUnity p n) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ n, pow_pos hp.out.pos n, hpr.pow_eq_one⟩
  rw [hfin.pow_eq_pow_iff_modEq, ← hpr.eq_orderOf] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h

theorem compatRootOfUnity_pow_eq (n a b : ℕ) (h : (a : ZMod (p ^ n)) = b) :
    compatRootOfUnity p n ^ a = compatRootOfUnity p n ^ b := by
  have hpr := compatRootOfUnity_prim (p := p) n
  have hfin : IsOfFinOrder (compatRootOfUnity p n) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ n, pow_pos hp.out.pos n, hpr.pow_eq_one⟩
  rw [hfin.pow_eq_pow_iff_modEq, ← hpr.eq_orderOf]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h

theorem kummerExponent_succ_cast (σ : padicInertiaSubgroup p) (n : ℕ) :
    (kummerExponent σ (n + 1) : ZMod (p ^ n)) = kummerExponent σ n := by
  apply compatRootOfUnity_pow_inj
  have h1 := congrArg (· ^ p) (kummerExponent_spec σ (n + 1))
  rw [← padicInertiaSubgroup_smul_pow, pPowerRootOfP_succ, mul_pow, ← pow_mul, mul_comm (kummerExponent σ (n + 1)) p,
    pow_mul, compatRootOfUnity_succ, pPowerRootOfP_succ, kummerExponent_spec] at h1
  exact (mul_right_cancel₀ (pPowerRootOfP_ne n) h1).symm

theorem kummerExponent_dvd (σ : padicInertiaSubgroup p) (i : ℕ) :
    (p : ℤ) ^ i ∣ (kummerExponent σ (i + 1) : ℤ) - (kummerExponent σ i : ℤ) := by
  have h := kummerExponent_succ_cast σ i
  have h' : ((kummerExponent σ (i + 1) : ℤ) : ZMod (p ^ i)) = ((kummerExponent σ i : ℤ) : ZMod (p ^ i)) := by
    rw [Int.cast_natCast, Int.cast_natCast]; exact h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h'
  have := h'
  rw [← dvd_neg, neg_sub] at this
  exact_mod_cast this

variable (p) in
def kummerCocycleOfP (σ : padicInertiaSubgroup p) : ℤ_[p] :=
  PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub
    (fun n => (kummerExponent σ n : ℤ)) p (kummerExponent_dvd σ))

theorem kummerCocycleOfP_toZModPow (σ : padicInertiaSubgroup p) (n : ℕ) :
    PadicInt.toZModPow n (kummerCocycleOfP p σ) = kummerExponent σ n := by
  exact (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p (kummerExponent_dvd σ) n).trans (by simp)

theorem toZModPow_appr (x : ℤ_[p]) (n : ℕ) :
    PadicInt.toZModPow n x = (x.appr n : ZMod (p ^ n)) := rfl

theorem kummerCocycleOfP_appr (σ : padicInertiaSubgroup p) (n : ℕ) : (kummerCocycleOfP p σ).appr n = kummerExponent σ n := by
  have h := kummerCocycleOfP_toZModPow σ n
  rw [toZModPow_appr] at h
  have h2 := congrArg ZMod.val h
  rwa [ZMod.val_cast_of_lt (PadicInt.appr_lt _ _), ZMod.val_cast_of_lt (kummerExponent_lt σ n)] at h2

theorem kummerCocycleOfP_spec (σ : padicInertiaSubgroup p) (n : ℕ) :
    σ • pPowerRootOfP p n = compatRootOfUnity p n ^ ((kummerCocycleOfP p σ).appr n) * pPowerRootOfP p n := by
  rw [kummerCocycleOfP_appr, kummerExponent_spec]

theorem kummerCocycleOfP_mul (σ τ : padicInertiaSubgroup p) :
    kummerCocycleOfP p (σ * τ) = kummerCocycleOfP p σ + inertiaCyclotomicCharVal p σ * kummerCocycleOfP p τ := by
  apply PadicInt.ext_of_toZModPow.1
  intro n
  set χv := (PadicInt.toZModPow n (inertiaCyclotomicCharVal p σ)).val with hχv
  have hz : σ • compatRootOfUnity p n = compatRootOfUnity p n ^ χv :=
    inertiaCyclotomicChar_cyc n _ (compatRootOfUnity_prim n).pow_eq_one σ
  have h1 : compatRootOfUnity p n ^ kummerExponent (σ * τ) n =
      compatRootOfUnity p n ^ (kummerExponent σ n + χv * kummerExponent τ n) := by
    have e := kummerExponent_spec (σ * τ) n
    rw [smul_mul_grp, kummerExponent_spec τ, padicInertiaSubgroup_smul_mul, padicInertiaSubgroup_smul_pow, hz, kummerExponent_spec σ,
      ← pow_mul, ← mul_assoc, ← pow_add, add_comm (χv * _)] at e
    exact (mul_right_cancel₀ (pPowerRootOfP_ne n) e).symm
  have h2 := compatRootOfUnity_pow_inj n _ _ h1
  rw [map_add, map_mul, kummerCocycleOfP_toZModPow, kummerCocycleOfP_toZModPow, kummerCocycleOfP_toZModPow, h2]
  push_cast
  rw [hχv, ZMod.natCast_zmod_val]

theorem kummerCocycleOfP_small (k : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), (p : ℤ_[p]) ^ k ∣ kummerCocycleOfP p σ := by
  have hint : IsIntegral (PadicAlgCl p) (pPowerRootOfP p k) := by
    refine IsIntegral.of_pow (pow_pos hp.out.pos k) ?_
    rw [pPowerRootOfP_pow, ← map_natCast (algebraMap (PadicAlgCl p) ℂ_[p])]
    exact isIntegral_algebraMap
  obtain ⟨a, ha⟩ := exists_padicAlgCl_coe_eq_of_isIntegral _ hint
  have ht : Tendsto (fun σ : padicInertiaSubgroup p => (σ : padicAbsGaloisGroup p)) (𝓝 1) (𝓝 1) :=
    continuous_subtype_val.tendsto' 1 1 rfl
  filter_upwards [ht.eventually (padicAbsGalois_eventually_apply_eq a 1)] with σ hσ
  have hfix : σ • pPowerRootOfP p k = pPowerRootOfP p k := by
    rw [padicInertiaSubgroup_smul_def, ← ha, padicAbsGalois_smul_coe, hσ, AlgEquiv.one_apply]
  rw [kummerCocycleOfP_spec] at hfix
  have h1 : compatRootOfUnity p k ^ ((kummerCocycleOfP p σ).appr k) = 1 := by
    have := mul_right_cancel₀ (pPowerRootOfP_ne k) (hfix.trans (one_mul _).symm)
    exact this
  have h2 := ((compatRootOfUnity_prim k).pow_eq_one_iff_dvd _).1 h1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k (kummerCocycleOfP p σ))
  obtain ⟨m, hm⟩ := h2
  refine ⟨t + m, ?_⟩
  have e : kummerCocycleOfP p σ = ((kummerCocycleOfP p σ).appr k : ℤ_[p]) + (p : ℤ_[p]) ^ k * t := by
    rw [← ht]; ring
  rw [e, hm]
  push_cast
  ring

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
