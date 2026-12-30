import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.IntegralityReduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.FromCharacters
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.ProLPart

noncomputable section

namespace PadicSections
namespace G
namespace KummerRootInertiaClosure

variable {K : Type} [Field K]

theorem inert_inv {g : HE.GK K} {s : ValuationSubring (HE.Cl K)} (h : HE.InertAt g s) :
    HE.InertAt g⁻¹ s := by
  have hk : ∀ a, g⁻¹ a ∈ s ↔ a ∈ s := by
    intro a
    have := h.1 (g⁻¹ a)
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, Iff.comm] at this
  refine ⟨hk, fun a ha => ?_⟩
  have hb : g⁻¹ a ∈ s := (hk a).2 ha
  have h2 := h.2 _ hb
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2
  rw [← Valuation.map_neg, neg_sub]
  exact h2

theorem inert_pow {g : HE.GK K} {s : ValuationSubring (HE.Cl K)} (h : HE.InertAt g s) :
    ∀ n : ℕ, HE.InertAt (g ^ n) s
  | 0 => ⟨fun a => by simp, fun a _ => by simp⟩
  | n + 1 => by
    have ih := inert_pow h n
    refine ⟨fun a => by rw [pow_succ', AlgEquiv.mul_apply, h.1, ih.1], fun a ha => ?_⟩
    have hb : (g ^ n) a ∈ s := (ih.1 a).2 ha
    have e : (g ^ (n + 1)) a - a = (g ((g ^ n) a) - (g ^ n) a) + ((g ^ n) a - a) := by
      rw [pow_succ', AlgEquiv.mul_apply]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (h.2 _ hb) (ih.2 a ha))

theorem inert_zpow {g : HE.GK K} {s : ValuationSubring (HE.Cl K)} (h : HE.InertAt g s) :
    ∀ m : ℤ, HE.InertAt (g ^ m) s
  | (n : ℕ) => by rw [zpow_natCast]; exact inert_pow h n
  | Int.negSucc n => by rw [zpow_negSucc]; exact inert_inv (inert_pow h _)

theorem agree {τ z : HE.GK K} (hz : z ∈ closure (Subgroup.zpowers τ : Set (HE.GK K))) (a : HE.Cl K) :
    ∃ m : ℤ, z a = (τ ^ m) a := by
  have hop := stabilizer_isOpen_of_isIntegral (K := K) (L := HE.Cl K) a
  have ho : IsOpen {x : HE.GK K | z⁻¹ * x ∈ MulAction.stabilizer (HE.GK K) a} :=
    hop.preimage (continuous_const.mul continuous_id)
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hz _ ho (by simp)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx2
  refine ⟨m, ?_⟩
  have h3 : (z⁻¹ * τ ^ m) a = a := by
    have := MulAction.mem_stabilizer_iff.1 hx1
    rwa [AlgEquiv.smul_def] at this
  rw [AlgEquiv.mul_apply] at h3
  have h4 := congrArg z h3
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h4
  exact h4.symm

theorem inert_closure {τ z : HE.GK K} {s : ValuationSubring (HE.Cl K)} (h : HE.InertAt τ s)
    (hz : z ∈ closure (Subgroup.zpowers τ : Set (HE.GK K))) : HE.InertAt z s := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · obtain ⟨m, hm⟩ := agree hz a
    rw [hm]; exact (inert_zpow h m).1 a
  · obtain ⟨m, hm⟩ := agree hz a
    rw [hm]; exact (inert_zpow h m).2 a ha

end KummerRootInertiaClosure
end G
end PadicSections

namespace PadicSections
namespace G

open KummerRootInertiaClosure in
theorem kummerPrimePowTameRamification_holds : KummerPrimePowTameRamification := by
  intro p l _ hl hpl F K' _ _ _ _ _ hK s hs β hβ0 hv
  have hp : p.Prime := Fact.out
  have hset : IsFiniteFunctionFieldSetting p F K' (HE.Cl K') := ⟨hp, inferInstance, inferInstance, hK, inferInstance⟩
  obtain ⟨hN5, hN5t⟩ := tameGeneratorOverFunctionField_holds₂ p F K' (HE.Cl K') hset
  obtain ⟨hN5a, hN5b⟩ := hN5 s hs
  obtain ⟨t, htE, htv, htgen⟩ := hN5t s hs {β}
  have hβE : β ∈ IntermediateField.adjoin K'
      ({a | IsFrobeniusPeriodicConstant p (HE.Cl K') a} ∪ (({β} : Finset (HE.Cl K')) : Set (HE.Cl K'))) :=
    IntermediateField.subset_adjoin _ _ (Or.inr (by simp))
  obtain ⟨n, hn⟩ := htgen β hβE hβ0
  have hn0 : n ≠ 0 := by rintro rfl; exact hv (by rw [hn, zpow_zero])
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_zpow _ hn0] at hn
    exact hβ0 ((Valuation.zero_iff _).1 hn)
  have htv0 : s.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  obtain ⟨τ, hτI, hτfix, hτmov⟩ := hN5a {β} t htE htv htgen
  have hτt : τ t = t := hτfix t htE
  have hτβ : τ β = β := hτfix β hβE
  have htn0 : t ^ n ≠ 0 := zpow_ne_zero _ ht0
  set u := β / t ^ n with hu
  have hu0 : u ≠ 0 := div_ne_zero hβ0 htn0
  have huv : s.valuation u = 1 := by
    rw [hu, map_div₀, map_zpow₀, hn, div_self (zpow_ne_zero _ htv0)]
  have hus : u ∈ s := (s.valuation_le_one_iff u).1 (le_of_eq huv)
  have husi : u⁻¹ ∈ s := (s.valuation_le_one_iff _).1 (by rw [map_inv₀, huv, inv_one])
  have hτu : τ u = u := by rw [hu, map_div₀, map_zpow₀, hτβ, hτt]
  set k := n.natAbs + 1 with hk
  set N := l ^ k with hNdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hl.ne_zero)
  have hN2 : 2 ≤ N := by
    have := Nat.lt_pow_self hl.one_lt (n := k); omega
  have hpN : ¬ p ∣ N := fun h =>
    hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h))
  have hNn : ¬ (N : ℤ) ∣ n := by
    intro h
    apply hn0
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
    rw [Int.natAbs_natCast]
    have := Nat.lt_pow_self hl.one_lt (n := k); omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t (by omega : 0 < N)
  obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_pow_nat_eq u (by omega : 0 < N)
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hy; exact ht0 hy.symm
  have hz00 : z0 ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hz0; exact hu0 hz0.symm
  have hξ := hτmov N hN1 hpN y hy
  set ξ := τ y / y with hξdef
  have hτy : τ y = ξ * y := (div_mul_cancel₀ _ hy0).symm
  have hτz : τ z0 = z0 := hN5b τ hτI u hus husi hu0 hτu N hN1 hpN z0 hz0
  set w' := y ^ n * z0 with hw'def
  have hw0 : w' ≠ 0 := mul_ne_zero (zpow_ne_zero _ hy0) hz00
  have hw' : w' ^ N = β := by
    have hyn : (y ^ n) ^ N = t ^ n := by
      rw [← zpow_natCast (y ^ n), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy]
    rw [hw'def, mul_pow, hyn, hz0, hu, mul_div_cancel₀ _ htn0]
  have hτw : τ w' = ξ ^ n * w' := by
    rw [hw'def, map_mul, map_zpow₀, hτy, hτz, mul_zpow, mul_assoc]
  have hξN : ξ ^ N = 1 := hξ.pow_eq_one
  have hξc : IsFrobeniusPeriodicConstant p (HE.Cl K') ξ := by
    have hcop : Nat.Coprime p N := Nat.Coprime.pow_right k ((Nat.coprime_primes hp hl).2 hpl)
    have hM := Nat.ModEq.pow_totient hcop
    have hM' : p ^ Nat.totient N % N = 1 := by
      rw [hM, Nat.one_mod_eq_one.2 (by omega)]
    exact ⟨_, Nat.totient_pos.2 (by omega), pow_eq_self_of_pow_eq_one_of_mod_eq_one N _ ξ hξN hM'⟩
  have hτξ : τ ξ = ξ := hτfix ξ (IntermediateField.subset_adjoin _ _ (Or.inl hξc))
  have hpow : ∀ m : ℕ, (τ ^ m) w' = (ξ ^ n) ^ m * w' := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, map_zpow₀, hτξ, hτw]; ring
  have hop := stabilizer_isOpen_of_isIntegral (K := K') (L := HE.Cl K') w'
  obtain ⟨z, hzc, hzP, k', hk'cop, hk'N⟩ :=
    proLPartModOpenSubgroup_holds K' l hl τ (MulAction.stabilizer (HE.GK K') w') hop
  have hzw : z w' = (τ ^ k') w' := by
    have h3 := MulAction.mem_stabilizer_iff.1 hk'N
    rw [AlgEquiv.smul_def, AlgEquiv.mul_apply] at h3
    have h4 := congrArg (τ ^ k') h3
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h4
    exact h4
  have hτI' : HE.InertAt τ s := by
    refine ⟨fun a => ?_, hτI.2⟩
    have h := hτI.1
    unfold FixesValuationSubring ValuationSubringImage at h
    constructor
    · intro ha
      rw [← h] at ha
      simpa [ValuationSubring.mem_comap] using ha
    · intro ha
      rw [← h]
      simpa [ValuationSubring.mem_comap] using ha
  refine ⟨z, inert_closure hτI' hzc, hzP, k, w', hw', ?_⟩
  rw [hzw, hpow]
  intro h
  have h1 : (ξ ^ n) ^ k' = 1 := by
    have := mul_right_cancel₀ hw0 (h.trans (one_mul w').symm)
    exact this
  rw [← zpow_natCast, ← zpow_mul, hξ.zpow_eq_one_iff_dvd] at h1
  have hcopZ : IsCoprime (N : ℤ) (k' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right k hk'cop).symm
  exact hNn (hcopZ.dvd_of_dvd_mul_right h1)

end G
end PadicSections

namespace PadicSections
namespace G

theorem unitAtInertialPair_holds : UnitAtInertialPair := unitAtInertialPair_of_tameRamification kummerPrimePowTameRamification_holds

end G
end PadicSections
