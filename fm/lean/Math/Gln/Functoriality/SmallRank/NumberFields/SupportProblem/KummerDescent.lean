import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.Statement
import Gln.ForMathlib.Compatibility.Statements
import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Defs
section
open CharactersWithLocalConditions Module

namespace ModularityOverCMFields.KummerCyclotomicDescent

theorem mem_of_fix (L : Fld) (z : Qb) (h : ∀ σ ∈ Gal L, σ z = z) : z ∈ L := by
  have : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
  have : IsGalois ℚ Qb := IsAlgClosure.isGalois ℚ Qb
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  exact fun σ hσ => h σ hσ

theorem fix_of_mem {L : Fld} {σ : G} (hσ : σ ∈ Gal L) {z : Qb} (hz : z ∈ L) : σ z = z :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z hz

theorem pow_tau {τ : G} {ζ y : Qb} (hζ : τ ζ = ζ) (hy : τ y = ζ * y) : ∀ j : ℕ, (τ ^ j) y = ζ ^ j * y
  | 0 => by simp
  | j + 1 => by rw [pow_succ', AlgEquiv.mul_apply, pow_tau hζ hy j, map_mul, map_pow, hζ, hy]; ring

theorem root_quot {L : Fld} {σ : G} (hσ : σ ∈ Gal L) {r : ℕ} {y : Qb} (hy : y ≠ 0) (hyL : y ^ r ∈ L) :
    (σ y / y) ^ r = 1 := by
  rw [div_pow, ← map_pow, fix_of_mem hσ hyL, div_self (pow_ne_zero _ hy)]

theorem kummer (L : Fld) {r : ℕ} (hr : r.Prime) (hμ : ∀ z : Qb, z ^ r = 1 → z ∈ L) {y w : Qb}
    (hy0 : y ≠ 0) (hw0 : w ≠ 0) (hyL : y ^ r ∈ L) (hwL : w ^ r ∈ L)
    (H : ∀ σ ∈ Gal L, σ y = y → σ w = w) : ∃ k : ℕ, w / y ^ k ∈ L := by
  have := Fact.mk hr
  by_cases hall : ∀ σ ∈ Gal L, σ y = y
  · exact ⟨0, by simpa using mem_of_fix L w (fun σ hσ => H σ hσ (hall σ hσ))⟩
  push Not at hall
  obtain ⟨τ, hτ, hτy⟩ := hall
  have hζr := root_quot hτ hy0 hyL
  have hζ1 : τ y / y ≠ 1 := fun h => hτy ((div_eq_one_iff_eq hy0).1 h)
  have hprim : IsPrimitiveRoot (τ y / y) r := orderOf_eq_prime hζr hζ1 ▸ IsPrimitiveRoot.orderOf _
  obtain ⟨k, -, hk⟩ := hprim.eq_pow_of_pow_eq_one (root_quot hτ hw0 hwL)
  refine ⟨k, mem_of_fix L _ (fun σ hσ => ?_)⟩
  set ζ := τ y / y with hζdef
  have hζ0 : ζ ≠ 0 := hprim.ne_zero hr.ne_zero
  obtain ⟨a, ha, hsa⟩ := hprim.eq_pow_of_pow_eq_one (root_quot hσ hy0 hyL)
  have hσy : σ y = ζ ^ a * y := by rw [hsa, div_mul_cancel₀ _ hy0]
  have hτy' : τ y = ζ * y := by rw [hζdef, div_mul_cancel₀ _ hy0]
  have hτw : τ w = ζ ^ k * w := by rw [hk, div_mul_cancel₀ _ hw0]
  have hζL : ζ ∈ L := hμ ζ hζr
  have hρ : σ * τ ^ (r - a) ∈ Gal L := (Gal L).mul_mem hσ ((Gal L).pow_mem hτ _)
  have hρy : (σ * τ ^ (r - a)) y = y := by
    rw [AlgEquiv.mul_apply, pow_tau (fix_of_mem hτ hζL) hτy', map_mul, map_pow, fix_of_mem hσ hζL, hσy,
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel ha.le, hζr, one_mul]
  have hρw := H _ hρ hρy
  rw [AlgEquiv.mul_apply, pow_tau (fix_of_mem hτ (pow_mem hζL k)) hτw, map_mul, map_pow, map_pow,
    fix_of_mem hσ hζL] at hρw
  have hσw : σ w = ζ ^ (k * a) * w := by
    have e : ζ ^ (k * a) * (ζ ^ k) ^ (r - a) = 1 := by
      rw [← pow_mul, ← pow_add, ← mul_add, Nat.add_sub_cancel' ha.le, mul_comm, pow_mul, hζr, one_pow]
    calc σ w = ζ ^ (k * a) * ((ζ ^ k) ^ (r - a) * σ w) := by rw [← mul_assoc, e, one_mul]
      _ = _ := by rw [hρw]
  rw [map_div₀, map_pow, hσy, hσw, mul_pow, ← pow_mul, mul_comm a k]
  field_simp

end ModularityOverCMFields.KummerCyclotomicDescent
end
section
open NumberField IsDedekindDomain

namespace ModularityOverCMFields.KummerCyclotomicDescent

variable {K : Type*} [Field K] [NumberField K]

noncomputable def lv (v : HeightOneSpectrum (𝓞 K)) (z : K) : ℤ := WithZero.log (v.valuation K z)

theorem logValuation_mul (v : HeightOneSpectrum (𝓞 K)) {z z' : K} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    lv v (z * z') = lv v z + lv v z' := by
  unfold lv
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2 hz')]

theorem logValuation_zpow (v : HeightOneSpectrum (𝓞 K)) (z : K) (n : ℤ) : lv v (z ^ n) = n * lv v z := by
  unfold lv
  rw [map_zpow₀, WithZero.log_zpow, zsmul_eq_mul, Int.cast_id]

theorem logValuation_pow (v : HeightOneSpectrum (𝓞 K)) (z : K) (n : ℕ) : lv v (z ^ n) = n * lv v z := by
  rw [← zpow_natCast, logValuation_zpow]

theorem val_eq_one {v : HeightOneSpectrum (𝓞 K)} {z : K} (hz : z ≠ 0) (h : lv v z = 0) :
    v.valuation K z = 1 := by
  rw [← WithZero.exp_log (x := v.valuation K z) ((Valuation.ne_zero_iff _).2 hz)]
  unfold lv at h
  rw [h]; rfl

theorem unitOf {z : K} (hz : z ≠ 0) (h : ∀ v, lv v z = 0) : ∃ U : (𝓞 K)ˣ, ((U : 𝓞 K) : K) = z := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K z
    (fun v => (val_eq_one hz (h v)).le)
  have hi : ∀ v : HeightOneSpectrum (𝓞 K), lv v z⁻¹ = 0 := fun v => by
    rw [← zpow_neg_one, logValuation_zpow, h v, mul_zero]
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K z⁻¹
    (fun v => (val_eq_one (inv_ne_zero hz) (hi v)).le)
  have hab : a * b = 1 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hz]
  exact ⟨⟨a, b, hab, by rw [mul_comm, hab]⟩, ha⟩

end ModularityOverCMFields.KummerCyclotomicDescent
end
section
open NumberField IsDedekindDomain NumberField.Units

namespace ModularityOverCMFields.KummerCyclotomicDescent

variable {K : Type*} [Field K] [NumberField K]

abbrev unitsModTorsionModule (K : Type*) [Field K] [NumberField K] : Module ℤ (Additive ((𝓞 K)ˣ ⧸ torsion K)) :=
  @AddCommGroup.toIntModule _ Additive.addCommGroup

attribute [local instance] unitsModTorsionModule

theorem alg_id {q v : K} (hq : q ≠ 0) (hv : v ≠ 0) (k r : ℕ) (c a l : ℤ) (h : a = k * c + r * l) :
    (q ^ k * v ^ r) ^ c * q ^ (-a) = (q ^ (-l) * v ^ c) ^ r := by
  simp only [← zpow_natCast, mul_zpow, ← zpow_mul]
  rw [mul_right_comm, ← zpow_add₀ hq, h]
  congr 2 <;> ring

theorem logValuation_of_eq_pow_mul_pow {q x v : K} (hq : q ≠ 0) (hv : v ≠ 0) (k r : ℕ) (he : x = q ^ k * v ^ r)
    (P : HeightOneSpectrum (𝓞 K)) : lv P x = k * lv P q + r * lv P v := by
  rw [he, logValuation_mul P (pow_ne_zero _ hq) (pow_ne_zero _ hv), logValuation_pow, logValuation_pow]

theorem ne_pow_mul_pow_of_independent {q x : K} (hx : x ≠ 0) (hq : q ≠ 0) (hind : ∀ m k : ℤ, x ^ m = q ^ k → m = 0)
    (P0 : HeightOneSpectrum (𝓞 K)) (hc : lv P0 q ≠ 0) :
    ∃ b : ℕ, ∀ r : ℕ, b < r → ∀ (k : ℕ) (v : K), x ≠ q ^ k * v ^ r := by
  have hv0 : ∀ (r k : ℕ) (v : K), 0 < r → x = q ^ k * v ^ r → v ≠ 0 := by
    rintro r k v hr he rfl; apply hx; rw [he, zero_pow hr.ne', mul_zero]
  by_cases hA : ∃ P, lv P x * lv P0 q - lv P0 x * lv P q ≠ 0
  · obtain ⟨P, hP⟩ := hA
    refine ⟨(lv P x * lv P0 q - lv P0 x * lv P q).natAbs, fun r hr k v he => ?_⟩
    have hv := hv0 r k v (by omega) he
    have e1 := logValuation_of_eq_pow_mul_pow hq hv k r he P
    have e0 := logValuation_of_eq_pow_mul_pow hq hv k r he P0
    have hd : (r : ℤ) ∣ lv P x * lv P0 q - lv P0 x * lv P q :=
      ⟨lv P v * lv P0 q - lv P0 v * lv P q, by rw [e1, e0]; ring⟩
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hP) (Int.natCast_dvd.1 hd)
    omega
  push Not at hA
  set c := lv P0 q
  set a := lv P0 x
  have hu0 : x ^ c * q ^ (-a) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hq)
  have hlu : ∀ P, lv P (x ^ c * q ^ (-a)) = 0 := fun P => by
    rw [logValuation_mul P (zpow_ne_zero _ hx) (zpow_ne_zero _ hq), logValuation_zpow, logValuation_zpow]; linarith [hA P]
  obtain ⟨U, hU⟩ := unitOf hu0 hlu
  have hnt : Additive.ofMul (QuotientGroup.mk U : (𝓞 K)ˣ ⧸ torsion K) ≠ 0 := by
    intro h
    have hm : U ∈ torsion K := (QuotientGroup.eq_one_iff U).1 h
    obtain ⟨n, hn, hUn⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion _).1 hm)
    have h1 : (x ^ c * q ^ (-a)) ^ n = 1 := by
      rw [← hU, ← map_pow, ← Units.val_pow_eq_pow_val, hUn]; simp
    rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_eq_one_iff_eq_inv₀
      (zpow_ne_zero _ hq), ← zpow_neg, neg_mul, neg_neg] at h1
    have := hind _ _ h1
    rcases mul_eq_zero.1 this with h2 | h2
    · exact hc h2
    · omega
  obtain ⟨i, hi⟩ : ∃ i, (basisModTorsion K).repr (Additive.ofMul (QuotientGroup.mk U)) i ≠ 0 := by
    by_contra h; push Not at h; apply hnt
    apply (basisModTorsion K).repr.injective; ext j; simp [h j]
  refine ⟨((basisModTorsion K).repr (Additive.ofMul (QuotientGroup.mk U)) i).natAbs, fun r hr k v he => ?_⟩
  have hr0 : 0 < r := by omega
  have hv := hv0 r k v hr0 he
  have e0 := logValuation_of_eq_pow_mul_pow hq hv k r he P0
  have ht : (q ^ (-lv P0 v) * v ^ c) ^ r = x ^ c * q ^ (-a) := by
    rw [← alg_id hq hv k r c a _ e0, he]
  have ht0 : q ^ (-lv P0 v) * v ^ c ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (zpow_ne_zero _ hv)
  have hlt : ∀ P, lv P (q ^ (-lv P0 v) * v ^ c) = 0 := fun P => by
    have h1 := hlu P
    rw [← ht, logValuation_pow] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · omega
    · exact h2
  obtain ⟨T, hT⟩ := unitOf ht0 hlt
  have hUT : U = T ^ r := by
    apply Units.ext; apply IsFractionRing.injective (𝓞 K) K
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact hU.trans (ht.symm.trans (by rw [← hT]))
  have hd : (r : ℤ) ∣ (basisModTorsion K).repr (Additive.ofMul (QuotientGroup.mk U)) i := by
    refine ⟨(basisModTorsion K).repr (Additive.ofMul (QuotientGroup.mk T)) i, ?_⟩
    rw [hUT, QuotientGroup.mk_pow, ofMul_pow, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
  have := Nat.le_of_dvd (Int.natAbs_pos.2 hi) (Int.natCast_dvd.1 hd)
  omega

end ModularityOverCMFields.KummerCyclotomicDescent
end
section
open CharactersWithLocalConditions Module NumberField

namespace ModularityOverCMFields.KummerCyclotomicDescent

theorem not_dvd_tot {r m : ℕ} (hr : r.Prime) (hm0 : 0 < m) (hmr : m < r) : ¬ r ∣ (m * r).totient := by
  have hc : m.Coprime r := ((hr.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hm0 hmr)).symm
  rw [Nat.totient_mul hc, Nat.totient_prime hr]
  intro h
  rcases hr.dvd_mul.1 h with h1 | h1
  · have := Nat.le_of_dvd (Nat.totient_pos.2 hm0) h1
    have := Nat.totient_le m
    omega
  · have := Nat.le_of_dvd (by have := hr.two_le; omega) h1
    omega

theorem deg_dvd (N : Fld) {n : ℕ} (hn : 0 < n) {ζ : Qb} (hζ : IsPrimitiveRoot ζ n) :
    FiniteDimensional N (IntermediateField.adjoin N {ζ}) ∧
      finrank N (IntermediateField.adjoin N {ζ}) ∣ n.totient := by
  have : NeZero n := ⟨hn.ne'⟩
  have : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
  have : Algebra.IsAlgebraic ℚ Qb := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic N Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) N
  have := IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension N hζ
  have hfd : FiniteDimensional N (IntermediateField.adjoin N {ζ}) :=
    IsCyclotomicExtension.finiteDimensional {n} N _
  have : IsGalois N (IntermediateField.adjoin N {ζ}) := IsCyclotomicExtension.isGalois {n} N _
  have hζ' : IsPrimitiveRoot (⟨ζ, IntermediateField.mem_adjoin_simple_self N ζ⟩ :
      IntermediateField.adjoin N {ζ}) n :=
    hζ.of_map_of_injective (f := algebraMap (IntermediateField.adjoin N {ζ}) Qb)
      (algebraMap (IntermediateField.adjoin N {ζ}) Qb).injective
  refine ⟨hfd, ?_⟩
  rw [← IsGalois.card_aut_eq_finrank, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_dvd_of_injective _ (IsPrimitiveRoot.autToPow_injective N hζ')

theorem descend (N : Fld) {r m : ℕ} (hr : r.Prime) (hm0 : 0 < m) (hmr : m < r) {ζ : Qb}
    (hζ : IsPrimitiveRoot ζ (m * r)) {z u : Qb} (hz : z ∈ N) (hz0 : z ≠ 0)
    (hu : u ∈ IntermediateField.adjoin N {ζ}) (hur : u ^ r = z) : ∃ v ∈ N, v ^ r = z := by
  obtain ⟨hfin, hdvd⟩ := deg_dvd N (Nat.mul_pos hm0 hr.pos) hζ
  have : Module.Free N (IntermediateField.adjoin N {ζ}) := Module.Free.of_divisionRing _ _
  set d := finrank N (IntermediateField.adjoin N {ζ})
  have hd : d.Coprime r := Nat.Coprime.coprime_dvd_left hdvd
    (Nat.coprime_comm.1 ((hr.coprime_iff_not_dvd).2 (not_dvd_tot hr hm0 hmr)))
  set u' : IntermediateField.adjoin N {ζ} := ⟨u, hu⟩
  set z' : N := ⟨z, hz⟩
  have e : u' ^ r = algebraMap N _ z' := Subtype.ext (by simpa [u', z'] using hur)
  have hz0' : z' ≠ 0 := fun h => hz0 (congrArg Subtype.val h)
  have hn : Algebra.norm N u' ^ r = z' ^ d := by rw [← map_pow, e, Algebra.norm_algebraMap]
  have hg : ((d : ℤ) * Nat.gcdA d r + r * Nat.gcdB d r) = 1 := by
    have := Nat.gcd_eq_gcd_ab d r
    rw [hd.gcd_eq_one] at this
    exact_mod_cast this.symm
  refine ⟨((Algebra.norm N u' ^ Nat.gcdA d r * z' ^ Nat.gcdB d r : N) : Qb), SetLike.coe_mem _, ?_⟩
  have key : (Algebra.norm N u' ^ Nat.gcdA d r * z' ^ Nat.gcdB d r) ^ r = z' := by
    rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (Nat.gcdA d r), zpow_mul,
      zpow_natCast, hn, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hz0', mul_comm (Nat.gcdB d r), hg, zpow_one]
  rw [← IntermediateField.coe_pow, key]

end ModularityOverCMFields.KummerCyclotomicDescent
end
section
open CharactersWithLocalConditions NumberField IsDedekindDomain

namespace ModularityOverCMFields.KummerCyclotomicDescent

theorem ne_nat_pow_mul_pow_of_independent (Q : ℕ) (N : Fld) (x : Qb) (hQ : 1 < Q) (hN : FiniteDimensional ℚ N) (hx : x ∈ N)
    (hx0 : x ≠ 0) (hind : ∀ m k : ℤ, x ^ m = (Q : Qb) ^ k → m = 0) :
    ∃ b : ℕ, ∀ r : ℕ, b < r → ∀ (k : ℕ) (v : Qb), v ∈ N → x ≠ (Q : Qb) ^ k * v ^ r := by
  have : NumberField N := { to_charZero := inferInstance, to_finiteDimensional := hN }
  have hq0 : (Q : N) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hx0' : (⟨x, hx⟩ : N) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hind' : ∀ m k : ℤ, (⟨x, hx⟩ : N) ^ m = (Q : N) ^ k → m = 0 := fun m k h => hind m k (by
    have := congrArg (algebraMap N Qb) h
    rwa [map_zpow₀, map_zpow₀, map_natCast] at this)
  obtain ⟨P0, hP0⟩ : ∃ P : HeightOneSpectrum (𝓞 N), lv P (Q : N) ≠ 0 := by
    by_contra hP
    push Not at hP
    obtain ⟨U, hU⟩ := unitOf hq0 hP
    have h1 : (((U⁻¹ : (𝓞 N)ˣ) : 𝓞 N) : N) = (Q : N)⁻¹ := by
      have := congrArg (algebraMap (𝓞 N) N) (Units.inv_mul U)
      rw [map_mul, map_one] at this
      exact eq_inv_of_mul_eq_one_left (by rw [← hU]; exact this)
    have h3 : IsIntegral ℤ ((Q : N)⁻¹) := h1 ▸ RingOfIntegers.isIntegral_coe _
    have h4 : (Q : N)⁻¹ = algebraMap ℚ N ((Q : ℚ)⁻¹) := by simp
    rw [h4, CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ N).injective] at h3
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
    have h5 : (Q : ℚ) * (n : ℚ) = 1 := by
      rw [show ((n : ℚ)) = algebraMap ℤ ℚ n from rfl, hn]
      field_simp
    have h6 : (Q : ℤ) * n = 1 := by exact_mod_cast h5
    have := Int.eq_one_of_mul_eq_one_right (by positivity) h6
    omega
  obtain ⟨b, hb⟩ := ne_pow_mul_pow_of_independent hx0' hq0 hind' P0 hP0
  refine ⟨b, fun r hr k v hv he => hb r hr k ⟨v, hv⟩ (Subtype.ext ?_)⟩
  simpa using he

end ModularityOverCMFields.KummerCyclotomicDescent
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace ModularityOverCMFields.Z
def Cond (Q r : ℕ) (σ : G) (N' : Fld) : Prop := ∃ (b : ℕ) (z y : Qb), IsPrimitiveRoot z (r ^ (b + 1)) ∧ y ^ r ^ b = Q ∧
  σ (z ^ r) = z ^ r ∧ σ y = y ∧ σ z ≠ z ∧ z ∈ N' ∧ y ∈ N'
def Ind (Q : ℕ) (x : Qb) : Prop := x ≠ 0 ∧ ∀ m k : ℤ, x ^ m = (Q : Qb) ^ k → m = 0
def KummerTwoPrimes : Prop := ∀ (Q r₁ r₂ : ℕ) (N : Fld), 1 < Q → r₁.Prime → r₂.Prime → FiniteDimensional ℚ N →
  ∃ (σ : G) (N' : Fld), σ ∈ Gal N ∧ FiniteDimensional ℚ N' ∧ Cond Q r₁ σ N' ∧ Cond Q r₂ σ N'
def IndependentNotPrimePower : Prop := ∀ (Q : ℕ) (N : Fld) (x : Qb), 1 < Q → FiniteDimensional ℚ N → x ∈ N → Ind Q x → ∃ b : ℕ,
  ∀ (r m : ℕ) (y w : Qb), r.Prime → b < r → 0 < m → m < r → y ^ r = Q → w ^ r = x →
    ∃ σ ∈ Gal (N ⊔ cyc (m * r)), σ y = y ∧ σ w ≠ w
def KummerTwoPrimesTwoElements : Prop := ∀ (Q r₁ r₂ b : ℕ) (N : Fld) (x : Fin 2 → Qb), 1 < Q → r₁.Prime → r₂.Prime → FiniteDimensional ℚ N →
  (∀ i, x i ∈ N ∧ Ind Q (x i)) → ∃ (r : ℕ) (σ : G) (N' : Fld) (y : Qb) (w : Fin 2 → Qb), r.Prime ∧ b < r ∧
    σ ∈ Gal (N ⊔ cyc r) ∧ FiniteDimensional ℚ N' ∧ Cond Q r₁ σ N' ∧ Cond Q r₂ σ N' ∧ y ^ r = Q ∧ σ y = y ∧ y ∈ N' ∧
    ∀ i, w i ^ r = x i ∧ σ (w i) ≠ w i ∧ w i ∈ N'
def KummerTwoElementsImplication : Prop := KummerTwoPrimes → IndependentNotPrimePower → KummerTwoPrimesTwoElements
def KummerTwoPowerRootMoved : Prop := ∀ (Q : ℕ) (N : Fld), 1 < Q → FiniteDimensional ℚ N → ∃ (s : ℕ) (w : Qb) (σ : G), σ ∈ Gal N ∧
  w ^ 2 ^ s = Q ∧ σ w ≠ w ∧ ∀ (b : ℕ) (z : Qb), z ^ 2 ^ b = 1 → σ z = z
structure At (p : ℕ) [Fact p.Prime] (𝔓 : Ideal Zb) (φ : G) (e : Qb →+* Ql p) : Prop where
  max : 𝔓.IsMaximal
  mem : (p : Zb) ∈ 𝔓
  frob : IsFrob ⊥ 𝔓 φ
  emb : ∀ z : Zb, z ∈ 𝔓 ↔ ‖e z‖ < 1
def ReductionTorsionCase : Prop := (∀ (Q r p : ℕ) (𝔓 : Ideal Zb) (φ : G) (N' : Fld), r.Prime → p.Prime → ¬ p ∣ r * Q → 𝔓.IsMaximal →
    (p : Zb) ∈ 𝔓 → IsFrob ⊥ 𝔓 φ → Cond Q r φ N' → ¬ r ∣ orderOf (Q : ZMod p) ∧ ¬ r ∣ orderOf (Q : ZMod (p ^ 2))) ∧
  (∀ (Q a b : ℕ), a.Coprime b → orderOf (Q : ZMod (a * b)) = (orderOf (Q : ZMod a)).lcm (orderOf (Q : ZMod b))) ∧
  ∀ (p : ℕ) [Fact p.Prime] (x : Ql p) (m : ℕ), ¬ p ∣ m → x ^ m = 1 → ‖x - 1‖ < 1 → x = 1
def ReductionIndependentCase : Prop := ∀ (Q r n p : ℕ) [Fact p.Prime] 𝔓 φ (e : Qb →+* Ql p) (x y w : Qb), At p 𝔓 φ e → r.Prime → n.Prime →
  n < r → r < p → ¬ p ∣ Q → ¬ n ∣ Q → ‖e x‖ = 1 → (∀ u, ‖e (φ u)‖ = ‖e u‖) → φ ∈ Gal (cyc r) → φ x = x → y ^ r = Q →
  φ y = y → w ^ r = x → φ w ≠ w → ¬ ‖e x ^ orderOf (Q : ZMod (p ^ 2 * n)) - 1‖ < 1
def RC : Prop := ∀ (Q k s n p : ℕ) [Fact p.Prime] 𝔓 φ (e : Qb →+* Ql p) (x w : Qb), At p 𝔓 φ e → n.Prime → n < p →
  2 * k < p → ¬ p ∣ Q → ¬ n ∣ Q → 0 < k → x ^ (2 * k) * (Q : Qb) ^ k = 1 → φ ∈ Gal (cyc (2 ^ (s + k + n))) →
  w ^ 2 ^ s = Q → φ w ≠ w → ¬ ‖e x ^ orderOf (Q : ZMod (p ^ 2 * n)) - 1‖ < 1
def KummerSupportProblemTwoElements : Prop := ∀ (Q b₀ : ℕ) (N : Fld) (x : Fin 2 → Qb), 1 < Q → FiniteDimensional ℚ N → GalOver ⊥ N →
  (∀ i, x i ∈ N ∧ x i ≠ 0) →
  ((∀ i, x i ≠ 1 ∧ ∀ m k : ℤ, m ≠ 0 → x i ^ m = (Q : Qb) ^ k → k = 0) ∨
    ∃ k : ℕ, 0 < k ∧ ∀ i, x i ^ (2 * k) * (Q : Qb) ^ k = 1) →
  ∃ (n : ℕ) (N' : Fld) (σ : G) (b₁ : ℕ), n.Prime ∧ b₀ < n ∧ N ≤ N' ∧ FiniteDimensional ℚ N' ∧ GalOver ⊥ N' ∧ σ ∈ Gal N ∧
    ∀ (p : ℕ) [Fact p.Prime] 𝔓 φ (e : Qb →+* Ql p), b₁ < p → At p 𝔓 φ e → σ⁻¹ * φ ∈ Gal N' →
      ∀ i, ¬ ‖e (x i) ^ orderOf (Q : ZMod (p ^ 2 * n)) - 1‖ < 1
def ChebotarevBoundedPrimePart : Prop := ∀ (N N' : Fld) (σ : G) (B : Finset ℕ), GalOver ⊥ N → N ≤ N' → GalOver ⊥ N' → FiniteDimensional ℚ N' →
  σ ∈ Gal N → ∃ c : ℕ, ∀ b : ℕ, ∃ l : ℕ, l.Prime ∧ b < l ∧ EllipticTateModule.SplC l N ∧ (∀ r ∈ B, r.Prime → ¬ r ^ c ∣ l - 1) ∧
    ∃ (𝔓 : Ideal Zb) (φ : G), 𝔓.IsMaximal ∧ (l : Zb) ∈ 𝔓 ∧ IsFrob ⊥ 𝔓 φ ∧ σ⁻¹ * φ ∈ Gal N'
def KummerReduction : Prop := KummerTwoPrimes → KummerTwoPrimesTwoElements → KummerTwoPowerRootMoved → ReductionTorsionCase → ReductionIndependentCase → RC → ChebotarevBoundedPrimePart → KummerSupportProblemTwoElements
def PadicComplexIsoExists : Prop := (∀ (p : ℕ) [Fact p.Prime] (𝔓 : Ideal Zb) (j : Qb →+* ℂ), 𝔓.IsMaximal → (p : Zb) ∈ 𝔓 →
    ∃ (ι : Ql p ≃+* ℂ) (e : Qb →+* Ql p), (∀ x, ι (e x) = j x) ∧ ∀ z : Zb, z ∈ 𝔓 ↔ ‖e z‖ < 1) ∧
  (∀ (p : ℕ) [Fact p.Prime] (A : ℂ), A ≠ 0 → (∀ ι : Ql p ≃+* ℂ, ‖ι.symm A‖ = 1) → IsAlgebraic ℚ A) ∧
  ∃ j : Qb →+* ℂ, ∀ A : ℂ, IsAlgebraic ℚ A → A ∈ Set.range j
end ModularityOverCMFields.Z
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace ModularityOverCMFields.KummerGaloisMovesRoots
open ModularityOverCMFields.Z

theorem apply_eq_self_of_mem_gal {k : Fld} {s : G} (h : s ∈ Gal k) {x : Qb} (hx : x ∈ k) : s x = x :=
  (IntermediateField.mem_fixingSubgroup_iff k s).1 h x hx

theorem galMono {k k' : Fld} (h : k ≤ k') {s : G} (hs : s ∈ Gal k') : s ∈ Gal k :=
  (IntermediateField.mem_fixingSubgroup_iff k s).2 fun x hx => apply_eq_self_of_mem_gal hs (h hx)

theorem cycMem {n : ℕ} {z : Qb} (h : z ^ n = 1) : z ∈ cyc n :=
  IntermediateField.subset_adjoin ℚ _ h

theorem finAdj (S : Set Qb) (hS : S.Finite) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) := by
  have : Finite S := hS
  have : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
  have : Algebra.IsAlgebraic ℚ Qb := IsAlgClosure.isAlgebraic
  exact IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

theorem cycFin {n : ℕ} (hn : 0 < n) : FiniteDimensional ℚ (cyc n) :=
  finAdj _ ((Polynomial.nthRootsFinset n (1 : Qb)).finite_toSet.subset fun _ hz =>
    (Polynomial.mem_nthRootsFinset hn _).2 hz)

theorem pwMul {t : G} {c w : Qb} (hc : t c = c) (hw : t w = c * w) (k : ℕ) : (t ^ k) w = c ^ k * w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hc, hw]
    ring

theorem fixPow {t : G} {c : Qb} (h : t c = c) (k : ℕ) : (t ^ k) c = c := by
  simpa using pwMul (t := t) (c := 1) (w := c) (map_one t) (by simpa using h) k

theorem pow_fixes_rootsOfUnity_of_fixes_rootsOfUnity {t : G} {r : ℕ} (hr : 0 < r) (h : ∀ c : Qb, c ^ r = 1 → t c = c) (n : ℕ) :
    ∀ z : Qb, z ^ r ^ n = 1 → (t ^ r ^ n) z = z := by
  induction n with
  | zero =>
    intro z hz
    have : z = 1 := by simpa using hz
    simp [this]
  | succ n ih =>
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (pow_ne_zero _ hr.ne')] at hz
      exact zero_ne_one hz
    have h1 : (t ^ r ^ n) (z ^ r) = z ^ r := ih _ (by rw [← pow_mul, ← pow_succ', hz])
    have hc : ((t ^ r ^ n) z / z) ^ r = 1 := by
      rw [div_pow, ← map_pow, h1, div_self (pow_ne_zero _ hz0)]
    have hw : (t ^ r ^ n) z = ((t ^ r ^ n) z / z) * z := by field_simp
    have := pwMul (fixPow (h _ hc) (r ^ n)) hw r
    rw [pow_succ, pow_mul, this, hc, one_mul]

theorem radFix {t : G} {r Q b : ℕ} {z y : Qb} (hr : r.Prime) (hQ : 0 < Q)
    (h : ∀ c : Qb, c ^ r = 1 → t c = c) (hz : IsPrimitiveRoot z (r ^ (b + 1))) (hy : y ^ r ^ b = Q) :
    ∃ K, (t ^ r ^ K) z = z ∧ (t ^ r ^ K) y = y := by
  refine ⟨b + 1 + b, ?_⟩
  have hu := pow_fixes_rootsOfUnity_of_fixes_rootsOfUnity hr.pos h (b + 1)
  have he : ∀ c : Qb, c ^ r ^ b = 1 → c ^ r ^ (b + 1) = 1 := fun c e => by rw [pow_succ, pow_mul, e, one_pow]
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hr.ne_zero)] at hy
    exact (Nat.cast_ne_zero.2 hQ.ne') hy.symm
  have hc : ((t ^ r ^ (b + 1)) y / y) ^ r ^ b = 1 := by
    rw [div_pow, ← map_pow, hy, map_natCast, ← hy, div_self (pow_ne_zero _ hy0)]
  have hc' : (t ^ r ^ (b + 1)) ((t ^ r ^ (b + 1)) y / y) = (t ^ r ^ (b + 1)) y / y :=
    hu _ (he _ hc)
  have hw : (t ^ r ^ (b + 1)) y = ((t ^ r ^ (b + 1)) y / y) * y := by field_simp
  rw [pow_add, pow_mul]
  exact ⟨fixPow (hu z hz.pow_eq_one) _, by rw [pwMul hc' hw, hc, one_mul]⟩

theorem condAux {s t : G} {Q r : ℕ} {N' N'' : Fld} (hr : r.Prime) (hQ : 0 < Q) (hle : N' ≤ N'')
    (h : ∀ c : Qb, c ^ r = 1 → t c = c) (hc : Cond Q r s N') :
    ∃ K, ∀ m, Cond Q r (s * t ^ (r ^ K * m)) N'' := by
  obtain ⟨b, z, y, hz, hy, e1, e2, e3, e4, e5⟩ := hc
  obtain ⟨K, k1, k2⟩ := radFix hr hQ h hz hy
  refine ⟨K, fun m => ?_⟩
  have f1 : (t ^ (r ^ K * m)) z = z := by rw [pow_mul]; exact fixPow k1 m
  have f2 : (t ^ (r ^ K * m)) y = y := by rw [pow_mul]; exact fixPow k2 m
  refine ⟨b, z, y, hz, hy, ?_, ?_, ?_, hle e4, hle e5⟩
  · rw [AlgEquiv.mul_apply, map_pow, f1, e1]
  · rw [AlgEquiv.mul_apply, f2, e2]
  · rw [AlgEquiv.mul_apply, f1]; exact e3

theorem moved {s s₂ : G} {w x : Qb} {r M : ℕ} (hcop : Nat.Coprime r M) (hr : 0 < r) (hw : w ^ r = x)
    (hx : s x = x) (hx0 : x ≠ 0) (hfix : ∀ c : Qb, c ^ r = 1 → s c = c) (hmv : s w ≠ w)
    (h2 : ∀ c : Qb, c ^ r = 1 → s₂ c = c) (h2w : s₂ w = w) : (s₂ * s ^ M) w ≠ w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hr.ne'] at hw
    exact hx0 hw.symm
  have hc : (s w / w) ^ r = 1 := by
    rw [div_pow, ← map_pow, hw, hx, ← hw, div_self (pow_ne_zero _ hw0)]
  have hsw : s w = (s w / w) * w := by field_simp
  have hc1 : s w / w ≠ 1 := fun e => hmv (by rw [hsw, e, one_mul])
  intro e
  rw [AlgEquiv.mul_apply, pwMul (hfix _ hc) hsw, map_mul, map_pow, h2 _ hc, h2w] at e
  have hM : (s w / w) ^ M = 1 := mul_right_cancel₀ hw0 (by rw [e, one_mul])
  have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hc) (orderOf_dvd_of_pow_eq_one hM)
  rw [hcop, Nat.dvd_one, orderOf_eq_one_iff] at this
  exact hc1 this

theorem moveBoth (P : G → Prop) (hm : ∀ a b, P a → P b → P (a * b)) {s₀ s₁ : G} {w₀ w₁ : Qb} (p₀ : P s₀) (p₁ : P s₁)
    (h₀ : s₀ w₀ ≠ w₀) (h₁ : s₁ w₁ ≠ w₁) : ∃ s, P s ∧ s w₀ ≠ w₀ ∧ s w₁ ≠ w₁ := by
  by_cases a : s₀ w₁ = w₁
  · by_cases b : s₁ w₀ = w₀
    · refine ⟨s₀ * s₁, hm _ _ p₀ p₁, ?_, ?_⟩
      · rw [AlgEquiv.mul_apply, b]; exact h₀
      · intro e
        rw [AlgEquiv.mul_apply] at e
        exact h₁ (s₀.injective (e.trans a.symm))
    · exact ⟨s₁, p₁, b, h₁⟩
  · exact ⟨s₀, p₀, h₀, a⟩

end ModularityOverCMFields.KummerGaloisMovesRoots
namespace ModularityOverCMFields.Z
open ModularityOverCMFields.KummerGaloisMovesRoots

theorem kHOf_holds : KummerTwoElementsImplication := by
  intro hG hI Q r₁ r₂ b N x hQ h₁ h₂ hN hx
  have hQ0 : 0 < Q := by omega
  have p₁ := h₁.pos
  have p₂ := h₂.pos
  have hpos : 0 < 4 * r₁ * r₂ := by positivity
  haveI := hN
  haveI := cycFin hpos
  have f₁ : FiniteDimensional ℚ (N ⊔ cyc (4 * r₁ * r₂) : Fld) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨b₀, hb₀⟩ := hI Q _ (x 0) hQ f₁ (le_sup_left (a := N) (hx 0).1) (hx 0).2
  obtain ⟨b₁, hb₁⟩ := hI Q _ (x 1) hQ f₁ (le_sup_left (a := N) (hx 1).1) (hx 1).2
  obtain ⟨r, hrb, hr⟩ := Nat.exists_infinite_primes (b + b₀ + b₁ + 4 * r₁ * r₂ + 2)
  have l₁ : r₁ ≤ 4 * r₁ * r₂ := Nat.le_of_dvd hpos ⟨4 * r₂, by ring⟩
  have l₂ : r₂ ≤ 4 * r₁ * r₂ := Nat.le_of_dvd hpos ⟨4 * r₁, by ring⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Q : Qb) hr.pos
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq (x 0) hr.pos
  obtain ⟨w₁, hw₁⟩ := IsAlgClosed.exists_pow_nat_eq (x 1) hr.pos
  obtain ⟨s₀, ms₀, ys₀, vs₀⟩ := hb₀ r 1 y w₀ hr (by omega) one_pos (by omega) hy hw₀
  obtain ⟨s₁, ms₁, ys₁, vs₁⟩ := hb₁ r 1 y w₁ hr (by omega) one_pos (by omega) hy hw₁
  rw [one_mul] at ms₀ ms₁
  obtain ⟨s, ⟨ms, ys⟩, v₀, v₁⟩ := moveBoth (fun s => s ∈ Gal ((N ⊔ cyc (4 * r₁ * r₂)) ⊔ cyc r) ∧ s y = y)
    (fun a c ha hc => ⟨mul_mem ha.1 hc.1, by rw [AlgEquiv.mul_apply, hc.2, ha.2]⟩)
    (s₀ := s₀) (s₁ := s₁) ⟨ms₀, ys₀⟩ ⟨ms₁, ys₁⟩ vs₀ vs₁
  haveI := cycFin hr.pos
  haveI := f₁
  haveI fA := finAdj {y, w₀, w₁} (by simp)
  have f₂ : FiniteDimensional ℚ (((N ⊔ cyc (4 * r₁ * r₂)) ⊔ cyc r) ⊔ IntermediateField.adjoin ℚ {y, w₀, w₁} : Fld) := by
    haveI : FiniteDimensional ℚ ((N ⊔ cyc (4 * r₁ * r₂)) ⊔ cyc r : Fld) := IntermediateField.finiteDimensional_sup _ _
    exact IntermediateField.finiteDimensional_sup _ _
  obtain ⟨s₂, N', ms₂, fN', c₁, c₂⟩ := hG Q r₁ r₂ _ hQ h₁ h₂ f₂
  have ms₂' : s₂ ∈ Gal ((N ⊔ cyc (4 * r₁ * r₂)) ⊔ cyc r) := galMono le_sup_left ms₂
  have adj : ∀ u ∈ ({y, w₀, w₁} : Set Qb), s₂ u = u := fun u hu =>
    apply_eq_self_of_mem_gal ms₂ ((le_sup_right : _ ≤ ((N ⊔ cyc (4 * r₁ * r₂)) ⊔ cyc r) ⊔ IntermediateField.adjoin ℚ {y, w₀, w₁})
      (IntermediateField.subset_adjoin ℚ _ hu))
  have hN₁ : N ≤ (N ⊔ cyc (4 * r₁ * r₂)) ⊔ cyc r := le_sup_left.trans le_sup_left
  have hCy : cyc (4 * r₁ * r₂) ≤ (N ⊔ cyc (4 * r₁ * r₂)) ⊔ cyc r := le_sup_right.trans le_sup_left
  have hCr : cyc r ≤ (N ⊔ cyc (4 * r₁ * r₂)) ⊔ cyc r := le_sup_right
  have fs₁ : ∀ c : Qb, c ^ r₁ = 1 → s c = c := fun c hc => apply_eq_self_of_mem_gal ms (hCy (cycMem (by
    rw [show 4 * r₁ * r₂ = r₁ * (4 * r₂) by ring, pow_mul, hc, one_pow])))
  have fs₂ : ∀ c : Qb, c ^ r₂ = 1 → s c = c := fun c hc => apply_eq_self_of_mem_gal ms (hCy (cycMem (by
    rw [show 4 * r₁ * r₂ = r₂ * (4 * r₁) by ring, pow_mul, hc, one_pow])))
  have fsr : ∀ c : Qb, c ^ r = 1 → s c = c := fun c hc => apply_eq_self_of_mem_gal ms (hCr (cycMem hc))
  have f2r : ∀ c : Qb, c ^ r = 1 → s₂ c = c := fun c hc => apply_eq_self_of_mem_gal ms₂' (hCr (cycMem hc))
  obtain ⟨K₁, k₁⟩ := condAux (N'' := N' ⊔ IntermediateField.adjoin ℚ {y, w₀, w₁}) h₁ hQ0 le_sup_left fs₁ c₁
  obtain ⟨K₂, k₂⟩ := condAux (N'' := N' ⊔ IntermediateField.adjoin ℚ {y, w₀, w₁}) h₂ hQ0 le_sup_left fs₂ c₂
  have hcop : Nat.Coprime r (r₁ ^ K₁ * r₂ ^ K₂) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes hr h₁).2 (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hr h₂).2 (by omega)))
  have mA : ∀ u ∈ ({y, w₀, w₁} : Set Qb), u ∈ (N' ⊔ IntermediateField.adjoin ℚ {y, w₀, w₁} : Fld) := fun u hu =>
    (le_sup_right : _ ≤ N' ⊔ IntermediateField.adjoin ℚ {y, w₀, w₁}) (IntermediateField.subset_adjoin ℚ _ hu)
  refine ⟨r, s₂ * s ^ (r₁ ^ K₁ * r₂ ^ K₂), N' ⊔ IntermediateField.adjoin ℚ {y, w₀, w₁}, y, ![w₀, w₁], hr, by omega,
    galMono (sup_le hN₁ hCr) (mul_mem ms₂' (pow_mem ms _)), IntermediateField.finiteDimensional_sup _ _,
    k₁ _, by rw [mul_comm (r₁ ^ K₁)]; exact k₂ _, hy, ?_, mA y (by simp), Fin.forall_fin_two.2 ⟨⟨hw₀, ?_, mA w₀ (by simp)⟩,
      ⟨hw₁, ?_, mA w₁ (by simp)⟩⟩⟩
  · rw [AlgEquiv.mul_apply, fixPow ys, adj y (by simp)]
  · exact moved hcop hr.pos hw₀ (apply_eq_self_of_mem_gal ms (hN₁ (hx 0).1)) (hx 0).2.1 fsr v₀ f2r (adj w₀ (by simp))
  · exact moved hcop hr.pos hw₁ (apply_eq_self_of_mem_gal ms (hN₁ (hx 1).1)) (hx 1).2.1 fsr v₁ f2r (adj w₁ (by simp))
end ModularityOverCMFields.Z
end
end
