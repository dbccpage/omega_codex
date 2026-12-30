import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterFamily.PowerUnit

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
open IsLocalRing PeriodModule PeriodModule.UnitValueMap PeriodModule.ExpSeriesCongruence
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
open ArtinAllFieldsProofs.CrystallinePath (H0 K0 IsChi IsUnr)
open scoped Classical
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineUnitCharacters
variable {p : ℕ} [Fact p.Prime]

theorem p_odd (C : ArtinAllFields.EF.Const p) : p ≠ 2 := by
  exact C.B.odd

theorem cyc_val (E : PadicCoeffField p) (g : Γ p) : unitValue (DiagonalSubsetCharacters.integralCyclotomicCharacter E g) = (PadicHodge.epsL g : Qp p) := rfl

theorem cyc_crys (E : PadicCoeffField p) {H : Subgroup (Γ p)} {f : ℕ} (hop : IsOpen (H : Set (Γ p))) (hf : PeriodModule.RDx H f) :
    Classicality.IsCrystallineCharacter H f (DiagonalSubsetCharacters.integralCyclotomicCharacter E) ((p : Qp p) ^ f)⁻¹ (fun _ => -1) :=
  ⟨CrystallineDataRestriction.isContinuousRep_cyclotomic hop, CyclotomicCharacterFrobenius.cyc_chr (PhiModuleTheory.T.deRhamBasis_laws p) E H f hop (PeriodModule.cycF_holds₂ p H f hop hf).2⟩

theorem dvd_of_norm {E : PadicCoeffField p} {a : LocalLiftingRing.OE E} {k : ℕ} (h : ‖(a : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ k) :
    (p : LocalLiftingRing.OE E) ^ k ∣ a := by
  have hp0 : (p : Qp p) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hm : (a : Qp p) / (p : Qp p) ^ k ∈ E := div_mem a.2.1 (pow_mem (natCast_mem E p) k)
  have hn : ‖(a : Qp p) / (p : Qp p) ^ k‖ ≤ 1 := by
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ h (by positivity)
  refine ⟨⟨_, hm, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 hn⟩, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast]
  field_simp

variable (χ : Γ p → (Qp p)ˣ)

def oo (E : PadicCoeffField p) (γ : Γ p) : LocalLiftingRing.OE E :=
  ⟨unitValue (integralUnitCharacter₂ E χ γ), ((integralUnitCharacter₂ E χ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E).2.1, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 ((integralUnitCharacter₂ E χ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E).2.2⟩ ^ (p ^ 2 - 1)

theorem coe_oo_eq_uval_pow (E : PadicCoeffField p) (γ : Γ p) : (oo χ E γ : Qp p) = unitValue (integralUnitCharacter₂ E χ γ) ^ (p ^ 2 - 1) := by
  rw [oo, SubmonoidClass.coe_pow]

variable {χ} (hχ : IsChi χ) {E : PadicCoeffField p} (hE : K0 p ≤ E) {H : Subgroup (Γ p)} (hle : H ≤ H0 p)
  (hop : IsOpen (H : Set (Γ p)))
include hχ hE hle hop

theorem chi_val {γ : Γ p} (h : γ ∈ H) : unitValue (integralUnitCharacter₂ E χ γ) = χ γ :=
  val_integralUnitCharacter (PeriodModule.CrystallineDataRestriction.isRepL_res hχ.crys.1 hle hop) (fun g hg => hE (hχ.val g (hle hg))) h

theorem prime_dvd_characterValue_sub_one (C : ArtinAllFields.EF.Const p) {γ : Γ p} (h : γ ∈ H) : (p : LocalLiftingRing.OE E) ∣ oo χ E γ - 1 := by
  have := dvd_of_norm (a := oo χ E γ - 1) (k := 1) ?_
  · simpa using this
  rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, coe_oo_eq_uval_pow, chi_val hχ hE hle hop h, pow_one]
  exact k0_pow C (hχ.val γ (hle h)) (norm_character_eq_one₇ hχ.crys.1 (hle h))

theorem oo_map_mul {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) : oo χ E (a * b) = oo χ E a * oo χ E b := by
  refine Subtype.ext ?_
  rw [Subring.coe_mul, coe_oo_eq_uval_pow, coe_oo_eq_uval_pow, coe_oo_eq_uval_pow, chi_val hχ hE hle hop ha, chi_val hχ hE hle hop hb,
    chi_val hχ hE hle hop (H.mul_mem ha hb), character_map_mul_of_isRep₃ hχ.crys.1 (hle ha) (hle hb), mul_pow]

theorem exists_open_prime_pow_dvd_oo_sub_one (K : ℕ) : ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ ∀ γ ∈ V, γ ∈ H →
    (p : LocalLiftingRing.OE E) ^ K ∣ oo χ E γ - 1 := by
  have hr := PeriodModule.CrystallineDataRestriction.isRepL_res hχ.crys.1 hle hop
  obtain ⟨V, hV, hc⟩ := PeriodModule.LocalRepContinuity.exists_open_subgroup_norm_sub_one_le₂ hr K
  refine ⟨V, hV, fun γ hγ h => dvd_of_norm ?_⟩
  rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, coe_oo_eq_uval_pow, chi_val hχ hE hle hop h, ← geom_sum_mul, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    fun i _ => by rw [norm_pow, norm_character_eq_one₇ hr h, one_pow])).trans ?_
  simpa [dg1, dgL, Matrix.sub_apply] using hc γ hγ h 0 0

omit hχ hE hle hop

theorem eta_one (C : ArtinAllFields.EF.Const p) (hχ : IsChi χ) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (hE : K0 p ≤ E)
    (k : Fld) (P : Ideal Zb) (j : Qb →+* Qp p) (hI : PadicHodge.Ind j P) (hk : FiniteDimensional ℚ k)
    (hle : localGaloisComap j k P ≤ H0 p) {f : ℕ} (hf : PeriodModule.RDx (localGaloisComap j k P) f) (ϖ : LocalLiftingRing.OE E) (hϖ : PeriodModule.IsIntegerUniformiser ϖ)
    (hε : ∀ γ ∈ localGaloisComap j k P, ‖(PadicHodge.epsL γ : Qp p) - 1‖ ≤ ‖(p : Qp p)‖) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wS : A.R)
    (hw : algebraMap (LocalLiftingRing.OE E) A.R ϖ ∣ wS) (a : ℤ) (b : ℕ) (Z : A.R)
    (hZ : algebraMap (LocalLiftingRing.OE E) A.R ϖ ∣ Z - 1) :
    ∃ η : G → A.Rˣ, (∀ g ∈ loc k P, ∀ g' ∈ loc k P, η (g * g') = η g * η g') ∧
      (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N →
        ((η h : A.Rˣ) : A.R) - 1 ∈ maximalIdeal A.R ^ K) ∧
      (∀ h ∈ loc k P, ((η h : A.Rˣ) : A.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ 1}) ∧
      (∀ (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p), DerAt d D → D wS = 0 →
        (∀ h ∈ loc k P ⊓ Ine P, D ((η h : A.Rˣ) : A.R) = 0) ∧
        ((∀ h ∈ loc k P, D ((η h : A.Rˣ) : A.R) = 0) → D Z = 0)) ∧
      ∀ (E' : PadicCoeffField p) (x : A.R →+* PadicHodge.OE E') (w : ℕ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
        p ^ 2 - 1 ∣ w → ((x wS : PadicHodge.OE E') : Qp p) = w →
        ∃ u : Γ p → (PadicHodge.OE E')ˣ, IsUnramifiedCharWithValue₂ (localGaloisComap j k P) f u ((x Z : PadicHodge.OE E') : Qp p) ∧ ∀ γ ∈ localGaloisComap j k P,
          ((x ((η (res j γ) : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) =
            (PadicHodge.epsL γ : Qp p) ^ a * (χ γ : Qp p) ^ (w * b) * unitValue (u γ) := by
  have hH : IsOpen (localGaloisComap j k P : Set (Γ p)) := ((PadicHodge.trans p).op P j k hI hk).1
  have hϖp : ϖ ∣ (p : LocalLiftingRing.OE E) := hϖ.2 _ LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  have hq : algebraMap (LocalLiftingRing.OE E) A.R ϖ ∈ maximalIdeal A.R := A.lam ϖ hϖ.1
  have hcyc := (PeriodModule.crystalline_character_laws p).zpow E (localGaloisComap j k P) f _ _ _ a (cyc_crys E hH hf)
  have hn : ∀ γ ∈ localGaloisComap j k P, ‖unitValue ((DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ a) γ) - 1‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ 1 := by
    intro γ hγ
    have hv : unitValue ((DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ a) γ) = (PadicHodge.epsL γ : Qp p) ^ a := by
      rw [Pi.pow_apply, ← cyc_val E γ]
      exact (congrArg Units.val (map_zpow (Units.map (PadicHodge.OE E).val.toRingHom.toMonoidHom) (DiagonalSubsetCharacters.integralCyclotomicCharacter E γ) a)).trans
        (Units.val_zpow_eq_zpow_val _ _)
    have pϖ : ‖(p : Qp p)‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ 1 := by
      obtain ⟨c, hc⟩ := hϖp
      have := congrArg (fun y : LocalLiftingRing.OE E => (y : Qp p)) hc
      simp only [Subring.coe_mul, SubringClass.coe_natCast] at this
      rw [this, norm_mul, pow_one]; exact mul_le_of_le_one_right (norm_nonneg _) (AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 c.2.2)
    refine le_trans ?_ pϖ
    have e1 : ‖(PadicHodge.epsL γ : Qp p)‖ = 1 := by
      rw [← cyc_val E γ]; exact norm_uval_eq_one _
    have nat : ∀ m : ℕ, ‖(PadicHodge.epsL γ : Qp p) ^ m - 1‖ ≤ ‖(p : Qp p)‖ := fun m => by
      rw [← geom_sum_mul, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hε γ hγ)
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
        rw [norm_pow, e1, one_pow]
    rw [hv]
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
    · simpa using nat m
    · rw [zpow_neg, zpow_natCast,
        show ((PadicHodge.epsL γ : Qp p) ^ m)⁻¹ - 1 = -(((PadicHodge.epsL γ : Qp p) ^ m)⁻¹ * ((PadicHodge.epsL γ : Qp p) ^ m - 1)) by
          field_simp [pow_ne_zero m (Units.ne_zero (PadicHodge.epsL γ))]; ring,
        norm_neg, norm_mul, norm_inv, norm_pow, e1, one_pow, inv_one, one_mul]
      exact nat m
  obtain ⟨η0, em, ec, es, ed, ep⟩ := PeriodModule.etaAllM p E A k P j f 0 1 0 ϖ (DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ a) Fin.elim0 Fin.elim0 Z
    hI hk hf le_rfl hϖ hcyc.1 (fun l => l.elim0) hn (fun l => l.elim0) (fun l => l.elim0)
    (Ideal.mem_span_singleton.2 (by rw [pow_one]; exact hZ))
  obtain ⟨s, hs⟩ := hw
  have hu : IsUnit ((p : A.R) ^ 2 - 1) := by
    have : IsUnit (1 - (p : A.R) ^ 2) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((IsLocalRing.mem_maximalIdeal _).1 (Ideal.pow_mem_of_mem _ (p_mem_maximalIdeal₂ A) 2 (by norm_num)))
    simpa using this.neg
  obtain ⟨c, hc⟩ : ∃ c : A.R, ((p : A.R) ^ 2 - 1) * c = 1 := ⟨_, hu.mul_val_inv⟩
  let σ' : A.R := s * c
  have hσ : ((p : A.R) ^ 2 - 1) * (algebraMap (LocalLiftingRing.OE E) A.R ϖ * σ') = wS := by
    rw [hs]; linear_combination (algebraMap (LocalLiftingRing.OE E) A.R ϖ * s) * hc
  let X : G → A.Rˣ := fun g => xU (PeriodModule.adic_exponential p) A hq σ' (oo χ E (LocalCharacterFamily.resPreimage₂ j g))
  refine ⟨fun g => η0 g * X g ^ b, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg g' hg'
    have hX : X (g * g') = X g * X g' := by
      simp only [X]
      rw [LocalCharacterFamily.localGaloisInverse_mul hI hg hg', oo_map_mul hχ hE hle hH (LocalCharacterFamily.localLift_spec hI hg).2 (LocalCharacterFamily.localLift_spec hI hg').2,
        powerUnit_mul _ A hq σ' (prime_dvd_characterValue_sub_one hχ hE hle hH C (LocalCharacterFamily.localLift_spec hI hg).2) (prime_dvd_characterValue_sub_one hχ hE hle hH C (LocalCharacterFamily.localLift_spec hI hg').2)]
    beta_reduce
    rw [em g hg g' hg', hX, mul_pow]; exact mul_mul_mul_comm _ _ _ _
  · intro K
    obtain ⟨N1, hN1, h1⟩ := ec K
    obtain ⟨V, hV, hd⟩ := exists_open_prime_pow_dvd_oo_sub_one hχ hE hle hH (K + 2)
    obtain ⟨N2, -, hN2, hle2⟩ := ((PadicHodge.trans p).op P j k hI hk).2.2 V hV
    have := hN1
    have := hN2
    refine ⟨N1 ⊔ N2, inferInstance, fun g hg hgN => ?_⟩
    have a1 := h1 g hg (IntermediateField.fixingSubgroup_le le_sup_left hgN)
    obtain ⟨e1, e2⟩ := LocalCharacterFamily.localLift_spec hI hg
    have hk' : LocalCharacterFamily.resPreimage₂ j g ∈ localGaloisComap j N2 P := by
      show res j (LocalCharacterFamily.resPreimage₂ j g) ∈ loc N2 P
      rw [e1]; exact Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, IntermediateField.fixingSubgroup_le le_sup_right hgN⟩
    have a2 : ((X g ^ b : A.Rˣ) : A.R) - 1 ∈ maximalIdeal A.R ^ K := by
      rw [Units.val_pow_eq_pow_val]
      exact Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one _ b) (powerUnit_sub_one_mem_maximalIdeal_pow _ A hq σ' (hd _ (hle2 hk') e2))
    have e : ((η0 g * X g ^ b : A.Rˣ) : A.R) - 1 =
        (((η0 g : A.Rˣ) : A.R) - 1) * ((X g ^ b : A.Rˣ) : A.R) + (((X g ^ b : A.Rˣ) : A.R) - 1) := by
      rw [Units.val_mul]; ring
    beta_reduce
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ a1) a2
  · intro g hg
    have a2 : algebraMap (LocalLiftingRing.OE E) A.R ϖ ∣ ((X g ^ b : A.Rˣ) : A.R) - 1 := by
      rw [Units.val_pow_eq_pow_val]
      exact ((dvd_mul_right _ _).trans (dvd_powerUnit_sub_one _ A hq σ' _)).trans (sub_one_dvd_pow_sub_one _ b)
    have e : ((η0 g * X g ^ b : A.Rˣ) : A.R) - 1 =
        (((η0 g : A.Rˣ) : A.R) - 1) * ((X g ^ b : A.Rˣ) : A.R) + (((X g ^ b : A.Rˣ) : A.R) - 1) := by
      rw [Units.val_mul]; ring
    beta_reduce
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ (es g hg)) (Ideal.mem_span_singleton.2 (by rw [pow_one]; exact a2))
  · intro d D hD hw0
    have hσ0 : D (algebraMap (LocalLiftingRing.OE E) A.R ϖ * σ') = 0 := by
      have e : algebraMap (LocalLiftingRing.OE E) A.R ((p : LocalLiftingRing.OE E) ^ 2 - 1) * (algebraMap (LocalLiftingRing.OE E) A.R ϖ * σ') = wS := by
        rw [map_sub, map_pow, map_natCast, map_one]; exact hσ
      rw [← Algebra.smul_def] at e
      have h2 := congrArg D e
      rw [D.map_smul, hw0, Subring.smul_def, smul_eq_mul] at h2
      refine (mul_eq_zero.1 h2).resolve_left ?_
      have hne : (p : Qp p) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 fun h0 => by
        have := congrArg (fun y => ‖y‖) h0
        simp only [norm_pow, norm_one] at this
        exact absurd this (pow_lt_one₀ (norm_nonneg _) DefiniteUnitaryGroup.norm_prime_lt_one₇ (by norm_num : (2 : ℕ) ≠ 0)).ne
      simpa using hne
    have hX0 : ∀ g, D ((X g ^ b : A.Rˣ) : A.R) = 0 := by
      intro g
      rw [Units.val_pow_eq_pow_val]
      rcases b with _ | n
      · rw [pow_zero]; exact ExponentialUnitDerivation.der_one hD
      · rw [der_pow A hD, derivation_powerUnit_eq_zero _ A hq σ' _ d D hD hσ0, mul_zero]
    obtain ⟨di, dz⟩ := ed d D hD (fun l => l.elim0)
    have hmul : ∀ g, D ((η0 g * X g ^ b : A.Rˣ) : A.R) = (d ((X g ^ b : A.Rˣ) : A.R) : Qp p) * D ((η0 g : A.Rˣ) : A.R) := by
      intro g; rw [Units.val_mul, hD, hX0, mul_zero, zero_add]
    refine ⟨fun g hg => ?_, fun hall => dz fun g hg => ?_⟩
    · rw [hmul, di g hg, mul_zero]
    · have := hall g hg
      rw [hmul] at this
      refine (mul_eq_zero.1 this).resolve_left fun h0 => ?_
      have hu2 := (Units.isUnit (X g ^ b)).map d
      exact not_isUnit_zero (by rwa [show d _ = 0 from Subtype.ext h0] at hu2)
  · intro E' x w hEE' hfd hx hdiv hxw
    obtain ⟨t, rfl⟩ := hdiv
    obtain ⟨u, hu1, hu2⟩ := ep E' x Fin.elim0 hEE' hfd hx (fun l => l.elim0)
    refine ⟨u, hu1, fun γ hγ => ?_⟩
    have hv : unitValue ((DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ a) γ) = (PadicHodge.epsL γ : Qp p) ^ a := by
      rw [Pi.pow_apply, ← cyc_val E γ]
      exact (congrArg Units.val (map_zpow (Units.map (PadicHodge.OE E).val.toRingHom.toMonoidHom) (DiagonalSubsetCharacters.integralCyclotomicCharacter E γ) a)).trans
        (Units.val_zpow_eq_zpow_val _ _)
    have hσt : ((x (algebraMap (LocalLiftingRing.OE E) A.R ϖ * σ') : PadicHodge.OE E') : Qp p) = ((t : ℤ) : Qp p) := by
      have e := congrArg (fun y => ((x y : PadicHodge.OE E') : Qp p)) hσ
      simp only [map_mul, map_sub, map_pow, map_natCast, map_one] at e ⊢
      rw [hxw] at e
      push_cast at e ⊢
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)] at e
      push_cast at e
      have hne : (p : Qp p) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 fun h0 => by
        have := congrArg (fun y => ‖y‖) h0
        simp only [norm_pow, norm_one] at this
        exact absurd this (pow_lt_one₀ (norm_nonneg _) DefiniteUnitaryGroup.norm_prime_lt_one₇ (by norm_num : (2 : ℕ) ≠ 0)).ne
      exact mul_left_cancel₀ hne e
    have hX : ((x ((X (res j γ) : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) = (χ γ : Qp p) ^ ((p ^ 2 - 1) * t) := by
      simp only [X, LocalCharacterFamily.localGaloisInverse_res]
      rw [powerUnit_at_point_eq_zpow _ A hq σ' (p_odd C) (prime_dvd_characterValue_sub_one hχ hE hle hH C hγ) x hx _ hσt, zpow_natCast, coe_oo_eq_uval_pow,
        chi_val hχ hE hle hH hγ, pow_mul]
    have e2 := hu2 γ hγ
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at e2
    beta_reduce
    rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hX, e2,
      ← pow_mul]
    change unitValue ((DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ a) γ) * unitValue (u γ) * _ = _
    rw [hv]; ring

end ArtinAllFieldsProofs.CrystallineUnitCharacters
