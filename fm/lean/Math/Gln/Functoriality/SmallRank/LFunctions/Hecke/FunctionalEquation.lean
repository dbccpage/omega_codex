import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.H
variable {k : Fld} [NumberField k] {ω : IdeleGroup₄ k →* ℂˣ}
def ec (v : Pl k) : IdeleGroup₄ k →* (ptV k v).Kˣ := evI v
lemma component_principal_eq_localUnit (v : Pl k) (u : kˣ) : ec v (principalIdele₄ k u) = lu v u := Units.ext rfl
lemma order_component_eventually_eq_zero (a : IdeleGroup₄ k) : ∀ᶠ v in cofinite, od (ec v a) = 0 :=
  (FiniteAdeleRing.isUnit_iff.1 a.2.isUnit).2.mono fun _ h => completion_ord_eq_iff.2 h
def dv (a : IdeleGroup₄ k) : Pl k →₀ ℤ := Finsupp.ofSupportFinite (fun v => od (ec v a)) (eventually_cofinite.1 (order_component_eventually_eq_zero a))
lemma ideleDivisor_apply₂ (a : IdeleGroup₄ k) (v) : dv a v = od (ec v a) := rfl
lemma ideleDivisor_mul₃ (a b : IdeleGroup₄ k) : dv (a * b) = dv a + dv b := Finsupp.ext fun v => by
  simp only [ideleDivisor_apply₂, map_mul, completion_ord_mul, Finsupp.add_apply]
lemma ideleDivisor_surjective (e : Pl k →₀ ℤ) : ∃ a, dv a = e := by
  choose b hb using fun v => ex_val (ptV k v) (-e v)
  obtain ⟨y, hy⟩ := exists_unit (E := k) (fun v => (b v : (ptV k v).K)) (fun v => (b v).ne_zero)
    (e.support.eventually_cofinite_notMem.mono fun v hv => (hb v).trans (by rw [Finsupp.notMem_support_iff.1 hv]; rfl))
  exact ⟨(1, y), Finsupp.ext fun v => completion_ord_eq_iff.2 ((congrArg (fun t : (ptV k v).K => Valued.v t) (hy v)).trans (hb v))⟩
lemma mem_unitIdeles_iff_order_eq_zero {a : IdeleGroup₄ k} : a ∈ IdelesUnitOutside₂ ∅ ↔ ∀ v, od (ec v a) = 0 := by
  simp only [mem_idelesUnitOutside₂, Set.mem_empty_iff_false, not_false_iff, forall_true_left]
  exact forall_congr' fun v => (completion_ord_eq_iff (a := ec v a) (n := 0)).symm
lemma ideleDivisor_eq_iff_inv_mul_mem_unitIdeles {a b : IdeleGroup₄ k} : dv a = dv b ↔ a⁻¹ * b ∈ IdelesUnitOutside₂ ∅ := by
  rw [mem_unitIdeles_iff_order_eq_zero, Finsupp.ext_iff]
  refine forall_congr' fun v => ?_
  rw [map_mul, completion_ord_mul, map_inv, ← zpow_neg_one, completion_ord_zpow, ideleDivisor_apply₂, ideleDivisor_apply₂]; omega
lemma mem_integerUnitsSubgroup_iff {u : kˣ} : u ∈ IntegerUnitsSubgroup k ↔ principalIdele₄ k u ∈ IdelesUnitOutside₂ ∅ := by
  rw [mem_unitIdeles_iff_order_eq_zero]
  simp only [component_principal_eq_localUnit, completion_ord_eq_iff, coe_localUnit_eq_toCompletion]
  refine ⟨fun ⟨e, he⟩ v => ?_, fun h => ?_⟩
  · subst he
    have h1 := valuation_toCompletion_integer_le_one v e
    have h2 := valuation_toCompletion_integer_le_one v (e⁻¹ : (𝓞 k)ˣ)
    refine le_antisymm h1 (not_lt.1 fun l => ?_)
    have := mul_lt_one_of_lt_of_le l h2
    erw [← map_mul, ← map_mul, ← map_mul (algebraMap (𝓞 k) k)] at this
    simp at this
  · obtain ⟨a, ha⟩ := int_of fun v => (h v).le
    obtain ⟨b, hb⟩ := int_of (q := (u : k)⁻¹) fun v => by rw [map_inv₀, map_inv₀, h v]; simp
    have : a * b = 1 := RingOfIntegers.ext (by
      rw [RingOfIntegers.coe_eq_algebraMap, map_mul]; simp only [← RingOfIntegers.coe_eq_algebraMap]; rw [ha, hb]; simp)
    exact ⟨Units.mkOfMulEqOne a b this, Units.ext ha⟩
def ZZ (k : Fld) [NumberField k] : Subgroup (IdeleGroup₄ k) := IdelesUnitOutside₂ ∅ ⊔ (principalIdele₄ k).range
instance : (ZZ k).FiniteIndex :=
  (openSub k (ZZ k) (Subgroup.isOpen_mono le_sup_left (isOpen_idelesUnitOutside _))).2.2.1 le_sup_right
lemma principalIdele_mem_principalTimesUnitIdeles (u : kˣ) : principalIdele₄ k u ∈ ZZ k := Subgroup.mem_sup_right ⟨_, rfl⟩
lemma mem_principalTimesUnitIdeles_of_mem_unitIdeles {a : IdeleGroup₄ k} (h : a ∈ IdelesUnitOutside₂ ∅) : a ∈ ZZ k := Subgroup.mem_sup_left h
lemma cls_bij {I : Type} (a : I → IdeleGroup₄ k) (h : Function.Bijective fun i => (a i : IdeleGroup₄ k ⧸ ZZ k)) :
    Function.Bijective fun p : I × (kˣ ⧸ IntegerUnitsSubgroup k) => dv (a p.1 * principalIdele₄ k p.2.out) := by
  refine ⟨fun ⟨i, q⟩ ⟨j, r⟩ e => ?_, fun e => ?_⟩
  · rw [ideleDivisor_eq_iff_inv_mul_mem_unitIdeles] at e
    obtain rfl : i = j := h.1 (by
      have := QuotientGroup.eq.2 (mem_principalTimesUnitIdeles_of_mem_unitIdeles e)
      rwa [QuotientGroup.mk_mul_of_mem _ (principalIdele_mem_principalTimesUnitIdeles _),
        QuotientGroup.mk_mul_of_mem _ (principalIdele_mem_principalTimesUnitIdeles _)] at this)
    have : q = r := by
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r]
      refine QuotientGroup.eq.2 (mem_integerUnitsSubgroup_iff.2 ?_)
      rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul] at e
    rw [this]
  · obtain ⟨b, rfl⟩ := ideleDivisor_surjective e
    obtain ⟨i, hi⟩ := h.2 b
    obtain ⟨u, hu, _, ⟨x, rfl⟩, e⟩ := Subgroup.mem_sup.1 (QuotientGroup.eq.1 hi)
    obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul (IntegerUnitsSubgroup k) x
    refine ⟨(i, x), ideleDivisor_eq_iff_inv_mul_mem_unitIdeles.2 ?_⟩
    have := mul_mem hu (inv_mem (mem_integerUnitsSubgroup_iff.1 t.2))
    convert this using 1
    rw [ht, mul_inv_rev, mul_assoc, ← e, map_mul, mul_inv_rev, mul_assoc, mul_comm u, inv_mul_cancel_left, mul_comm]
def lg (a : IdeleGroup₄ k) : ℝ := (dv a).sum fun v n => n * Real.log (ptV k v).q
def ab (a : IdeleGroup₄ k) (s : ℂ) : ℂ := Complex.exp (-lg a * s)
lemma ab_ne (a : IdeleGroup₄ k) (s) : ab a s ≠ 0 := Complex.exp_ne_zero _
lemma ideleLog_mul₂ (a b : IdeleGroup₄ k) : lg (a * b) = lg a + lg b := by
  rw [lg, ideleDivisor_mul₃, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]; rfl
lemma ideleLog_div₂ (a b : IdeleGroup₄ k) : lg (a / b) = lg a - lg b := by
  rw [eq_sub_iff_add_eq, ← ideleLog_mul₂, div_mul_cancel]
lemma ab_has (a : IdeleGroup₄ k) (s : ℂ) : HasProd (fun v => ((ptV k v).q : ℂ) ^ (-(od (ec v a) : ℂ) * s)) (ab a s) := by
  refine (?_ : _ = ab a s) ▸ hasProd_prod_of_ne_finset_one (s := (dv a).support) fun v hv => ?_
  · symm; rw [ab, lg, Finsupp.sum]; push_cast
    rw [← Finset.sum_neg_distrib, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Complex.cpow_def_of_ne_zero (q_ne _), ideleDivisor_apply₂]; congr 1; ring
  · rw [← ideleDivisor_apply₂, Finsupp.notMem_support_iff.1 hv]; simp
lemma ideleAbsPow_principalIdele (u : kˣ) (s : ℂ) : ab (principalIdele₄ k u) s = ((|(Algebra.norm ℚ (u : k) : ℚ)| : ℝ) : ℂ) ^ (-s) := by
  have h := prod_formula u (dv (principalIdele₄ k u)).support fun v hv => Finsupp.notMem_support_iff.1 hv
  rw [Rat.cast_abs] at h
  have p : (0 : ℝ) < |((Algebra.norm ℚ (u : k) : ℚ) : ℝ)| := by
    rw [← h]; exact Finset.prod_pos fun v _ => zpow_pos (q_pos _) _
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast p.ne'), ← Complex.ofReal_log p.le, ← h,
    Real.log_prod fun v _ => zpow_ne_zero _ (q_pos _).ne', ab, lg]
  simp only [Real.log_zpow, neg_mul, mul_neg]; rfl
def lc (ω : IdeleGroup₄ k →* ℂˣ) (v : Pl k) : (ptV k v).Kˣ →* ℂˣ := ω.comp (atI v)
lemma lc_inv (v : Pl k) : lc ω⁻¹ v = (lc ω v)⁻¹ := rfl
def wf (ω : IdeleGroup₄ k →* ℂˣ) (a : IdeleGroup₄ k) : ℂ := ω (1, a.2)
lemma wf_mul (a b : IdeleGroup₄ k) : wf ω (a * b) = wf ω a * wf ω b := by
  rw [wf, wf, wf, ← Units.val_mul, ← map_mul]; simp
lemma wf_ne (a : IdeleGroup₄ k) : wf ω a ≠ 0 := Units.ne_zero _
lemma wf_inv (a : IdeleGroup₄ k) : wf ω⁻¹ a = (wf ω a)⁻¹ := by simp [wf]
lemma isOpenKernelHeckeCharacter_inv₂ (h : IsOpenKernelHeckeCharacter₃ ω) : IsOpenKernelHeckeCharacter₃ ω⁻¹ := ⟨by convert h.1 using 2; ext; simp, by simp [h.2]⟩
lemma odd_inv : odd ω⁻¹ = odd ω := by simp [odd]
variable (h : IsOpenKernelHeckeCharacter₃ ω)
include h
lemma continuous_of_isOpenKernelHeckeCharacter : Continuous ω := continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr (by
  filter_upwards [h.1.mem_nhds (one_mem _)] with a ha using ha.symm))
lemma lc_cont (v) : Continuous (lc ω v) := (continuous_of_isOpenKernelHeckeCharacter h).comp (B.continuous_localIdele₄ v)
lemma wf_has (a : IdeleGroup₄ k) : HasProd (fun v => (lc ω v (ec v a) : ℂ)) (wf ω a) :=
  ((Units.continuous_val.comp (continuous_of_isOpenKernelHeckeCharacter h)).tendsto _).comp (tends_prod a) |>.congr fun S => by
    simp only [Function.comp, map_prod, Units.coe_prod]; rfl
lemma unr_iff {v} : cond (ptV k v) (lc ω v) = 0 ↔ UnrAt ω v := cond_zero (lc_cont h v)
lemma unr_ae : ∀ᶠ v in cofinite, cond (ptV k v) (lc ω v) = 0 := by
  obtain ⟨S, hS⟩ := (openSub k _ h.1).2.1
  refine S.eventually_cofinite_notMem.mono fun v hv => (unr_iff h).2 fun u hu => hS _ (isLocalIdeleAtFinitePlace_localIdele v u).1 (fun w => ?_)
    fun w hw => (isLocalIdeleAtFinitePlace_localIdele v u).ne (by rintro rfl; exact hv hw)
  by_cases e : w = v
  · rwa [e, (isLocalIdeleAtFinitePlace_localIdele v u).self]
  · rw [(isLocalIdeleAtFinitePlace_localIdele v u).ne e]; exact one_mem _
lemma heckeCharacter_at_real_place_eq_sign (w) (b : ℝˣ) : (ω (atR w b) : ℂ) = if w ∈ odd ω then (SignType.sign (b : ℝ) : ℂ) else 1 := by
  have pos : ∀ b : ℝˣ, 0 < (b : ℝ) → ω (atR w b) = 1 := fun b hb => (openSub k _ h.1).1 ⟨rfl, fun v => by
    change 0 < ((Pi.mulSingle (M := fun _ => ℝˣ) w b v : ℝˣ) : ℝ)
    by_cases e : v = w
    · simpa [e]
    · simp [e]⟩
  rcases b.ne_zero.lt_or_gt with l | l
  · have e : ω (atR w b) = ω (atR w (-1)) := by
      rw [show b = -1 * -b by simp, map_mul, map_mul, pos (-b) (by simpa), mul_one]
    have e2 : (ω (atR w (-1)) : ℂ) * ω (atR w (-1)) = 1 := by rw [← Units.val_mul, ← map_mul, ← map_mul]; simp
    rw [e, sign_neg l]
    simp only [odd, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with c
    · simpa using (mul_self_eq_one_iff.1 e2).resolve_left fun e => c (Units.ext e)
    · simpa using c
  · simp [pos b l, sign_pos l]
lemma heckeCharacter_eq_prod_sign_mul_finitePart₂ (a : IdeleGroup₄ k) : (ω a : ℂ) = (∏ w ∈ odd ω, (SignType.sign (a.1.1 w : ℝ) : ℂ)) * wf ω a := by
  have : ω ((1, a.1.2), 1) = 1 := (openSub k _ h.1).1 ⟨rfl, fun v => by simp⟩
  conv_lhs => rw [idele_eq_real_mul_complex_mul_finite₂ a, map_mul, map_mul, this, mul_one, map_prod, Units.val_mul, Units.coe_prod]
  simp only [heckeCharacter_at_real_place_eq_sign h, Finset.prod_ite_mem, Finset.univ_inter]; rfl
lemma finitePart_principalIdele_eq_sgn (u : kˣ) : wf ω (principalIdele₄ k u) = sgn (odd ω) (u : k) := by
  have e := heckeCharacter_eq_prod_sign_mul_finitePart₂ h (principalIdele₄ k u)
  have e' := heckeCharacter_eq_prod_sign_mul_finitePart₂ (isOpenKernelHeckeCharacter_inv₂ h) (principalIdele₄ k u)
  rw [h.2] at e
  have s : (∏ w ∈ odd ω, (SignType.sign ((principalIdele₄ k u).1.1 w : ℝ) : ℂ)) = sgn (odd ω) (u : k) := rfl
  have s2 : sgn (odd ω) (u : k) * sgn (odd ω) (u : k) = 1 := by
    rw [← s, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ => ?_
    rcases ((principalIdele₄ k u).1.1 w).ne_zero.lt_or_gt with l | l
    · simp [sign_neg l]
    · simp [sign_pos l]
  rw [s, Units.val_one] at e
  linear_combination -(sgn (odd ω) (u : k)) * e - wf ω (principalIdele₄ k u) * s2
lemma hc_le (v) : ‖hc ω v‖ ≤ 1 := by
  unfold hc; split_ifs
  · have := (openSub k _ h.1).2.2.1 (by rintro _ ⟨u, rfl⟩; exact h.2 u)
    have e := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (ω.ker.pow_index_mem (atI v (ex_pi v).choose))
    simp only [map_pow, Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at e
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) this.index_ne_zero).1 e).le
  · simp
end ClassFieldsTheory.H
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.H
section loc
variable {x : Pt} {χ : x.Kˣ →* ℂˣ}
lemma ind_mul (a : x.Kˣ) (m : ℤ) (y : x.K) : ind (x := x) m (a * y) = ind (m + od a) y := by
  simp only [ind, mul_le_iff (completion_valued_eq_exp_neg_ord₂ a), sub_neg_eq_add]
lemma phi_unit (hχ : Continuous χ) {u : x.Kˣ} (hu : od u = 0) (y : x.K) : phi χ (u * y) = (χ u : ℂ)⁻¹ * phi χ y := by
  unfold phi; split_ifs with h
  · rw [ind_mul, hu, (cond_zero hχ).1 h u hu]; simp
  · rw [sh_mul, hu, add_zero]
lemma phi_val (hχ : Continuous χ) {π : x.Kˣ} (hπ : od π = 1) (b : x.Kˣ) : phi χ b * χ b =
    if 0 ≤ od b then (if cond x χ = 0 then (χ π : ℂ) else 0) ^ (od b).toNat else 0 := by
  unfold phi
  by_cases h : cond x χ = 0
  · have e : Valued.v (b : x.K) ≤ exp 0 ↔ 0 ≤ od b := by rw [completion_valued_eq_exp_neg_ord₂, exp_le_exp, neg_nonpos]
    simp only [if_pos h, ind, e]
    split_ifs with l
    · rw [unr_eq ((cond_zero hχ).1 h) hπ b, one_mul, Units.val_zpow_eq_zpow_val, ← zpow_natCast, Int.toNat_of_nonneg l]
    · simp
  · have e : Valued.v (b : x.K) = exp 0 ↔ od b = 0 := (completion_ord_eq_iff (a := b) (n := 0)).symm
    simp only [if_neg h, sh, e, invCharacterExtendZero_coe]
    by_cases l : od b = 0
    · simp [l]
    · simp only [if_neg l, zero_mul]; split_ifs
      · rw [zero_pow (by omega)]
      · rfl
lemma phi_zero : phi χ 0 = if cond x χ = 0 then 1 else 0 := by
  unfold phi; split_ifs <;> simp [ind, sh]
end loc
variable {k : Fld} [NumberField k] {ω : IdeleGroup₄ k →* ℂˣ}
def fm (ω : IdeleGroup₄ k →* ℂˣ) (a : IdeleGroup₄ k) : LocalFunctionFamily₂ k := fun v y => phi (lc ω v) (ec v a * y)
def tl (ω : IdeleGroup₄ k →* ℂˣ) (v : Pl k) : ℂ := tate (ptV k v) (lc ω v) (ps v) (mu v)
def HasConductorOrder (ω : IdeleGroup₄ k →* ℂˣ) (γ : IdeleGroup₄ k) : Prop := ∀ v, od (ec v γ) = cond (ptV k v) (lc ω v) + nPsi (ptV k v) (ps v)
variable (h : IsOpenKernelHeckeCharacter₃ ω)
include h
lemma localTestFunction_isIntegerIndicator_ae (a : IdeleGroup₄ k) : IsIntegerIndicatorAlmostEverywhere (fm ω a) := ((unr_ae h).and (order_component_eventually_eq_zero a)).mono fun v e => by
  funext y
  simp only [fm, phi, if_pos e.1, ind_mul, e.2, add_zero]
lemma exists_level_localTestFunction (a : IdeleGroup₄ k) (v) : ∃ m, HasSupportAndPeriodLevel m (fm ω a v) := ⟨_, (hasSupportAndPeriodLevel_characterTestFunction (lc_cont h v)).scale _⟩
lemma ex_G : ∃ γ, HasConductorOrder ω γ := by
  obtain ⟨γ, e⟩ := ideleDivisor_surjective (k := k) (Finsupp.ofSupportFinite
    (fun v => (cond (ptV k v) (lc ω v) + nPsi (ptV k v) (ps v) : ℤ))
    (eventually_cofinite.1 (((unr_ae h).and (psi'.ae k)).mono fun v e => by simp [e.1, e.2])))
  exact ⟨γ, fun v => DFunLike.congr_fun e v⟩
lemma eventually_localConstant_eq_one_and_unramified : ∀ᶠ v in cofinite, tl ω v = 1 ∧ cond (ptV k v) (lc ω v) = 0 ∧ nPsi (ptV k v) (ps v) = 0 :=
  ((unr_ae h).and (psi'.ae k)).mono fun v e => ⟨by
    rw [tl, tate_unr (lc_cont h v) e.1 (γ := 1) (by rw [e.2]; simp [od]), e.2, ← vol, vol_one e.2]; simp, e⟩
lemma hasProd_localConstant_and_tprod_ne_zero : HasProd (tl ω) (∏' v, tl ω v) ∧ ∏' v, tl ω v ≠ 0 := by
  obtain ⟨T, hT⟩ := ex_fin (eventually_localConstant_eq_one_and_unramified h)
  have := hasProd_prod_of_ne_finset_one (L := .unconditional _) fun v hv => (hT v hv).1
  rw [this.tprod_eq]
  exact ⟨this, Finset.prod_ne_zero_iff.2 fun v _ => tateNe _ _ _ _ (psi_good _) inferInstance (lc_cont h v)⟩
lemma eps_ev {γ} (hγ : HasConductorOrder ω γ) : ∀ᶠ S : Finset (Pl k) in atTop, ∀ s,
    ∏ v ∈ S, heckeLocalEpsilon k ω s v = (∏' v, tl ω v) * ab γ s := by
  obtain ⟨T, hT⟩ := ex_fin (eventually_localConstant_eq_one_and_unramified h)
  have e : ∀ s v, heckeLocalEpsilon k ω s v = tl ω v * ((ptV k v).q : ℂ) ^ (-(od (ec v γ) : ℂ) * s) := fun s v => by
    rw [heckeLocalEpsilon, E.tate_mul_normQuasicharacter, hγ, ← Real.rpow_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_intCast,
      ← Complex.ofReal_neg, Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _), Int.cast_neg]; rfl
  filter_upwards [eventually_ge_atTop T] with S hS s
  refine (hasProd_prod_of_ne_finset_one (L := .unconditional _) fun v hv => ?_).unique
    (((hasProd_localConstant_and_tprod_ne_zero h).1.mul (ab_has γ s)).congr_fun (e s))
  have := hT v fun e => hv (hS e)
  rw [e, hγ, this.1, this.2.1, this.2.2]; simp
lemma localFunctionProduct_hat_localTestFunction {γ} (hγ : HasConductorOrder ω γ) (a : IdeleGroup₄ k) (y : k) : LocalFunctionProduct₂ (hat (fm ω a)) y =
    ab a (-1) * (ab γ 1 * wf ω⁻¹ γ * (∏' v, tl ω v) * LocalFunctionProduct₂ (fm ω⁻¹ (γ / a)) y) := by
  refine (hasProd_localFunctionProduct₂ (localTestFunction_isIntegerIndicator_ae h a).hat y).unique (((ab_has a (-1)).mul ((((ab_has γ 1).mul
    (wf_has (isOpenKernelHeckeCharacter_inv₂ h) γ)).mul (hasProd_localConstant_and_tprod_ne_zero h).1).mul (hasProd_localFunctionProduct₂ (localTestFunction_isIntegerIndicator_ae (isOpenKernelHeckeCharacter_inv₂ h) _) y))).congr_fun fun v => ?_)
  have e := int_mul (dx := mu v) (ec v a) fun z => phi (lc ω v) z * ps v (z * ((ec v a : (ptV k v).K)⁻¹ * al v y))
  simp only [mul_assoc, mul_left_comm (ec v a : (ptV k v).K), inv_mul_cancel_left₀ (ec v a).ne_zero] at e
  simp only [hat, fm]
  rw [e, phi_hat (psi_good _) (lc_cont h v) (hγ v), lc_inv, map_div, ← Complex.cpow_intCast, ← Complex.cpow_intCast]
  simp [tl, div_eq_mul_inv, mul_assoc]
lemma fourierTransform_localTestFunction_product {γ} (hγ : HasConductorOrder ω γ) (a : IdeleGroup₄ k) : ∃ N, Lev N (LocalFunctionProduct₂ (fm ω a)) ∧ FT N (LocalFunctionProduct₂ (fm ω a)) = fun y =>
    (Cst k * ab a (-1) * (ab γ 1 * wf ω⁻¹ γ * ∏' v, tl ω v)) * LocalFunctionProduct₂ (fm ω⁻¹ (γ / a)) y := by
  obtain ⟨N, h1, h2⟩ := fourierTransform_localFunctionProduct (localTestFunction_isIntegerIndicator_ae h a) (exists_level_localTestFunction h a)
  exact ⟨N, h1, h2.trans (funext fun y => by rw [localFunctionProduct_hat_localTestFunction h hγ]; ring)⟩
lemma localTestFunction_product_unit_mul (a : IdeleGroup₄ k) : ∀ e ∈ IntegerUnitsSubgroup k, ∀ y, LocalFunctionProduct₂ (fm ω a) (e * y) * sgn (odd ω) (e : k) = LocalFunctionProduct₂ (fm ω a) y := by
  intro e he y
  rw [← finitePart_principalIdele_eq_sgn h]
  refine ((hasProd_localFunctionProduct₂ (localTestFunction_isIntegerIndicator_ae h a) _).mul (wf_has h _)).unique ((hasProd_localFunctionProduct₂ (localTestFunction_isIntegerIndicator_ae h a) _).congr_fun fun v => ?_)
  simp only [fm]
  rw [map_mul, ← coe_localUnit_eq_toCompletion, mul_left_comm, ← component_principal_eq_localUnit, phi_unit (lc_cont h v) (mem_unitIdeles_iff_order_eq_zero.1 (mem_integerUnitsSubgroup_iff.1 he) v)]
  field_simp
lemma dirichletTerm_localTestFunction_eq_monomial (a : IdeleGroup₄ k) (s : ℂ) (q : kˣ ⧸ IntegerUnitsSubgroup k) : wf ω a * ab a s * SignedDirichletSeriesTerm (IntegerUnitsSubgroup k) (odd ω) (LocalFunctionProduct₂ (fm ω a)) s q =
    nonnegMonomial (eulerFactorTerm (hc ω) s) (dv (a * principalIdele₄ k q.out)) := by
  have e : wf ω a * ab a s * SignedDirichletSeriesTerm (IntegerUnitsSubgroup k) (odd ω) (LocalFunctionProduct₂ (fm ω a)) s q =
      LocalFunctionProduct₂ (fm ω a) (q.out : kˣ) * wf ω (a * principalIdele₄ k q.out) * ab (a * principalIdele₄ k q.out) s := by
    rw [SignedDirichletSeriesTerm, ← finitePart_principalIdele_eq_sgn h, ← ideleAbsPow_principalIdele, wf_mul]
    simp only [ab, ideleLog_mul₂]; push_cast
    rw [neg_add, add_mul, Complex.exp_add]; ring
  rw [e]
  refine (((hasProd_localFunctionProduct₂ (localTestFunction_isIntegerIndicator_ae h a) _).mul (wf_has h _)).mul (ab_has _ s)).unique
    ((hasProd_prod_of_ne_finset_one (f := fun v => if 0 ≤ dv (a * principalIdele₄ k q.out) v then
      eulerFactorTerm (hc ω) s v ^ (dv (a * principalIdele₄ k q.out) v).toNat else 0) fun v hv => by
        simp [Finsupp.notMem_support_iff.1 hv]).congr_fun fun v => ?_)
  simp only [fm]
  rw [← coe_localUnit_eq_toCompletion, ← component_principal_eq_localUnit, ← Units.val_mul, ← map_mul, phi_val (lc_cont h v) (ex_pi v).choose_spec, ideleDivisor_apply₂]
  simp only [unr_iff h]
  split_ifs with l c
  · rw [eulerFactorTerm, hc, if_pos c, mul_pow, ← Complex.cpow_nat_mul, q_eq]
    congr 2
    rw [← Int.cast_natCast, Int.toNat_of_nonneg l]; ring
  · rw [eulerFactorTerm, hc, if_neg c, zero_mul]
    by_cases z : od (ec v (a * principalIdele₄ k q.out)) = 0
    · rw [z]; simp
    · rw [zero_pow (by omega), zero_mul]
  · simp
lemma L_sum {I : Type} [Fintype I] (a : I → IdeleGroup₄ k) (ha : Function.Bijective fun i => (a i : IdeleGroup₄ k ⧸ ZZ k))
    {s : ℂ} (hs : 1 < s.re) :
    EulerProductLFunction (hc ω) s = ∑ i, wf ω (a i) * ab (a i) s * ∑' q, SignedDirichletSeriesTerm (IntegerUnitsSubgroup k) (odd ω) (LocalFunctionProduct₂ (fm ω (a i))) s q := by
  have H := (Equiv.ofBijective _ (cls_bij a ha)).hasSum_iff.2 (hasSum_nonnegMonomial_lFunction (hc_le h) hs)
  rw [← H.tsum_eq, H.summable.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun q => (dirichletTerm_localTestFunction_eq_monomial h _ s q).symm
lemma localTestFunction_product_zero (a : IdeleGroup₄ k) : LocalFunctionProduct₂ (fm ω a) 0 = if ∀ v, UnrAt ω v then 1 else 0 := by
  split_ifs with c
  · simp [LocalFunctionProduct₂, fm, phi_zero, unr_iff h, c]
  · obtain ⟨v, hv⟩ := not_forall.1 c
    exact localFunctionProduct_eq_zero₂ v (by simp [fm, phi_zero, unr_iff h, hv])
lemma wf_Z (c : ∀ v, UnrAt ω v) (p : odd ω = ∅) : (∀ a, wf ω a = ω a) ∧ ZZ k ≤ ω.ker := by
  have e : ∀ a, wf ω a = ω a := fun a => by rw [heckeCharacter_eq_prod_sign_mul_finitePart₂ h, p]; simp
  refine ⟨e, sup_le (fun a ha => Units.ext ?_) (by rintro _ ⟨u, rfl⟩; exact h.2 u)⟩
  rw [← e]
  exact (wf_has h a).unique (hasProd_one.congr_fun fun v => congrArg Units.val (c v _ (mem_unitIdeles_iff_order_eq_zero.1 ha v)))
end ClassFieldsTheory.H
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.H
variable {k : Fld} [NumberField k] {ω : IdeleGroup₄ k →* ℂˣ}
lemma sum_q {A : Type} [CommGroup A] {Z : Subgroup A} [Fintype (A ⧸ Z)] (ω : A →* ℂˣ) (z : Z ≤ ω.ker) (n : ω ≠ 1) :
    ∑ i : A ⧸ Z, (ω i.out : ℂ) = 0 := by
  have := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (QuotientGroup.lift Z ω z)) fun e =>
    n (MonoidHom.ext fun b => Units.ext (by simpa using DFunLike.congr_fun e (b : A ⧸ Z)))
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← QuotientGroup.out_eq' i]
  rfl
lemma hecke_functionalEquation_explicit_constant (hT : T.Theta) (h : IsOpenKernelHeckeCharacter₃ ω) {γ} (hγ : HasConductorOrder ω γ) : ∃ f g : ℂ → ℂ,
    Differentiable ℂ f ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * Gam (odd ω) s * EulerProductLFunction (hc ω) s ∧
      g s = s * (1 - s) * Gam (odd ω) s * EulerProductLFunction (hc ω⁻¹) s) ∧
    (∀ s, f s = Cst k * (Complex.I ^ (odd ω).card * ((∏' v, tl ω v) * ab γ s) * g (1 - s))) ∧
    (ω ≠ 1 → f 1 = 0) ∧ (ω = 1 → f 1 ≠ 0) := by
  obtain ⟨c, c0, H⟩ := hT k
  have := Fintype.ofFinite (IdeleGroup₄ k ⧸ ZZ k)
  let a : IdeleGroup₄ k ⧸ ZZ k → IdeleGroup₄ k := Quotient.out
  have ha : ∀ i, (a i : IdeleGroup₄ k ⧸ ZZ k) = i := QuotientGroup.out_eq'
  choose N hN hF using fourierTransform_localTestFunction_product h hγ
  choose F G dF dG h1 h2 h3 using fun i => H (N (a i)) _ (odd ω) (IntegerUnitsSubgroup k) (hN (a i)) le_rfl (by simp) (localTestFunction_product_unit_mul h (a i))
  simp only [hF] at h1 h3
  have t0 := (hasProd_localConstant_and_tprod_ne_zero h).2
  have C0 : (Cst k : ℂ) ≠ 0 := by exact_mod_cast cst_pos.ne'
  set t := ∏' v, tl ω v
  set K : IdeleGroup₄ k → ℂ := fun b => Cst k * ab b (-1) * (ab γ 1 * wf ω⁻¹ γ * t) with hK
  have K0 : ∀ b, K b ≠ 0 := fun b => by simp [hK, C0, ab_ne, wf_ne, t0]
  have da : ∀ b : IdeleGroup₄ k, Differentiable ℂ (ab b) := fun b => by unfold ab; fun_prop
  have f1 : ∑ i, wf ω (a i) * ab (a i) 1 * F i 1 = (if odd ω = ∅ then if ∀ v, UnrAt ω⁻¹ v then
      c * Cst k * (ab γ 1 * wf ω⁻¹ γ * t) else 0 else 0) * ∑ i, wf ω (a i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ab (a i) 1 * ab (a i) (-1) = 1 := by rw [ab, ab, ← Complex.exp_add]; simp
    rw [h3, localTestFunction_product_zero (isOpenKernelHeckeCharacter_inv₂ h), Subgroup.relIndex_self]
    split_ifs
    · push_cast; linear_combination wf ω (a i) * c * Cst k * (ab γ 1 * wf ω⁻¹ γ * t) * this
    all_goals simp
  refine ⟨fun s => ∑ i, wf ω (a i) * ab (a i) s * F i s,
    fun s => ∑ i, wf ω⁻¹ (γ / a i) * ab (γ / a i) s * ((K (a i))⁻¹ * G i s), by fun_prop, by fun_prop,
    fun s hs => ⟨?_, ?_⟩, fun s => ?_, fun n => ?_, fun e => ?_⟩
  · rw [L_sum h a (by simp only [ha]; exact Function.bijective_id) hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(h1 i s hs).2.2.1]; ring
  · rw [L_sum (isOpenKernelHeckeCharacter_inv₂ h) (fun i => γ / a i) (by
      simp only [QuotientGroup.mk_div, ha]; exact (Equiv.divLeft (γ : IdeleGroup₄ k ⧸ ZZ k)).bijective) hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ q, SignedDirichletSeriesTerm (IntegerUnitsSubgroup k) (odd ω) (fun y => K (a i) * LocalFunctionProduct₂ (fm ω⁻¹ (γ / a i)) y) s q =
      K (a i) * SignedDirichletSeriesTerm (IntegerUnitsSubgroup k) (odd ω) (LocalFunctionProduct₂ (fm ω⁻¹ (γ / a i))) s q := fun q => by simp only [SignedDirichletSeriesTerm, mul_assoc]
    rw [(h1 i s hs).2.2.2, odd_inv, funext this, tsum_mul_left]
    have := K0 (a i)
    field_simp
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : wf ω (γ / a i) * wf ω (a i) = wf ω γ := by rw [← wf_mul, div_mul_cancel]
    have e2 : ab (a i) s * (ab (a i) (-1) * ab γ 1) = ab γ s * ab (γ / a i) (1 - s) := by
      simp only [ab, ideleLog_div₂, ← Complex.exp_add]; congr 1; push_cast; ring
    have := wf_ne (ω := ω) (γ / a i)
    have := wf_ne (ω := ω) (a i)
    have := ab_ne (a i) (-1)
    have := ab_ne γ 1
    rw [h2, hK, wf_inv, wf_inv, ← e1, mul_assoc, eq_div_of_mul_eq (mul_ne_zero (ab_ne _ _) (ab_ne _ _)) e2]
    field_simp
  · beta_reduce; rw [f1]
    split_ifs with p u
    · obtain ⟨e, z⟩ := wf_Z h (fun v x hx => inv_eq_one.1 (u v x hx)) p
      simp only [e]
      exact mul_eq_zero_of_right _ (sum_q ω z n)
    all_goals simp
  · beta_reduce; rw [f1]
    subst e
    simp [odd, UnrAt, wf, c0, C0, ab_ne, t0]
lemma cst_one (hT : T.Theta) (k : Fld) [NumberField k] : (Cst k : ℂ) = 1 := by
  have h : IsOpenKernelHeckeCharacter₃ (1 : IdeleGroup₄ k →* ℂˣ) := ⟨by simp, fun _ => rfl⟩
  obtain ⟨γ, hγ⟩ := ex_G h
  obtain ⟨f, g, df, dg, h1, h2, -, h3⟩ := hecke_functionalEquation_explicit_constant hT h hγ
  obtain rfl : f = g := (df.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (dg.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 2) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by simp)] with s hs
      rw [(h1 s hs).1, (h1 s hs).2]; rfl)
  have o : odd (1 : IdeleGroup₄ k →* ℂˣ) = ∅ := by simp [odd]
  have e : (∏' v, tl (1 : IdeleGroup₄ k →* ℂˣ) v) * (∏' v, tl (1 : IdeleGroup₄ k →* ℂˣ) v) * ab γ 1 = 1 :=
    (((hasProd_localConstant_and_tprod_ne_zero h).1.mul (hasProd_localConstant_and_tprod_ne_zero h).1).mul (ab_has γ 1)).unique (hasProd_one.congr_fun fun v => by
      have c : cond (ptV k v) (lc 1 v) = 0 := (unr_iff h).2 fun _ _ => rfl
      have g := hγ v
      rw [c, Nat.cast_zero, zero_add] at g
      have q := q_pos (ptV k v)
      have w : vol v * vol v * ((ptV k v).q : ℝ) ^ nPsi (ptV k v) (ps v) = 1 := by
        rw [vol, (psi'.sd _ _ (psi_good _)).2, ← Real.rpow_intCast, ← Real.rpow_add q, ← Real.rpow_add q]
        simp
      have w' := congrArg (fun t : ℝ => (t : ℂ)) w
      rw [tl, tate_unr (lc_cont h v) c g, g, mul_one, Complex.cpow_neg, Complex.cpow_intCast, ← vol]
      have := zpow_ne_zero (nPsi (ptV k v) (ps v)) (q_ne (ptV k v))
      push_cast at w'
      rw [show lc (1 : IdeleGroup₄ k →* ℂˣ) v (ec v γ) = 1 from rfl, Units.val_one]
      field_simp
      linear_combination w')
  have a := h2 1
  have b := h2 0
  have z : ab γ 0 = 1 := by simp [ab]
  rw [o] at a b
  rw [sub_self, b, z, sub_zero] at a
  have : ((Cst k * Cst k : ℝ) : ℂ) = 1 := mul_right_cancel₀ (h3 rfl) (by
    simp only [Finset.card_empty, pow_zero] at a
    push_cast; linear_combination -a - Cst k * Cst k * f 1 * e)
  have p := cst_pos (k := k)
  have : Cst k = 1 := by have : Cst k * Cst k = 1 := by exact_mod_cast this
                         nlinarith
  rw [this]; simp
end ClassFieldsTheory.H
namespace ClassFieldsTheory
theorem hfe (hT : T.Theta) : T.HeckeFunctionalEquation₃ := fun k _ ω h => by
  obtain ⟨γ, hγ⟩ := H.ex_G h
  obtain ⟨f, g, df, dg, h1, h2, h3⟩ := H.hecke_functionalEquation_explicit_constant hT h hγ
  refine ⟨f, g, df, dg, h1, (H.eps_ev h hγ).mono fun S hS s => ?_, h3⟩
  rw [h2, H.cst_one hT, one_mul, hS]
end ClassFieldsTheory
end
end
