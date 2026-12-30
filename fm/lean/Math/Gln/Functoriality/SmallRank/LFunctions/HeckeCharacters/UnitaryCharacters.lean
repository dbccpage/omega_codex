import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.ThetaIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Defs
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.GlobalHeckeLFunctions
open ClassFieldsTheory ClassFieldsTheory.H
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {k : Fld} [NumberField k] {ω : IdeleGroup₄ k →* ℂˣ} {p : Finset (RealInfinitePlace₂ k)} {t : RealInfinitePlace₂ k → ℝ}
structure IsUnitaryHeckeOfInfinityType (ω : IdeleGroup₄ k →* ℂˣ) (p : Finset (RealInfinitePlace₂ k)) (t : RealInfinitePlace₂ k → ℝ) : Prop where
  cont : Continuous ω
  triv : ∀ u, ω (principalIdele₄ k u) = 1
  un : ∀ a, ‖(ω a : ℂ)‖ = 1
  sum : ∑ w, t w = 0
  split : ∀ a, (ω a : ℂ) = (∏ w ∈ p, (SignType.sign (a.1.1 w : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (∑ w, t w * Real.log |(a.1.1 w : ℝ)| : ℝ)) * wf ω a
lemma sg2 (p : Finset (RealInfinitePlace₂ k)) (a : IdeleGroup₄ k) : (∏ w ∈ p, (SignType.sign (a.1.1 w : ℝ) : ℂ)) *
    (∏ w ∈ p, (SignType.sign (a.1.1 w : ℝ) : ℂ)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ => ?_
  rcases (a.1.1 w).ne_zero.lt_or_gt with l | l
  · simp [sign_neg l]
  · simp [sign_pos l]
variable (h : IsUnitaryHeckeOfInfinityType ω p t)
include h
lemma IsUnitaryHeckeOfInfinityType.inv : IsUnitaryHeckeOfInfinityType ω⁻¹ p (-t) := ⟨h.cont.inv, by simp [h.triv], by simp [h.un], by simp [h.sum], fun a => by
  rw [wf_inv, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, h.split, mul_inv, mul_inv, ← Complex.exp_neg,
    ← eq_inv_of_mul_eq_one_left (sg2 p a)]
  simp⟩
lemma continuous_localComponent₃ (v) : Continuous (lc ω v) := h.cont.comp (B.continuous_localIdele₄ v)
lemma hasProd_localComponent_wf (a : IdeleGroup₄ k) : HasProd (fun v => (lc ω v (ec v a) : ℂ)) (wf ω a) :=
  ((Units.continuous_val.comp h.cont).tendsto _).comp (tends_prod a) |>.congr fun S => by
    simp only [Function.comp, map_prod, Units.coe_prod]; rfl
lemma conductor_eq_zero_iff_unramifiedAt {v} : cond (ptV k v) (lc ω v) = 0 ↔ UnrAt ω v := cond_zero (continuous_localComponent₃ h v)
lemma eventually_conductor_eq_zero : ∀ᶠ v in cofinite, cond (ptV k v) (lc ω v) = 0 := by
  have : ∀ v : ClassFieldsTheory.Pl k, ∃ u ∈ CompletionUnits v, ‖(ω (atI v u) : ℂ) - 1‖ < 1 / 2 → UnrAt ω v := fun v => by
    by_cases c : UnrAt ω v
    · exact ⟨1, one_mem _, fun _ => c⟩
    · by_contra! H
      exact c fun u hu => Units.ext (no_small fun n => by simpa using (H _ (pow_mem hu n)).1)
  choose u hu hu' using this
  have T := tendsto_idele_one₂ (l := cofinite) (f := fun v : ClassFieldsTheory.Pl k => atI v (u v)) (fun v => (isLocalIdeleAtFinitePlace_localIdele v _).1) (.of_forall fun v w => by
    by_cases e : w = v
    · rw [e, (isLocalIdeleAtFinitePlace_localIdele v _).self]; exact mem_completionUnits_iff_valued.1 (hu v)
    · rw [(isLocalIdeleAtFinitePlace_localIdele v _).ne e]; simp) fun w => (Set.finite_singleton w).eventually_cofinite_notMem.mono
      fun v hv => (isLocalIdeleAtFinitePlace_localIdele v (u v)).ne fun e => hv e.symm
  have := ((Units.continuous_val.comp h.cont).tendsto' 1 1 (by simp)).comp T
    (Metric.ball_mem_nhds (1 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [this] with v hv
  exact (conductor_eq_zero_iff_unramifiedAt h).2 (hu' v (by simpa [dist_eq_norm] using hv))
lemma wf_principal (u : kˣ) : wf ω (principalIdele₄ k u) = sg p t (u : k) := by
  have e := h.inv.split (principalIdele₄ k u)
  rw [h.inv.triv, wf_inv, Units.val_one, eq_mul_inv_iff_mul_eq₀ (wf_ne _), one_mul] at e
  rw [e, sg, el]
  congr 4; refine Finset.sum_congr rfl fun w _ => ?_
  rw [Th.lg, ← InfinitePlace.norm_embedding_of_isReal w.2]; rfl
lemma norm_hc_le_one (v) : ‖hc ω v‖ ≤ 1 := by
  unfold hc; split_ifs
  · exact (h.un _).le
  · simp
lemma ae_fm (a : IdeleGroup₄ k) : IsIntegerIndicatorAlmostEverywhere (fm ω a) := ((eventually_conductor_eq_zero h).and (order_component_eventually_eq_zero a)).mono fun v e => by
  funext y
  simp only [fm, phi, if_pos e.1, ind_mul, e.2, add_zero]
lemma exists_level_fm (a : IdeleGroup₄ k) (v) : ∃ m, HasSupportAndPeriodLevel m (fm ω a v) := ⟨_, (hasSupportAndPeriodLevel_characterTestFunction (continuous_localComponent₃ h v)).scale _⟩
lemma exists_isG₂ : ∃ γ, HasConductorOrder ω γ := by
  obtain ⟨γ, e⟩ := ideleDivisor_surjective (k := k) (Finsupp.ofSupportFinite
    (fun v => (cond (ptV k v) (lc ω v) + nPsi (ptV k v) (ps v) : ℤ))
    (eventually_cofinite.1 (((eventually_conductor_eq_zero h).and (psi'.ae k)).mono fun v e => by simp [e.1, e.2])))
  exact ⟨γ, fun v => DFunLike.congr_fun e v⟩
lemma eventually_tl_eq_one : ∀ᶠ v in cofinite, tl ω v = 1 ∧ cond (ptV k v) (lc ω v) = 0 ∧ nPsi (ptV k v) (ps v) = 0 :=
  ((eventually_conductor_eq_zero h).and (psi'.ae k)).mono fun v e => ⟨by
    rw [tl, tate_unr (continuous_localComponent₃ h v) e.1 (γ := 1) (by rw [e.2]; simp [od]), e.2, ← vol, vol_one e.2]; simp, e⟩
lemma hasProd_tl_and_tprod_ne_zero : HasProd (tl ω) (∏' v, tl ω v) ∧ ∏' v, tl ω v ≠ 0 := by
  obtain ⟨T, hT⟩ := ex_fin (eventually_tl_eq_one h)
  have := hasProd_prod_of_ne_finset_one (L := .unconditional _) fun v hv => (hT v hv).1
  rw [this.tprod_eq]
  exact ⟨this, Finset.prod_ne_zero_iff.2 fun v _ => tateNe _ _ _ _ (psi_good _) inferInstance (continuous_localComponent₃ h v)⟩
lemma eventually_prod_epsH_eq {γ} (hγ : HasConductorOrder ω γ) : ∀ᶠ S : Finset (ClassFieldsTheory.Pl k) in atTop, ∀ s,
    ∏ v ∈ S, ClassFieldsTheory.heckeLocalEpsilon k ω s v = (∏' v, tl ω v) * ab γ s := by
  obtain ⟨T, hT⟩ := ex_fin (eventually_tl_eq_one h)
  have e : ∀ s v, ClassFieldsTheory.heckeLocalEpsilon k ω s v = tl ω v * ((ptV k v).q : ℂ) ^ (-(od (ec v γ) : ℂ) * s) := fun s v => by
    rw [ClassFieldsTheory.heckeLocalEpsilon, E.tate_mul_normQuasicharacter, hγ, ← Real.rpow_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_intCast,
      ← Complex.ofReal_neg, Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _), Int.cast_neg]; rfl
  filter_upwards [eventually_ge_atTop T] with S hS s
  refine (hasProd_prod_of_ne_finset_one (L := .unconditional _) fun v hv => ?_).unique
    (((hasProd_tl_and_tprod_ne_zero h).1.mul (ab_has γ s)).congr_fun (e s))
  have := hT v fun e => hv (hS e)
  rw [e, hγ, this.1, this.2.1, this.2.2]; simp
lemma prod_hat_fm_eq {γ} (hγ : HasConductorOrder ω γ) (a : IdeleGroup₄ k) (y : k) : LocalFunctionProduct₂ (hat (fm ω a)) y =
    ab a (-1) * (ab γ 1 * wf ω⁻¹ γ * (∏' v, tl ω v) * LocalFunctionProduct₂ (fm ω⁻¹ (γ / a)) y) := by
  refine (hasProd_localFunctionProduct₂ (ae_fm h a).hat y).unique (((ab_has a (-1)).mul ((((ab_has γ 1).mul
    (hasProd_localComponent_wf (h.inv) γ)).mul (hasProd_tl_and_tprod_ne_zero h).1).mul (hasProd_localFunctionProduct₂ (ae_fm (h.inv) _) y))).congr_fun fun v => ?_)
  have e := int_mul (dx := mu v) (ec v a) fun z => phi (lc ω v) z * ps v (z * ((ec v a : (ptV k v).K)⁻¹ * al v y))
  simp only [mul_assoc, mul_left_comm (ec v a : (ptV k v).K), inv_mul_cancel_left₀ (ec v a).ne_zero] at e
  simp only [hat, fm]
  rw [e, phi_hat (psi_good _) (continuous_localComponent₃ h v) (hγ v), lc_inv, map_div, ← Complex.cpow_intCast, ← Complex.cpow_intCast]
  simp [tl, div_eq_mul_inv, mul_assoc]
lemma fourier_prod_fm_eq {γ} (hγ : HasConductorOrder ω γ) (a : IdeleGroup₄ k) : ∃ N, Lev N (LocalFunctionProduct₂ (fm ω a)) ∧ FT N (LocalFunctionProduct₂ (fm ω a)) = fun y =>
    (Cst k * ab a (-1) * (ab γ 1 * wf ω⁻¹ γ * ∏' v, tl ω v)) * LocalFunctionProduct₂ (fm ω⁻¹ (γ / a)) y := by
  obtain ⟨N, h1, h2⟩ := fourierTransform_localFunctionProduct (ae_fm h a) (exists_level_fm h a)
  exact ⟨N, h1, h2.trans (funext fun y => by rw [prod_hat_fm_eq h hγ]; ring)⟩
lemma prod_fm_unit_invariant (a : IdeleGroup₄ k) : ∀ e ∈ IntegerUnitsSubgroup k, ∀ y, LocalFunctionProduct₂ (fm ω a) (e * y) * sg p t (e : k) = LocalFunctionProduct₂ (fm ω a) y := by
  intro e he y
  rw [← wf_principal h]
  refine ((hasProd_localFunctionProduct₂ (ae_fm h a) _).mul (hasProd_localComponent_wf h _)).unique ((hasProd_localFunctionProduct₂ (ae_fm h a) _).congr_fun fun v => ?_)
  simp only [fm]
  rw [map_mul, ← coe_localUnit_eq_toCompletion, mul_left_comm, ← component_principal_eq_localUnit, phi_unit (continuous_localComponent₃ h v) (mem_unitIdeles_iff_order_eq_zero.1 (mem_integerUnitsSubgroup_iff.1 he) v)]
  field_simp
lemma fm_dirichlet_term_eq_monZ (a : IdeleGroup₄ k) (s : ℂ) (q : kˣ ⧸ IntegerUnitsSubgroup k) : wf ω a * ab a s * DtT p t (LocalFunctionProduct₂ (fm ω a)) s q =
    nonnegMonomial (eulerFactorTerm (hc ω) s) (dv (a * principalIdele₄ k q.out)) := by
  have e : wf ω a * ab a s * DtT p t (LocalFunctionProduct₂ (fm ω a)) s q =
      LocalFunctionProduct₂ (fm ω a) (q.out : kˣ) * wf ω (a * principalIdele₄ k q.out) * ab (a * principalIdele₄ k q.out) s := by
    rw [DtT, ← wf_principal h, ← ideleAbsPow_principalIdele, wf_mul]
    simp only [ab, ideleLog_mul₂]; push_cast
    rw [neg_add, add_mul, Complex.exp_add]; ring
  rw [e]
  refine (((hasProd_localFunctionProduct₂ (ae_fm h a) _).mul (hasProd_localComponent_wf h _)).mul (ab_has _ s)).unique
    ((hasProd_prod_of_ne_finset_one (f := fun v => if 0 ≤ dv (a * principalIdele₄ k q.out) v then
      eulerFactorTerm (hc ω) s v ^ (dv (a * principalIdele₄ k q.out) v).toNat else 0) fun v hv => by
        simp [Finsupp.notMem_support_iff.1 hv]).congr_fun fun v => ?_)
  simp only [fm]
  rw [← coe_localUnit_eq_toCompletion, ← component_principal_eq_localUnit, ← Units.val_mul, ← map_mul, phi_val (continuous_localComponent₃ h v) (ex_pi v).choose_spec, ideleDivisor_apply₂]
  simp only [conductor_eq_zero_iff_unramifiedAt h]
  split_ifs with l c
  · rw [eulerFactorTerm, hc, if_pos c, mul_pow, ← Complex.cpow_nat_mul, q_eq]
    congr 2
    rw [← Int.cast_natCast, Int.toNat_of_nonneg l]; ring
  · rw [eulerFactorTerm, hc, if_neg c, zero_mul]
    by_cases z : od (ec v (a * principalIdele₄ k q.out)) = 0
    · rw [z]; simp
    · rw [zero_pow (by omega), zero_mul]
  · simp
lemma Lf_eq_sum_over_classes {I : Type} [Fintype I] (a : I → IdeleGroup₄ k) (ha : Function.Bijective fun i => (a i : IdeleGroup₄ k ⧸ ZZ k))
    {s : ℂ} (hs : 1 < s.re) :
    EulerProductLFunction (hc ω) s = ∑ i, wf ω (a i) * ab (a i) s * ∑' q, DtT p t (LocalFunctionProduct₂ (fm ω (a i))) s q := by
  have H := (Equiv.ofBijective _ (cls_bij a ha)).hasSum_iff.2 (hasSum_nonnegMonomial_lFunction (norm_hc_le_one h) hs)
  rw [← H.tsum_eq, H.summable.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun q => (fm_dirichlet_term_eq_monZ h _ s q).symm
lemma Pr_fm_zero_eq_ite_unramified (a : IdeleGroup₄ k) : LocalFunctionProduct₂ (fm ω a) 0 = if ∀ v, UnrAt ω v then 1 else 0 := by
  split_ifs with c
  · simp [LocalFunctionProduct₂, fm, phi_zero, conductor_eq_zero_iff_unramifiedAt h, c]
  · obtain ⟨v, hv⟩ := not_forall.1 c
    exact localFunctionProduct_eq_zero₂ v (by simp [fm, phi_zero, conductor_eq_zero_iff_unramifiedAt h, hv])
lemma wf_eq_of_everywhere_unramified (c : ∀ v, UnrAt ω v) (hp : p = ∅ ∧ t = 0) : (∀ a, wf ω a = ω a) ∧ ZZ k ≤ ω.ker := by
  have e : ∀ a, wf ω a = ω a := fun a => by rw [h.split, hp.1, hp.2]; simp
  refine ⟨e, sup_le (fun a ha => Units.ext ?_) (by rintro _ ⟨u, rfl⟩; exact h.triv u)⟩
  rw [← e]
  exact (hasProd_localComponent_wf h a).unique (hasProd_one.congr_fun fun v => congrArg Units.val (c v _ (mem_unitIdeles_iff_order_eq_zero.1 ha v)))
end LocalCoefficients.GlobalHeckeLFunctions
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.GlobalHeckeLFunctions
open ClassFieldsTheory ClassFieldsTheory.H
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {k : Fld} [NumberField k] {ω : IdeleGroup₄ k →* ℂˣ} {p : Finset (RealInfinitePlace₂ k)} {τ : RealInfinitePlace₂ k → ℝ}
lemma str_ab (a : IdeleGroup₄ k) : Str (ab a) := by
  have := Str.exp (-lg a); simp only [Complex.ofReal_neg] at this; exact this
lemma split_at (h : IsUnitaryHeckeOfInfinityType ω p τ) (w) (y : ℝˣ) : (ω (atR w y) : ℂ) = (if w ∈ p then (SignType.sign (y : ℝ) : ℂ) else 1) *
    Complex.exp (Complex.I * (τ w * Real.log |(y : ℝ)| : ℝ)) := by
  have e (v) : (atR w y).1.1 v = if v = w then y else 1 := Pi.mulSingle_apply ..
  rw [h.split, Finset.sum_eq_single w (fun v _ hv => by simp [e, hv]) (by simp), ← Th.prod_ite_p,
    Finset.prod_eq_single w (fun v _ hv => by simp [e, hv]) (by simp), e, if_pos rfl]
  simp [wf, atR, show ((1, 1) : IdeleGroup₄ k) = 1 from rfl]
lemma infinityType_trivial_of_one (h : IsUnitaryHeckeOfInfinityType 1 p τ) : p = ∅ ∧ τ = 0 := by
  refine ⟨Finset.eq_empty_of_forall_notMem fun w hw => ?_, funext fun w => by_contra fun n => ?_⟩
  · have := split_at h w (-1); norm_num [hw] at this
  · have := split_at h w (Units.mk0 _ (Real.exp_ne_zero (Real.pi / τ w)))
    rw [Units.val_mk0, abs_of_pos (Real.exp_pos _), Real.log_exp, mul_div_cancel₀ _ n, mul_comm Complex.I,
      Complex.exp_pi_mul_I, sign_pos (Real.exp_pos _)] at this
    norm_num at this
lemma hecke_functional_equation_with_constant (h : IsUnitaryHeckeOfInfinityType ω p τ) {γ} (hγ : HasConductorOrder ω γ) : ∃ f g : ℂ → ℂ,
    Differentiable ℂ f ∧ Differentiable ℂ g ∧ HasQuadraticGrowthInStrips f ∧
    (∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * TwistedGammaFactor p τ s * EulerProductLFunction (hc ω) s ∧
      g s = s * (1 - s) * TwistedGammaFactor p (-τ) s * EulerProductLFunction (hc ω⁻¹) s) ∧
    (∀ s, f s = Cst k * (Complex.I ^ p.card * ((∏' v, tl ω v) * ab γ s) * g (1 - s))) ∧
    (ω ≠ 1 → f 1 = 0) ∧ (ω = 1 → f 1 ≠ 0) := by
  obtain ⟨c, c0, H⟩ := thetaT k
  have := Fintype.ofFinite (IdeleGroup₄ k ⧸ ZZ k)
  let a : IdeleGroup₄ k ⧸ ZZ k → IdeleGroup₄ k := Quotient.out
  have ha : ∀ i, (a i : IdeleGroup₄ k ⧸ ZZ k) = i := QuotientGroup.out_eq'
  choose N hN hF using fourier_prod_fm_eq h hγ
  choose F G dF dG pF pG h1 h2 h3 using fun i => H (N (a i)) _ p τ (hN (a i)) h.sum (prod_fm_unit_invariant h (a i))
  simp only [hF] at h1 h3
  have t0 := (hasProd_tl_and_tprod_ne_zero h).2
  have C0 : (Cst k : ℂ) ≠ 0 := by exact_mod_cast cst_pos.ne'
  set t := ∏' v, tl ω v
  set K : IdeleGroup₄ k → ℂ := fun b => Cst k * ab b (-1) * (ab γ 1 * wf ω⁻¹ γ * t) with hK
  have K0 : ∀ b, K b ≠ 0 := fun b => by simp [hK, C0, ab_ne, wf_ne, t0]
  have da : ∀ b : IdeleGroup₄ k, Differentiable ℂ (ab b) := fun b => by unfold ab; fun_prop
  have f1 : ∑ i, wf ω (a i) * ab (a i) 1 * F i 1 = (if p = ∅ ∧ τ = 0 then if ∀ v, UnrAt ω⁻¹ v then
      c * Cst k * (ab γ 1 * wf ω⁻¹ γ * t) else 0 else 0) * ∑ i, wf ω (a i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ab (a i) 1 * ab (a i) (-1) = 1 := by rw [ab, ab, ← Complex.exp_add]; simp
    rw [h3, Pr_fm_zero_eq_ite_unramified (h.inv)]
    split_ifs
    · linear_combination wf ω (a i) * c * Cst k * (ab γ 1 * wf ω⁻¹ γ * t) * this
    all_goals simp
  refine ⟨fun s => ∑ i, wf ω (a i) * ab (a i) s * F i s,
    fun s => ∑ i, wf ω⁻¹ (γ / a i) * ab (γ / a i) s * ((K (a i))⁻¹ * G i s), by fun_prop, by fun_prop,
    .sum _ fun i => .mul (.mul (.const _) (str_ab _)) (pF i),
    fun s hs => ⟨?_, ?_⟩, fun s => ?_, fun n => ?_, fun e => ?_⟩
  · rw [Lf_eq_sum_over_classes h a (by simp only [ha]; exact Function.bijective_id) hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(h1 i s hs).1]; ring
  · rw [Lf_eq_sum_over_classes (h.inv) (fun i => γ / a i) (by
      simp only [QuotientGroup.mk_div, ha]; exact (Equiv.divLeft (γ : IdeleGroup₄ k ⧸ ZZ k)).bijective) hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ q, DtT p (-τ) (fun y => K (a i) * LocalFunctionProduct₂ (fm ω⁻¹ (γ / a i)) y) s q =
      K (a i) * DtT p (-τ) (LocalFunctionProduct₂ (fm ω⁻¹ (γ / a i))) s q := fun q => by simp only [DtT, mul_assoc]
    rw [(h1 i s hs).2, funext this, tsum_mul_left]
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
    split_ifs with p' u
    · obtain ⟨e, z⟩ := wf_eq_of_everywhere_unramified h (fun v x hx => inv_eq_one.1 (u v x hx)) p'
      simp only [e]
      exact mul_eq_zero_of_right _ (sum_q ω z n)
    all_goals simp
  · beta_reduce; rw [f1]
    subst e
    simp [infinityType_trivial_of_one h, UnrAt, wf, c0, C0, ab_ne, t0]

open Complex in
lemma gam_le {z : ℂ} (h : 0 < z.re) : ‖Gammaℝ z‖ ≤ ‖Gammaℝ z.re‖ := by
  have g : ∀ z : ℂ, 0 < z.re → ‖Gamma z‖ ≤ ‖Gamma z.re‖ := fun z h => by
    rw [Gamma_ofReal, norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos h).le, Real.Gamma_eq_integral h,
      Gamma_eq_integral h, GammaIntegral]
    refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
    simp only [norm_mul, norm_real, norm_cpow_eq_rpow_re_of_pos hx, Real.norm_of_nonneg (Real.exp_pos _).le]; simp
  rw [Gammaℝ_def, Gammaℝ_def, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have := g (z / 2) (by simpa using h)
  simp only [div_ofNat_re, ofReal_div, ofReal_ofNat, neg_re, ofReal_re] at this ⊢
  gcongr
open Complex in
lemma gam_line (c : ℂ) (hc : 0 ≤ c.re) {b : ℝ} (hb : 2 ≤ b) :
    ∃ C, ∀ s : ℂ, s.re = b → ‖Gammaℝ (s + c)‖ ≤ C ∧ ‖s * (1 - s) * Gammaℝ (s + c)‖ ≤ C := by
  refine ⟨max ‖Gammaℝ (b + c.re : ℝ)‖ ((1 + ‖c‖) * (4 + ‖c‖) * (‖(2 * Real.pi : ℂ) ^ 2‖ * ‖Gammaℝ (b + c.re + 4 : ℝ)‖)),
    fun s hs => ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩⟩
  · simpa [hs] using gam_le (z := s + c) (by simp; linarith)
  have n1 : 1 ≤ ‖s + c‖ := le_trans (by simp; linarith) (re_le_norm _)
  have n2 : 1 ≤ ‖s + c + 2‖ := le_trans (by simp; linarith) (re_le_norm _)
  have z1 : s + c ≠ 0 := by rintro e; norm_num [e] at n1
  have z2 : s + c + 2 ≠ 0 := by rintro e; norm_num [e] at n2
  have p0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : (s + c) * (s + c + 2) * Gammaℝ (s + c) = (2 * Real.pi : ℂ) ^ 2 * Gammaℝ (s + c + 2 + 2) := by
    rw [Gammaℝ_add_two z2, Gammaℝ_add_two z1]; field_simp
  have g := gam_le (z := s + c + 2 + 2) (by simp; linarith)
  rw [show (s + c + 2 + 2).re = b + c.re + 4 by simp [hs]; ring] at g
  have a1 : ‖s‖ ≤ (1 + ‖c‖) * ‖s + c‖ := by
    have := norm_sub_le (s + c) c; rw [add_sub_cancel_right] at this; nlinarith [norm_nonneg c]
  have a2 : ‖1 - s‖ ≤ (4 + ‖c‖) * ‖s + c + 2‖ := by
    have := norm_sub_le (c + 3) (s + c + 2)
    have := norm_add_le c 3
    rw [show c + 3 - (s + c + 2) = 1 - s by ring] at *
    simp only [norm_ofNat] at *; nlinarith [norm_nonneg c]
  calc _ ≤ ((1 + ‖c‖) * ‖s + c‖) * ((4 + ‖c‖) * ‖s + c + 2‖) * ‖Gammaℝ (s + c)‖ := by
        rw [norm_mul, norm_mul]; gcongr
    _ = (1 + ‖c‖) * (4 + ‖c‖) * ‖(s + c) * (s + c + 2) * Gammaℝ (s + c)‖ := by rw [norm_mul, norm_mul]; ring
    _ ≤ _ := by rw [e, norm_mul]; gcongr
lemma line_bd [IsTotallyReal k] (p : Finset (RealInfinitePlace₂ k)) (τ) {c : ClassFieldsTheory.Pl k → ℂ} (hc : ∀ v, ‖c v‖ ≤ 1) {b : ℝ} (hb : 2 ≤ b) :
    ∃ C, ∀ s : ℂ, s.re = b → ‖s * (1 - s) * TwistedGammaFactor p τ s * EulerProductLFunction c s‖ ≤ C := by
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace k) := inferInstance
  let w : RealInfinitePlace₂ k := ⟨w₀, IsTotallyReal.isReal w₀⟩
  choose C hC using fun v : RealInfinitePlace₂ k => gam_line (τ v * Complex.I + if v ∈ p then 1 else 0) (by split_ifs <;> simp) hb
  refine ⟨C w * (∏ v ∈ Finset.univ.erase w, C v) * Real.exp (∑' x, ‖lt c b x‖), fun s hs => ?_⟩
  have S := sumL k c s hc (by linarith)
  have e (x) : ‖lt c s x‖ = ‖lt c b x‖ := by
    have := two_pos.trans_le (DirichletSeriesPositivity.two_le_norm k x.1)
    simp only [lt, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos this]; simp [hs]
  rw [TwistedGammaFactor, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
    ← mul_assoc, norm_mul, norm_mul, _root_.norm_prod]
  simp only [add_assoc]
  have := (norm_nonneg _).trans (hC w s hs).2
  have := fun v => (norm_nonneg _).trans (hC v s hs).2
  gcongr with v
  · exact mul_nonneg ‹_› (Finset.prod_nonneg fun v _ => this v)
  · exact (hC w s hs).2
  · exact (hC v s hs).1
  · refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((norm_tsum_le_tsum_norm S).trans_eq ?_))
    simp only [e]
lemma pl {f : ℂ → ℂ} (d : Differentiable ℂ f) (g : HasQuadraticGrowthInStrips f)
    (h : ∀ b : ℝ, 2 ≤ b → ∃ C, ∀ s : ℂ, s.re = b ∨ s.re = 1 - b → ‖f s‖ ≤ C) : Str f := fun a b => by
  set B := 2 + |a| + |b|
  have B2 : 2 ≤ B := by have := abs_nonneg a; have := abs_nonneg b; linarith
  obtain ⟨C, hC⟩ := h B B2
  obtain ⟨D, hD⟩ := g (1 - B) B
  set c := Real.pi / (B - (1 - B)) / 2
  have c0 : 0 < Real.pi / (B - (1 - B)) := div_pos Real.pi_pos (by linarith)
  have c1 : 0 < c := half_pos c0
  refine ⟨C, fun s x y => PhragmenLindelof.vertical_strip (a := 1 - B) (b := B) d.diffContOnCl
    ⟨c, half_lt_self c0, 2 / c, .of_bound (D * Real.exp (2 * B)) ?_⟩ (fun z hz => hC z (.inr hz)) (fun z hz => hC z (.inl hz))
    (by linarith [neg_abs_le a, abs_nonneg b]) (by linarith [le_abs_self b, abs_nonneg a])⟩
  refine eventually_inf_principal.2 (.of_forall fun z hz => (hD z hz.1.le hz.2.le).trans ?_)
  have D0 : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hD z hz.1.le hz.2.le)) (by positivity)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add]
  gcongr
  have h1 : ‖z‖ ≤ B + |z.im| := (Complex.norm_le_abs_re_add_abs_im z).trans (by
    have : |z.re| ≤ B := abs_le.2 ⟨by linarith [hz.1], hz.2.le⟩
    linarith)
  have h2 : |z.im| ≤ Real.exp (c * |z.im|) / c := by
    rw [le_div_iff₀ c1]; linarith [Real.add_one_le_exp (c * |z.im|)]
  calc _ ≤ Real.exp ‖z‖ ^ 2 := by gcongr; linarith [Real.add_one_le_exp ‖z‖]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, div_mul_eq_mul_div, mul_div_assoc]; push_cast; linarith
lemma id_thm {f g : ℂ → ℂ} (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (x : ℝ) (h : ∀ s : ℂ, x < s.re → f s = g s) :
    f = g := (df.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
  (dg.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := (x + 1 : ℝ)) (by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show x < ((x + 1 : ℝ) : ℂ).re by simp)] with s hs using h s hs)
theorem hecke_functional_equation₂ [IsTotallyReal k] (h : IsUnitaryHeckeOfInfinityType ω p τ) : ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ Str f ∧
    (∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * TwistedGammaFactor p τ s * EulerProductLFunction (hc ω) s ∧
      g s = s * (1 - s) * TwistedGammaFactor p (-τ) s * EulerProductLFunction (hc ω⁻¹) s) ∧
    (∀ s, f s = (∏ᶠ v, ClassFieldsTheory.heckeLocalEpsilon k ω s v) * Complex.I ^ p.card * g (1 - s)) ∧
    (ω ≠ 1 → f 1 = 0 ∧ f 0 = 0 ∧ g 1 = 0 ∧ g 0 = 0) ∧ (ω = 1 → f 1 ≠ 0 ∧ f 0 ≠ 0) := by
  obtain ⟨γ, hγ⟩ := exists_isG₂ h
  obtain ⟨γ', hγ'⟩ := exists_isG₂ h.inv
  obtain ⟨f, g, df, dg, pf, h1, h2, h3, h4⟩ := hecke_functional_equation_with_constant h hγ
  obtain ⟨f', g', df', -, -, h1', -, h3', h4'⟩ := hecke_functional_equation_with_constant h.inv hγ'
  obtain rfl : g = f' := id_thm dg df' 1 fun s hs => (h1 s hs).2.trans (h1' s hs).1.symm
  simp only [cst_one theta k, one_mul] at h2
  have n (s) : Complex.I ^ p.card * ((∏' v, tl ω v) * ab γ s) ≠ 0 := by simp [(hasProd_tl_and_tprod_ne_zero h).2, ab_ne]
  refine ⟨f, g, df, dg, pl df pf fun b hb => ?_, h1, fun s => ?_, fun e => ?_, fun e => ⟨h4 e, ?_⟩⟩
  · obtain ⟨C, hC⟩ := line_bd p τ (norm_hc_le_one h) hb
    obtain ⟨D, hD⟩ := line_bd p (-τ) (norm_hc_le_one h.inv) hb
    obtain ⟨E, hE⟩ := ((Str.const (Complex.I ^ p.card)).mul ((Str.const (∏' v, tl ω v)).mul (str_ab γ))) (1 - b) (1 - b)
    refine ⟨max C (E * D), fun s hs => hs.elim (fun hs => le_max_of_le_left ?_) fun hs => le_max_of_le_right ?_⟩
    · rw [(h1 s (by linarith)).1]; exact hC s hs
    · have : (1 - s).re = b := by simp [hs]
      rw [h2, norm_mul, (h1 _ (by linarith)).2]
      exact mul_le_mul (hE s hs.ge hs.le) (hD _ this) (norm_nonneg _) ((norm_nonneg _).trans (hE s hs.ge hs.le))
  · obtain ⟨T, hT⟩ := ex_fin (eventually_tl_eq_one h)
    obtain ⟨S, hS, hS'⟩ := ((eventually_prod_epsH_eq h hγ).and (eventually_ge_atTop T)).exists
    rw [h2, ← hS, finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by_contra fun c => hv ?_, mul_comm (_ ^ _)]
    have := hT v fun e => c (hS' e)
    rw [ClassFieldsTheory.heckeLocalEpsilon, E.tate_mul_normQuasicharacter]
    change tl ω v * (((_ : ℝ) ^ (-((cond (ptV k v) (lc ω v) : ℤ) + nPsi (ptV k v) (ps v))) : ℝ) : ℂ) ^ s = 1
    rw [this.1, this.2.1, this.2.2]; simp
  · have a := h3 e
    have b := h3' fun c => e (MonoidHom.ext fun a => inv_eq_one.1 (DFunLike.congr_fun c a))
    refine ⟨a, by rw [h2, sub_zero, b, mul_zero], b, ?_⟩
    rw [h2, sub_self] at a; exact (mul_eq_zero.1 a).resolve_left (n 1)
  · rw [h2, sub_zero]; exact mul_ne_zero (n 0) (h4' (by subst e; ext; simp))
end LocalCoefficients.GlobalHeckeLFunctions
end
end
section
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter SymmetricPowerDeduction.Loc Complex
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.GlobalHeckeLFunctions
open ClassFieldsTheory ClassFieldsTheory.H
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
lemma hasProd_eulerFactor_Lf {K : Type} [Field K] [NumberField K] {c : ClassFieldsTheory.Pl K → ℂ} {s : ℂ} (hc : ∀ v, ‖c v‖ ≤ 1) (hs : 1 < s.re) :
    HasProd (fun v => (1 - eulerFactorTerm c s v)⁻¹) (EulerProductLFunction c s) := by
  have hl := (sumL K c s hc hs).of_norm
  rw [funext lt_eq] at hl
  have lt : ∀ p, ‖eulerFactorTerm c s p‖ < 1 := fun p => (norm_eulerTerm_le_half₂ hc hs p).trans_lt (by norm_num)
  have ne : ∀ p, 1 - eulerFactorTerm c s p ≠ 0 := fun p e => by have := lt p; rw [← sub_eq_zero.1 e] at this; simp at this
  have a : ∀ p, HasSum (fun n : ℕ => eulerFactorTerm c s p ^ (n + 1) / (n + 1)) (-Complex.log (1 - eulerFactorTerm c s p)) := fun p => by
    have := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log (lt p))
    simpa using this
  have b := (hl.hasSum.prod_fiberwise a).cexp
  rw [EulerProductLFunction, funext lt_eq]
  refine b.congr_fun fun v => ?_
  simp only [Function.comp, Complex.exp_neg, Complex.exp_log (ne _)]
lemma eps_tate {x : Pt} {ψ} {ω : x.Kˣ →* ℂˣ} (h : Continuous ω) (g : GoodPsi x ψ) (s : ℂ) :
    epsPsi x ψ (parameterOfQuasicharacter x ω) s = tate x (ω * E.om x s) ψ (sd x ψ) := by
  rw [LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 h g, E.tate_mul_normQuasicharacter, AutomorphicRepresentationsGL.Lc.zpow_cpow (q_pos x), residueCard_cast_eq, ← Complex.cpow_int_mul]
  congr 2; push_cast; ring
lemma om_coe_eq_q_cpow_neg_od_mul (x : Pt) (s a) : (E.om x s a : ℂ) = (x.q : ℂ) ^ (-(od a : ℂ) * s) := rfl
lemma om_mul_om (x : Pt) (a b : ℂ) : E.om x a * E.om x b = E.om x (b + a) := by
  ext u; simp only [MonoidHom.mul_apply, Units.val_mul, om_coe_eq_q_cpow_neg_od_mul]
  rw [← cpow_add _ _ (q_ne x)]; congr 1; ring
variable {K : SymmetricPowerDeduction.TotallyRealSubfield} {ω : IdeleGroup₄ K.K →* ℂˣ} {p : Finset (RealInfinitePlace₂ K.K)} {τ : RealInfinitePlace₂ K.K → ℝ}
instance : IsTotallyReal K.K := K.tr
lemma prod_realPlaces_eq (f : RealInfinitePlace₂ K.K → ℂ) : ∏ w, f w = ∏ w : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K, f (AutomorphicRepresentationsGL.rp w) :=
  (Fintype.prod_equiv (Equiv.subtypeUnivEquiv K.tr.isReal).symm _ _ fun _ => rfl).symm
lemma parameterLFactorInv_eq_one_sub_zz (h : IsUnitaryHeckeOfInfinityType ω p τ) (v z s) : ParameterLFactorInv (parameterOfQuasicharacter (pt K v) (lc ω v * E.om _ z)) s = 1 - eulerFactorTerm (hc ω) (s + z) v := by
  rw [LocalCoefficients.Loc.linv ((continuous_localComponent₃ h v).mul (E.continuous_normQuasicharacter z)), LocalCoefficients.Loc.al, E.conductor_mul_normQuasicharacter, eulerFactorTerm, hc]
  simp only [conductor_eq_zero_iff_unramifiedAt h]
  split_ifs with c
  · have o := LocalCoefficients.Loc.od_uniformizer (pt K v)
    rw [MonoidHom.mul_apply, Units.val_mul, om_coe_eq_q_cpow_neg_od_mul, o, unr_eq (χ := lc ω v) c (ex_pi v).choose_spec, o, zpow_one, mul_assoc,
      ← residueCard_cast_eq, ofReal_natCast, ← cpow_add _ _ (q_ne _), q_eq]
    congr 3; push_cast; ring
  · simp
def th1 (p : Finset (RealInfinitePlace₂ K.K)) (τ : RealInfinitePlace₂ K.K → ℝ) (σ : ℝ) (w : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K) : locR.Par :=
  {(.inl (decide (AutomorphicRepresentationsGL.rp w ∈ p), τ (AutomorphicRepresentationsGL.rp w) + σ), 0)}
lemma gam_th (p : Finset (RealInfinitePlace₂ K.K)) (τ) (σ : ℝ) (s : ℂ) : ∏ w, ParameterLFactorInv (th1 p τ σ w) s = (TwistedGammaFactor p τ (s + σ * I))⁻¹ := by
  rw [TwistedGammaFactor, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul, prod_realPlaces_eq, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [th1, ParameterLFactorInv, Multiset.map_singleton, Multiset.prod_singleton, locR, SymmetricPowerDeduction.RI.RealWeilLFactorInv]
  congr 2; split_ifs with c <;> simp [c] <;> ring
lemma eps_th (p : Finset (RealInfinitePlace₂ K.K)) (τ) (σ : ℝ) (s : ℂ) : ∏ w, parameterEpsilon (th1 p τ σ w) s = I ^ p.card := by
  rw [← Finset.prod_const, ← Th.prod_ite_p, prod_realPlaces_eq]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [th1, parameterEpsilon, Multiset.map_singleton, Multiset.prod_singleton, locR, realEpsilon]
  split_ifs with c <;> simp [c]
lemma cont_of (h : IsUnitaryHeckeOfInfinityType ω p τ) (σ : ℝ) {P : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → Polynomial ℂ}
    (hP : ∀ v s, AutomorphicRepresentationsGL.evq v (P v) s = ParameterLFactorInv (parameterOfQuasicharacter (pt K v) (lc ω v * E.om _ (σ * I))) s) {f L : ℂ → ℂ}
    (hf : ∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * TwistedGammaFactor p τ s * EulerProductLFunction (hc ω) s)
    (hL : ∀ s : ℂ, 1 < s.re → L s = f (s + σ * I) / ((s + σ * I) * (1 - (s + σ * I)))) :
    AutomorphicRepresentationsGL.Cont P (th1 p τ σ) 1 L := ⟨1, fun s hs => by
  have hs' : 1 < (s + σ * I).re := by simpa using hs
  refine ⟨_, (hasProd_eulerFactor_Lf (norm_hc_le_one h) hs').congr_fun fun v => by rw [← parameterLFactorInv_eq_one_sub_zz h, ← hP]; rfl, ?_⟩
  have s0 : s + σ * I ≠ 0 := by rintro e; rw [e] at hs'; norm_num at hs'
  have s1 : 1 - (s + σ * I) ≠ 0 := by rw [sub_ne_zero]; rintro e; rw [← e] at hs'; norm_num at hs'
  have := twistedGammaFactor_ne_zero (t := τ) p (one_pos.trans hs')
  rw [hL s hs, gam_th, hf _ hs', Pi.one_apply]; field_simp⟩
def ReD (μ : AutomorphicRepresentationsGL.Hecke K.K) (e : RealInfinitePlace₂ K.K → Bool) (t : RealInfinitePlace₂ K.K → ℝ) : Prop :=
  ∀ w (y : ℝˣ), (μ.re w y : ℂ) = AutomorphicRepresentationsGL.chR (e w).toNat ((0 : ℝ) + t w * I) y
def IsUnitaryHeckeCharacter₈ (μ : AutomorphicRepresentationsGL.Hecke K.K) : Prop := ∀ x, ‖(μ.χ x : ℂ)‖ = 1
lemma exists_ReD_of_unitary {μ : AutomorphicRepresentationsGL.Hecke K.K} (u : IsUnitaryHeckeCharacter₈ μ) : ∃ e t, ReD μ e t := by
  choose e t x h using fun w => AutomorphicRepresentationsGL.char_real _ (μ.re_cont w)
  refine ⟨e, t, fun w y => ?_⟩
  have := congrArg norm (h w (Units.mk0 _ (Real.exp_ne_zero 1)))
  rw [show ‖(μ.re w _ : ℂ)‖ = 1 from u _, AutomorphicRepresentationsGL.chR, norm_mul, Units.val_mk0, sign_pos (Real.exp_pos 1),
    abs_of_pos (Real.exp_pos 1), norm_cpow_eq_rpow_re_of_pos (Real.exp_pos 1), Real.exp_one_rpow] at this
  simp [eq_comm (a := (1 : ℝ))] at this
  rw [h, this]
lemma ReD.mul {μ μ' : AutomorphicRepresentationsGL.Hecke K.K} {e t e' t'} (h : ReD μ e t) (h' : ReD μ' e' t') :
    ReD (μ.hmul μ') (fun w => xor (e w) (e' w)) (t + t') := fun w y => by
  rw [show ((μ.hmul μ').re w y : ℂ) = μ.re w y * μ'.re w y from rfl, h, h', AutomorphicRepresentationsGL.Loc.chR_mul _ _ _ _ y.ne_zero]
  refine AutomorphicRepresentationsGL.Loc.realChar_congr_mod_two (by beta_reduce; cases e w <;> cases e' w <;> rfl) (by simp; ring) y.ne_zero
def hinv (μ : AutomorphicRepresentationsGL.Hecke K.K) : AutomorphicRepresentationsGL.Hecke K.K := ⟨μ.χ⁻¹, μ.cont.inv, fun a => by simp [μ.triv]⟩
lemma ReD.inv {μ : AutomorphicRepresentationsGL.Hecke K.K} {e t} (h : ReD μ e t) : ReD (hinv μ) e (-t) := fun w y => by
  rw [show (hinv μ).re w y = (μ.re w y)⁻¹ from rfl, ← map_inv, h, Units.val_inv_eq_inv_val, AutomorphicRepresentationsGL.Loc.realChar_inv _ _ y.ne_zero]
  simp
lemma dual_cusp (μ : AutomorphicRepresentationsGL.Hecke K.K) : μ.cusp.dual = (hinv μ).cusp := Subtype.ext (by
  rw [AutomorphicRepresentationsGL.Cusp.dual_val]
  show Submodule.map _ (Submodule.span _ _) = Submodule.span _ _
  rw [Submodule.map_span, Set.image_singleton]
  congr 2; funext g; simp [hinv, LinearMap.funLeft, AutomorphicRepresentationsGL.adelicDet_adelicOuterInvolution])
lemma tR_cusp {μ μ' : AutomorphicRepresentationsGL.Hecke K.K} {e t e' t'} (h : ReD μ e t) (h' : ReD μ' e' t') (σ : ℝ) :
    AutomorphicRepresentationsGL.tR μ.cusp μ'.cusp = th1 (Finset.univ.filter fun w => xor (e w) (e' w)) (fun w => (t + t') w - σ) σ := by
  funext w
  rw [AutomorphicRepresentationsGL.tR, μ.parR_cusp LocalCoefficients.locInf _ _ _ _ (h _), μ'.parR_cusp LocalCoefficients.locInf _ _ _ _ (h' _)]
  exact (Multiset.singleton_bind ..).trans ((Multiset.singleton_bind ..).trans (by
    simp [locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, th1]; cases e (AutomorphicRepresentationsGL.rp w) <;> cases e' (AutomorphicRepresentationsGL.rp w) <;> rfl))
lemma atI_eq_jI_heckeCharacters (v : ClassFieldsTheory.Pl K.K) (b) : atI v b = AutomorphicRepresentationsGL.localIdeleEmbedding₂ v b := isLocalIdeleAtFinitePlace_unique (isLocalIdeleAtFinitePlace_localIdele v b) (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion v b)
def mean (t : RealInfinitePlace₂ K.K → ℝ) : ℝ := (∑ w, t w) / Fintype.card (RealInfinitePlace₂ K.K)
def nz (μ : AutomorphicRepresentationsGL.Hecke K.K) (σ : ℝ) : IdeleGroup₄ K.K →* ℂˣ := (μ.hmul (AutomorphicRepresentationsGL.Hecke.abs K.K (-(σ * I)))).χ
lemma nz_val (μ : AutomorphicRepresentationsGL.Hecke K.K) (σ : ℝ) (x) : (nz μ σ x : ℂ) = μ.χ x * (AutomorphicRepresentationsGL.abI x : ℂ) ^ (-(σ * I)) := rfl
lemma loc_nz (μ : AutomorphicRepresentationsGL.Hecke K.K) (σ : ℝ) (v) : μ.loc v = lc (nz μ σ) v * E.om (pt K v) (σ * I) := by
  ext b
  have q := q_pos (pt K v)
  rw [μ.loc_apply, MonoidHom.mul_apply, Units.val_mul, lc, MonoidHom.comp_apply, atI_eq_jI_heckeCharacters, nz_val, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]
  erw [om_coe_eq_q_cpow_neg_od_mul (pt K v)]
  rw [LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := pt K v), ← residueCard_cast_eq, AutomorphicRepresentationsGL.Lc.zpow_cpow q, ofReal_natCast, mul_assoc, ← cpow_add _ _ (q_ne _)]
  simp
lemma isUnitaryHeckeOfInfinityType_normalise {μ : AutomorphicRepresentationsGL.Hecke K.K} (u : IsUnitaryHeckeCharacter₈ μ) {e t} (h : ReD μ e t) :
    IsUnitaryHeckeOfInfinityType (nz μ (mean t)) (Finset.univ.filter fun w => e w) fun w => t w - mean t := by
  refine ⟨(μ.hmul _).cont, (μ.hmul _).triv, fun a => ?_, ?_, fun a => ?_⟩
  · rw [nz_val, norm_mul, u, norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ a)]; simp
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace K.K) := inferInstance
    have : Nonempty (RealInfinitePlace₂ K.K) := ⟨AutomorphicRepresentationsGL.rp w₀⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mean, Finset.card_univ,
      mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero), sub_self]
  · have : IsEmpty {w : InfinitePlace K.K // w.IsComplex} :=
      ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (K.tr.isReal _)⟩
    conv_lhs => rw [idele_eq_real_mul_complex_mul_finite₂ a, map_mul, map_mul, Subsingleton.elim a.1.2 1, show ((1, 1), 1) = (1 : IdeleGroup₄ K.K) from rfl,
      map_one, mul_one, map_prod, Units.val_mul, Units.coe_prod]
    rw [← Th.prod_ite_p (Finset.filter _ _), ofReal_sum, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) (Finset.prod_congr (by ext; simp) fun w _ => ?_) rfl
    generalize a.1.1 w = y
    have ab : AutomorphicRepresentationsGL.abI (atR w y) = |(y : ℝ)| := by
      simp [AutomorphicRepresentationsGL.abI, atR, Pi.mulSingle_apply, apply_ite, Finset.prod_ite_eq']
    have y0 := abs_pos.2 y.ne_zero
    have y1 : ((|(y : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast y0.ne'
    rw [nz_val, show (μ.χ (atR w y) : ℂ) = μ.re w y from rfl, h, ab, AutomorphicRepresentationsGL.chR, mul_assoc, ← cpow_add _ _ y1,
      cpow_def_of_ne_zero y1, ← ofReal_log y0.le]
    congr 1
    · cases c : e w <;> rcases y.ne_zero.lt_or_gt with l | l <;> simp [l, c]
    · congr 1; push_cast; ring
lemma ex_nf {f : ℂ → ℂ} (h : MeromorphicOn f Set.univ) :
    ∃ L, MeromorphicNFOn L Set.univ ∧ ∀ z, AnalyticAt ℂ f z → L z = f z :=
  ⟨_, meromorphicNFOn_toMeromorphicNFOn f _, fun z hz => by
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt h trivial, toMeromorphicNFAt_eq_self.2 hz.meromorphicNFAt]⟩
end LocalCoefficients.GlobalHeckeLFunctions
end
end
