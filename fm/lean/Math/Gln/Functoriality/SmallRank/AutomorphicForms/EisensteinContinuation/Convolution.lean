import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.AdelicCoverTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.IntegralLemmas
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
open EisensteinContinuation.D
theorem int_mem {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} {𝒩 : Set (Subgroup H)} {μ : Measure H} {D : Set H}
    (hD : μ D < ⊤) {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ) {X : Type} [MeasurableSpace X]
    {ν : Measure X} [SFinite ν] {G : X → H → ℂ} (hG : Measurable G.uncurry) (h1 : ∀ x, G x ∈ σ) {b : X → ℝ}
    (hb : Integrable b ν) (hm : Measurable b) (h2 : ∀ x a, ‖G x a‖ ≤ b x) : (fun a => ∫ x, G x a ∂ν) ∈ σ := by
  have : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.2 hD.ne
  have c : Continuous fun a => ∫ x, G x a ∂ν := continuous_of_dominated
    (fun a => (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (fun a => .of_forall fun x => h2 x a) hb (.of_forall fun x => (hσ.1 (h1 x)).1)
  have l2 : MemLp (fun a => ∫ x, G x a ∂ν) 2 (μ.restrict D) := MemLp.of_bound c.aestronglyMeasurable _
    (.of_forall fun a => norm_integral_le_of_norm_le hb (.of_forall fun x => h2 x a))
  have e : (fun a => ∫ x, G x a ∂ν) = fun a => ∫ x, (b x : ℂ) * (((b x : ℂ))⁻¹ • G x) a ∂ν :=
    funext fun a => integral_congr_ae (.of_forall fun x => by
      by_cases h : b x = 0
      · simpa [h] using h2 x a
      · simp [h])
  refine hσ.2.2 _ ⟨c, fun γ hγ g => by simp only [(hσ.1 (h1 _)).2.1 γ hγ], l2, fun U hU ρ E q g => ?_⟩ ?_
  · have : IsProbabilityMeasure (ρ.restrict E) := ⟨by simp [q.2.2.1]⟩
    rw [integral_integral_swap]
    · simp only [(hσ.1 (h1 _)).2.2.2 U hU ρ E q g, integral_zero]
    · refine ((integrable_const (1 : ℝ)).mul_prod hb).mono' (hG.comp (measurable_snd.prodMk
        ((measurable_subtype_coe.comp measurable_fst).mul_const g))).aestronglyMeasurable (.of_forall fun p => ?_)
      rw [one_mul]; exact h2 _ _
  · rw [e] at l2 ⊢
    refine WhittakerL2Bounds.approx (B := eLpNorm (fun _ => (1 : ℝ)) 2 (μ.restrict D)) hb.ofReal
      (((Complex.measurable_ofReal.comp (hm.comp measurable_fst)).inv).mul hG) (memLp_const _).eLpNorm_ne_top
      (fun x => eLpNorm_mono (hσ.1 (σ.smul_mem _ (h1 x))).1.aestronglyMeasurable fun a => ?_) σ (fun x => σ.smul_mem _ (h1 x)) l2
    rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, norm_one]
    exact inv_mul_le_one_of_le₀ ((h2 x a).trans (le_abs_self _)) (norm_nonneg _)
theorem genuine_comp_mul_left {h : AdelicMetaplecticGroup C M → ℂ} (hh : E4.Gen h) (y) : E4.Gen fun x => h (y * x) := fun z x hz => by
  dsimp only; rw [← mul_assoc, E4.ker_comm hz, mul_assoc, hh _ _ hz]
theorem R_cont {h φ : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) (hφ : GenFn C M φ) : Continuous (Rop m.μ h φ) := by
  have := m.haar
  obtain ⟨K, hK, e⟩ := hh.2.1
  refine continuousOn_univ.1 (continuousOn_integral_of_compact_support hK (desc (Φ := fun x y => h y * φ (x * y))
    (((genFn_cont hh.1).comp continuous_snd).mul ((genFn_cont hφ).comp continuous_mul))
    fun t x y e => (E4.GenFn.gen hh.1).mul_eq (genuine_comp_mul_left (E4.GenFn.gen hφ) t) e).continuousOn
    fun x g _ hg => mul_eq_zero_of_left ?_ _)
  by_contra h0
  exact hg (metaplecticProjection_lift (C := C) (M := M) g ▸ e _ h0)
theorem R_G {du} (hf : Sec C M ρ du f) {h φ : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) (hφ : GenFn C M φ) :
    Rop m.μ h φ ∈ 𝒢 f := by
  have := m.haar
  refine mem_G hf (fun z x hz => ?_) (fun x => (R_cont hh hφ).comp (by fun_prop)) fun x => ?_
  · rw [Rop, Rop, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    dsimp only
    rw [mul_assoc z, E4.GenFn.gen hφ _ _ hz, smul_eq_mul, mul_left_comm]
  have k : ∀ (k : MetaplecticMaximalCompact C M) g, h (k.1⁻¹ * liftH C M (prH C M k.1 * g)) * φ (x * liftH C M (prH C M k.1 * g)) =
      h (liftH C M g) * φ (x * k.1 * liftH C M g) := fun k g => by
    rw [(genuine_comp_mul_left (E4.GenFn.gen hh.1) k.1⁻¹).mul_eq (genuine_comp_mul_left (E4.GenFn.gen hφ) x) (y := k.1 * liftH C M g)
      (by rw [metaplecticProjection_lift, metaplecticProjection_mul, metaplecticProjection_lift]), inv_mul_cancel_left, mul_assoc]
  have := T_int hf (ν := m.μ) (g := fun g => φ (x * liftH C M g) • fun k : MetaplecticMaximalCompact C M => h (k.1⁻¹ * liftH C M g))
    (fun g => Submodule.smul_mem _ _ (hh.2.2.2 _)) fun κ => by
      refine ((R_int hh hφ (x * κ.1)).comp_mul_left (prH C M κ.1)⁻¹).congr (.of_forall fun g => ?_)
      dsimp only
      rw [← k, mul_inv_cancel_left, mul_comm]; rfl
  convert this using 1
  funext κ
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm (φ _)]
  rw [← integral_mul_left_eq_self _ (prH C M κ.1)]
  simp only [k]; rfl
theorem joint (hn : 1 ≤ n) {T : Type} [TopologicalSpace T] {p : T → AdelicMetaplecticGroup C M} {c : T → ℂ}
    (hp : Continuous fun t => prH C M (p t)) {h Φ : AdelicMetaplecticGroup C M → ℂ} (hh : GenFn C M h) (hΦ : GenFn C M Φ)
    (hc : ∀ θ, IsTh θ → ∀ t y, c t * Φ (p t * y) * θ y = dsc Φ θ (prH C M (p t) * prH C M y)) (x) :
    Continuous fun q : T × GA F S0 n => h (liftH C M q.2) * (c q.1 * Φ (p q.1 * (x * liftH C M q.2))) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨θ, a, b⟩ := exists_th hn (x * liftH C M q.2)
  have t1 := GlobalIntertwining.gen_left a.1 x
  have c1 := (continuous_dsc_of_genFn hh t1).comp (continuous_snd (X := T))
  have c2 := (continuous_dsc_of_genFn t1 t1).comp (continuous_snd (X := T))
  have c3 := (continuous_dsc_of_genFn hΦ a.1).comp ((hp.comp continuous_fst).mul
    ((continuous_const (y := prH C M x)).mul continuous_snd))
  have n0 : dsc (fun y => θ (x * y)) (fun y => θ (x * y)) q.2 ≠ 0 := by simp [dsc, b]
  refine ((c1.mul c3).continuousAt.div c2.continuousAt n0).congr ?_
  filter_upwards [(c2.continuousAt (x := q)).eventually_ne (y := 0) n0] with t ht
  have := hc θ a t.1 (x * liftH C M t.2)
  rw [metaplecticProjection_mul, metaplecticProjection_lift] at this
  simp only [Pi.div_apply, Pi.mul_apply, Function.comp, ← this] at ht ⊢
  rw [div_eq_iff ht]; simp only [dsc]; ring
theorem cT_Rop_comm (S : Setup C M) (j) {h φ : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) (hφ : GenFn C M φ) :
    cT S j (Rop m.μ h φ) = Rop m.μ h (cT S j φ) := funext fun x => by
  have := m.haar
  have := (S.q j).prob
  have := locallyCompactSpace_closed_subgroup (isClosed_adelicRadicalSp (S0 := S0) (maximalParabolicWeight n j.1))
  have c := joint S.hn (T := adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n j.1)) (p := fun u => uH C M u.1)
    (c := fun u => (γH C M (lev u.1))⁻¹) (continuous_subtype_val.congr fun u => (prH_uH_eq_of_mem_radA j.2.2 u.2).symm) hh.1 hφ
    (fun θ a u y => by rw [constantTerm_integrand_eq_descendedProduct hφ a j.2.2 u.2, prH_uH_eq_of_mem_radA j.2.2 u.2]) x
  obtain ⟨K, hK, e⟩ := hh.2.1
  obtain ⟨K', hK', e'⟩ := ConstantTermBlocks.SymplecticTransfer.IsQ.ae (S.q j)
  simp only [cT, Rop, ← integral_const_mul, mul_assoc, mul_left_comm (γH C M _)⁻¹]
  refine integral_integral_swap ?_
  obtain ⟨B, hB⟩ := (hK'.prod hK).exists_bound_of_continuousOn c.continuousOn
  refine ((integrable_const (1 : ℝ)).mul_prod ((integrable_indicator_iff hK.measurableSet).2
    (integrableOn_const (C := B) hK.measure_lt_top.ne))).mono' c.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae e'] with q hq
  by_cases hg : q.2 ∈ K
  · rw [one_mul, Set.indicator_of_mem hg]; exact hB q ⟨hq, hg⟩
  · have : h (liftH C M q.2) = 0 := by
      by_contra h0
      exact hg (metaplecticProjection_lift (C := C) (M := M) q.2 ▸ e _ h0)
    simp [Function.uncurry, this, hg]
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
abbrev LogHeightOnCover (x : AdelicMetaplecticGroup C M) : ℝ := Real.log (AdelicIwasawaHeight (prH C M x))
def flE (s : ℂ) (w : AdelicMetaplecticGroup C M → ℂ) : AdelicMetaplecticGroup C M → ℂ := fun x => Complex.exp (s * LogHeightOnCover x) * w x
theorem genuine_flatExtension (s : ℂ) {w} (h : GenFn C M w) : GenFn C M (flE s w) :=
  genuine_mul_heightFunction (b := fun t => Complex.exp (s * t)) (by fun_prop) h
theorem test_supp {h : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) :
    ∃ K, IsCompact K ∧ ∀ g ∉ K, h (liftH C M g) = 0 := by
  obtain ⟨K, hK, e⟩ := hh.2.1
  refine ⟨K, hK, fun g hg => ?_⟩
  by_contra h0
  exact hg (metaplecticProjection_lift (C := C) (M := M) g ▸ e _ h0)
theorem norm_flatExtension (s : ℂ) (w : AdelicMetaplecticGroup C M → ℂ) (x) : ‖flE s w x‖ = AdelicIwasawaHeight (prH C M x) ^ s.re * ‖w x‖ := by
  rw [flE, norm_mul, Complex.norm_exp, Real.rpow_def_of_pos (adelicHeight_pos _)]; simp [mul_comm]
theorem leviRestriction_flatExtension (s : ℂ) (w : AdelicMetaplecticGroup C M → ℂ) (x) : metaplecticLeviRestriction (flE s w) x = Complex.exp (s * LogHeightOnCover x) • metaplecticLeviRestriction w x :=
  funext fun a => by
    simp only [metaplecticLeviRestriction, flE, LogHeightOnCover, metaplecticProjection_mul, metaplecticProjection_leviLift, HA_mA_mul_eq_abDet_mul, mem_normOneAdelicGL_iff.1 a.2, one_mul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
theorem res_R_mem [NeZero n] (hn : 1 ≤ n) (hs : InSpecL l) (hb : InBddL l) (hρ : l.Cusp ρ) {h w : AdelicMetaplecticGroup C M → ℂ}
    (hh : IsTest f h) (hw : Sec C M ρ false w) (s : ℂ) (x) : metaplecticLeviRestriction (Rop m.μ h (flE s w)) x ∈ ρ := by
  have := m.haar
  have hΦ := genuine_flatExtension s hw.1
  have c := joint hn (T := NormOneAdelicGL F S0 n) (p := fun a => mH C M a.1) (c := fun a => (γH C M a.1)⁻¹)
    (by simp only [metaplecticProjection_leviLift]; exact E4.continuous_adelicSiegelLevi.comp continuous_subtype_val) hh.1 hΦ
    (fun θ a u y => by rw [← metaplecticProjection_mul, descendedProduct_proj hΦ a.1, a.2.1, mem_normOneAdelicGL_iff.1 u.2]; simp; ring) x
  obtain ⟨B, hB⟩ := E4.sec_bd hb hρ hw
  obtain ⟨K, hK, e⟩ := test_supp hh
  have cb : Continuous fun g => ‖h (liftH C M g)‖ * (AdelicIwasawaHeight (prH C M x * g) ^ s.re * (B * AdelicIwasawaHeight (prH C M x * g) ^ E4.rh n)) :=
    have := continuous_adelicHeight.comp (continuous_const_mul (prH C M x))
    (E4.norm_cont hh.1).mul ((this.rpow_const fun _ => .inl (adelicHeight_pos _).ne').mul
      (continuous_const.mul (this.rpow_const fun _ => .inl (adelicHeight_pos _).ne')))
  convert int_mem hs.2.1 hρ.1 (ν := m.μ) (G := fun g a => h (liftH C M g) * metaplecticLeviRestriction (flE s w) (x * liftH C M g) a)
    (c.comp continuous_swap).measurable (fun g => ?_) (cb.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun g hg => by simp [e g hg])) cb.measurable (fun g a => ?_) using 1
  · funext a
    simp only [metaplecticLeviRestriction, Rop, ← integral_const_mul, mul_assoc, mul_left_comm (γH C M _)⁻¹]
  · obtain ⟨φ, hφ, e⟩ := sec_res hw (x * liftH C M g)
    simp only [Bool.false_eq_true, if_false, E2.ex_coe] at e
    rw [leviRestriction_flatExtension, e]
    exact ρ.smul_mem (h (liftH C M g)) (ρ.smul_mem _ hφ)
  · rw [norm_mul, metaplecticLeviRestriction, norm_mul, norm_inv, γH_norm, inv_one, one_mul, norm_flatExtension]
    have := hB (mH C M a.1 * (x * liftH C M g))
    rw [metaplecticProjection_mul, metaplecticProjection_leviLift, HA_mA_mul_eq_abDet_mul, mem_normOneAdelicGL_iff.1 a.2, one_mul, metaplecticProjection_mul, metaplecticProjection_lift] at this ⊢
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (Real.rpow_nonneg (adelicHeight_pos _).le _)) (norm_nonneg _)
theorem sec_of [NeZero n] {Φ : AdelicMetaplecticGroup C M → ℂ} (h1 : GenFn C M Φ) (h2 : FiniteDimensional ℂ (E4.CompactTranslateSpan Φ)) (h3 : E4.IsSiegelUnipotentInvariant Φ)
    (h4 : ∀ x, metaplecticLeviRestriction Φ x ∈ ρ) (h5 : ∀ t x, Φ (splitCentreElement C M t * x) = Real.exp (((n : ℝ) + 1) / 2 * t) * Φ x) :
    Sec C M ρ false Φ := by
  refine E4.sec_iff.2 ⟨h1, h2, h3, fun x => ⟨metaplecticLeviRestriction Φ x, h4 x, funext fun a => ?_⟩⟩
  have hg := E4.GenFn.gen h1
  have z : ∀ t y, E4.Psi Φ y (E2.zA S0 n t) = E4.Psi Φ y 1 := fun t y => by
    have : (0 : ℝ) < Fintype.card (InfinitePlace F) * Fintype.card (Fin n) := by positivity
    have e := h5 (t * (Fintype.card (InfinitePlace F) * Fintype.card (Fin n))) (mH C M 1 * y)
    rw [splitCentreElement, mul_div_cancel_right₀ _ this.ne', mul_assoc, inv_mul_cancel_left] at e
    rw [E4.Psi, E4.Psi, e, γH_z, E4.ad_one, E4.ad, E2.absDet_splitCenter, ← Real.exp_mul, mul_comm _ t, mul_comm _ (E4.rh n)]
    have := γH_ne (C := C) (M := M) 1
    have := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero
      (E4.rh n * (t * (Fintype.card (InfinitePlace F) * Fintype.card (Fin n)))))
    field_simp
  have e := z (-E2.tA a) (mH C M a * x)
  rw [E4.Psi_leviLift_mul hg h3] at e
  show ex (metaplecticLeviRestriction Φ x) a = _
  rw [res_Psi, ex, E2.normOneProjection_val]
  simpa [rt, γH_ne, E4.ad_ne] using e
theorem W_R [NeZero n] (hn : 1 ≤ n) (hs : InSpecL l) (hb : InBddL l) (hρ : l.Cusp ρ) {du0} (hf : Sec C M ρ du0 f)
    {h : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) (s : ℂ) {du w} (hw : w ∈ 𝒲 ρ f du) :
    flE (-s) (Rop m.μ h (flE s w)) ∈ 𝒲 ρ f du := by
  have g : flE (-s) (Rop m.μ h (flE s w)) ∈ 𝒢 f :=
    mul_heightFunction_mem_ambientSpace (b := fun t => Complex.exp (-s * t)) (by fun_prop) (R_G hf hh (genuine_flatExtension s hw.1.1))
  have k : ∀ ρ', l.Cusp ρ' → Sec C M ρ' false w → Sec C M ρ' false (flE (-s) (Rop m.μ h (flE s w))) :=
    fun ρ' h1 h2 => sec_of g.1 (levelThetaFixedPoints_fd hf g.2) (fun u hu x => by
      simp only [flE, Rop, LogHeightOnCover, mul_assoc (nH C M u), metaplecticProjection_mul, metaplecticProjection_unipotentLift hu, E6.adelicHeight_siegelRadical_mul hu, h2.2.2.1 u hu])
      (fun x => by rw [leviRestriction_flatExtension]; exact ρ'.smul_mem _ (res_R_mem hn hs hb h1 hh h2 s x)) fun t x => by
      have H : ∀ y, LogHeightOnCover (splitCentreElement C M t * y) = t + LogHeightOnCover y := fun y => by
        rw [LogHeightOnCover, metaplecticProjection_mul, prH_zH_eq_mA_zA, HA_mA_mul_eq_abDet_mul, abDet_z, Real.log_mul (Real.exp_ne_zero _) (adelicHeight_pos _).ne', Real.log_exp]
      have : Rop m.μ h (flE s w) (splitCentreElement C M t * x) = (Complex.exp (s * t) * Real.exp (((n : ℝ) + 1) / 2 * t)) *
          Rop m.μ h (flE s w) x := by
        rw [Rop, Rop, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun g => ?_)
        dsimp only
        rw [mul_assoc (splitCentreElement C M t), flE, flE, H, sec_z h2, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
      rw [flE, flE, this, H, Complex.ofReal_add, mul_add, Complex.exp_add, neg_mul s t, Complex.exp_neg]
      have := Complex.exp_ne_zero (s * t)
      field_simp
  refine ⟨?_, g.2⟩
  cases du
  · exact k _ hρ hw.1
  · exact (E6.sec_star_iff hn).2 (k _ (E6.star_cusp hρ) (E6.sec_star hn hw.1))
theorem R_ent {h w : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) (hw : GenFn C M w) (x) :
    Differentiable ℂ fun s => Rop m.μ h (flE s w) x := by
  have := m.haar
  obtain ⟨K, hK, e⟩ := test_supp hh
  have : IsFiniteMeasure (m.μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have c : Continuous fun p : ℂ × GA F S0 n => Complex.exp (p.1 * Real.log (AdelicIwasawaHeight (prH C M x * p.2))) *
      dsc h (fun y => w (x * y)) p.2 :=
    (continuous_fst.mul (Complex.continuous_ofReal.comp ((continuous_adelicHeight.comp (continuous_const.mul continuous_snd)).log
      fun _ => (adelicHeight_pos _).ne'))).cexp.mul ((continuous_dsc_of_genFn hh.1 (GlobalIntertwining.gen_left hw x)).comp continuous_snd)
  have : (fun s => Rop m.μ h (flE s w) x) = fun s => ∫ g in K, K.indicator (fun g =>
      Complex.exp (s * Real.log (AdelicIwasawaHeight (prH C M x * g))) * dsc h (fun y => w (x * y)) g) g ∂m.μ := funext fun s => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => Set.indicator_of_notMem hg _]
    refine integral_congr_ae (.of_forall fun g => ?_)
    by_cases hg : g ∈ K
    · simp only [Set.indicator_of_mem hg, flE, LogHeightOnCover, dsc, metaplecticProjection_mul, metaplecticProjection_lift]; ring
    · simp [hg, e g hg]
  rw [this]
  refine GlobalIntertwining.holo_int (fun g => ?_) (fun s => ((c.comp (Continuous.prodMk_right s)).measurable.indicator
    hK.measurableSet).aestronglyMeasurable) fun s => ?_
  · by_cases hg : g ∈ K
    · simp only [Set.indicator_of_mem hg]; fun_prop
    · simp [hg]
  · obtain ⟨B, hB⟩ := ((isCompact_closedBall s 1).prod hK).exists_bound_of_continuousOn c.continuousOn
    refine ⟨max B 0, Filter.mem_of_superset (Metric.closedBall_mem_nhds s one_pos) fun t ht g => ?_⟩
    by_cases hg : g ∈ K
    · rw [Set.indicator_of_mem hg]; exact (hB (t, g) ⟨ht, hg⟩).trans (le_max_left _ _)
    · simp [hg]
theorem R_eis [NeZero n] (hε : IsEps C M ε) (hG : GodementModerateGrowth (F := F) S0 n) {Rp} (hR : IsRepsP Rp) {h Φ : AdelicMetaplecticGroup C M → ℂ}
    (hh : IsTest f h) (hΦ : GenFn C M Φ) {A σ : ℝ} (hσ : (n : ℝ) + 1 < σ)
    (hA : ∀ y, ‖Φ y‖ ≤ A * AdelicIwasawaHeight (prH C M y) ^ σ) :
    Rop m.μ h (eis C M ε Rp Φ) = eis C M ε Rp (Rop m.μ h Φ) := funext fun x => by
  have := m.haar
  obtain ⟨B, r, hB⟩ := hG Rp hR σ hσ
  obtain ⟨K, hK, e⟩ := test_supp hh
  have i : ∀ γ : Rp, Integrable (fun g => ε (liftH C M (ιG S0 γ.1)) *
      (h (liftH C M g) * Φ (liftH C M (ιG S0 γ.1) * x * liftH C M g))) m.μ := fun γ => (R_int hh hΦ _).const_mul _
  have cb : Continuous fun g => ‖h (liftH C M g)‖ * (|A| * (B * (1 + htA (prH C M x * g)) ^ r)) :=
    (E4.norm_cont hh.1).mul (continuous_const.mul (continuous_const.mul ((continuous_const.add
      (htA_cont.comp (continuous_const_mul _))).rpow_const fun _ => .inl (add_pos_of_pos_of_nonneg one_pos (ht_nonneg _)).ne')))
  have ib := cb.integrable_of_hasCompactSupport (μ := m.μ) (HasCompactSupport.intro hK fun g hg => by simp [e g hg])
  simp only [Rop, eis, eisT, ← integral_const_mul]
  rw [integral_tsum_of_summable_integral_norm i (summable_of_sum_le (fun γ => integral_nonneg fun _ => norm_nonneg _)
    (c := ∫ g, ‖h (liftH C M g)‖ * (|A| * (B * (1 + htA (prH C M x * g)) ^ r)) ∂m.μ) fun t => ?_)]
  · refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [← tsum_mul_left, mul_assoc, mul_left_comm (h _)]
  · rw [← integral_finsetSum _ fun γ _ => (i γ).norm]
    refine integral_mono (integrable_finsetSum _ fun γ _ => (i γ).norm) ib fun g => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _ t) (abs_nonneg A)) (norm_nonneg _))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [norm_mul, GlobalIntertwining.eps_norm hε (GlobalIntertwining.lift_Γ _), one_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ((hA _).trans ?_) (norm_nonneg _)
    rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_lift, metaplecticProjection_lift, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (adelicHeight_pos _).le _)
theorem inConv (hε : IsEps C M ε) (hs : InSpecL l) (hb : InBddL l) : InConv m l ε := by
  intro ρ hρ du f hf S
  have : NeZero n := ⟨by have := S.hn; omega⟩
  have WG : ∀ w ∈ 𝒲 ρ f false ⊔ 𝒲 ρ f true, GenFn C M w := fun w hw =>
    W_ind (fun _ _ h => h.1.1) (fun _ _ => genFn_add) hw
  refine ⟨fun h φ a => R_G hf h.2 a.1, fun h j φ a => cT_Rop_comm S j h.2 a.1.1, fun h s w hw => ?_,
    fun h w hw x => R_ent h.2 (WG w hw) x, fun h s hs' w hw => ?_⟩
  · obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.1 hw
    have e : ∀ s (a b : AdelicMetaplecticGroup C M → ℂ), flE s (a + b) = flE s a + flE s b := fun s a b => funext fun x => mul_add _ _ _
    show flE (-s) (Rop m.μ h.1 (flE s (a + b))) ∈ 𝒲 ρ f false ⊔ 𝒲 ρ f true
    rw [e, R_add h.2 (genuine_flatExtension s ha.1.1) (genuine_flatExtension s hb'.1.1), e]
    exact Submodule.add_mem_sup (W_R S.hn hs hb hρ hf h.2 s ha) (W_R S.hn hs hb hρ hf h.2 s hb')
  · have hs' : ((n : ℝ) + 1) / 2 < s.re := hs'
    obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖w x‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ (((n : ℝ) + 1) / 2) :=
      W_ind (P := fun w => ∃ B, ∀ x, ‖w x‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ (((n : ℝ) + 1) / 2)) (fun du w hw => by
        obtain ⟨ρ', h1, h2⟩ := E6.sec_false S.hn hρ hw.1
        exact E4.sec_bd hb h1 h2) (fun a b ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A + B, fun x =>
          (norm_add_le _ _).trans ((add_le_add (hA x) (hB x)).trans_eq (add_mul _ _ _).symm)⟩) hw
    refine R_eis (Φ := flE s w) (A := B) (σ := s.re + ((n : ℝ) + 1) / 2) hε
      (inGod S.hn l hs ⟨_, _, S.q ⟨n, S.hn, le_rfl⟩⟩) S.hR h.2 (genuine_flatExtension s (WG w hw)) (by linarith) fun y => ?_
    rw [norm_flatExtension, Real.rpow_add (adelicHeight_pos _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hB y) (Real.rpow_nonneg (adelicHeight_pos _).le _)
end EisensteinContinuation.C
end
end
