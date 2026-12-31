import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.LatticeDiscreteness
section
open scoped NumberField Quaternion Classical Topology Pointwise
open NumberField Matrix Filter MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ reE abI adelicDet principalIdele₂ IdeleGroup₃)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
open QuaternionJacquetLanglands.Lat
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (Q : Quat F)
def sc (q : Fˣ) : Q.Dˣ := Units.map (algebraMap F Q.D).toMonoidHom q
theorem rat_sc_snd (q : Fˣ) : (Q.rat (sc Q q)).2 = GeneralLinearGroup.scalar (Fin 2) (principalIdele₂ F q).2 := by
  refine Units.ext ?_
  show Q.ι (algebraMap F Q.D q.val) = _
  rw [Q.ι.commutes]
  ext i j
  simp [Matrix.algebraMap_matrix_apply, GeneralLinearGroup.scalar, principalIdele₂, Matrix.scalar_apply, Matrix.diagonal_apply]
theorem rat_sc_fst (q : Fˣ) (w : RP F) : (Q.rat (sc Q q)).1.toAdd w = 2 * Real.log |reE w q.val| := by
  rw [rat_fst]
  show Real.log (Quaternion.normSq (Q.φ w (algebraMap F Q.D q.val))) = _
  rw [Q.φ_alg, Quaternion.normSq_coe, Real.log_pow, Real.log_abs]
  norm_num
theorem fst_mul (a b : RealCenterTimesFiniteGL2 F) (w : RP F) : (a * b).1.toAdd w = a.1.toAdd w + b.1.toAdd w := rfl
theorem centralGenerator_zpow_fst (c : ℝ) (k : ℤ) (w : RP F) : (aD F c ^ k).1.toAdd w = 2 * c * k := by rw [centralGenerator_zpow]; rfl
theorem snd_centralGenerator_zpow_eq_one (c : ℝ) (k : ℤ) : (aD F c ^ k).2 = 1 := by rw [centralGenerator_zpow]
def expIdele₂ (u : RP F → ℝ) : IdeleGroup₃ F := ((fun w => Units.mk0 (Real.exp (u w)) (Real.exp_ne_zero _), 1), 1)
theorem abI_idl_of_sum_eq_zero (u : RP F → ℝ) (h : ∑ w, u w = 0) : abI (expIdele₂ u) = 1 := by
  rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod]
  simp [expIdele₂, AutomorphicRepresentationsGL.finiteIdelicNorm_one, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, h]
theorem cocpt (hC : Cls) {c : ℝ} (hc : 0 < c) :
    ∃ A : Set (RealCenterTimesFiniteGL2 F), IsCompact A ∧ ∀ x, ∃ γ ∈ Q.Gam c, γ * x ∈ A := by
  obtain ⟨K, Ko, Kc, -⟩ := (SimpleTraceFormula.soft F 2).tdF Set.univ Filter.univ_mem
  obtain ⟨hC1, -, -⟩ := hC F Q
  obtain ⟨X, hX⟩ := hC1 K Ko
  obtain ⟨C, Cc, -, C2⟩ := AutomorphicRepresentationsGL.idele1_cpt (K := F)
  have cl : Continuous fun z : IdeleGroup₃ F => fun w : RP F => Real.log |((z.1.1 w : ℝˣ) : ℝ)| :=
    continuous_pi fun w => Continuous.log
      (continuous_abs.comp (Units.continuous_val.comp ((continuous_apply w).comp continuous_fst.fst)))
      fun z => abs_ne_zero.2 (Units.ne_zero _)
  obtain ⟨R, hR⟩ := Cc.exists_bound_of_continuousOn cl.continuousOn
  set S : Set (FiniteAdelicGL2 F) := ((fun z : IdeleGroup₃ F => GeneralLinearGroup.scalar (Fin 2) z.2) '' C) * ((X : Set (FiniteAdelicGL2 F)) * K)
  have Sc : IsCompact S := (Cc.image (AutomorphicRepresentationsGL.scalar_cont.comp continuous_snd)).mul (X.finite_toSet.isCompact.mul Kc)
  refine ⟨(Multiplicative.ofAdd '' Metric.closedBall (0 : RP F → ℝ) (2 * R + 2 * c)) ×ˢ S,
    ((isCompact_closedBall 0 _).image continuous_ofAdd).prod Sc, fun x => ?_⟩
  obtain ⟨_, ⟨d0, rfl⟩, y, hy, k, hk, e⟩ := hX x.2
  have n0 := card_pos (F := F)
  set n := (Fintype.card (RP F) : ℝ)
  set x1 := Q.rat d0⁻¹ * x
  have x12 : x1.2 = y * k := by
    show Q.u d0⁻¹ * x.2 = _
    rw [e, map_inv]; group
  set t := fun w => x1.1.toAdd w
  set s := ∑ w, t w
  set kk := ⌊s / (2 * c * n)⌋
  set e0 := (s - 2 * c * kk * n) / n
  have p0 : 0 < 2 * c * n := by positivity
  have e1 : 0 ≤ e0 := by
    have := Int.floor_le (s / (2 * c * n))
    rw [le_div_iff₀ p0] at this
    exact div_nonneg (by nlinarith) n0.le
  have e2 : e0 ≤ 2 * c := by
    have := (Int.lt_floor_add_one (s / (2 * c * n))).le
    rw [div_le_iff₀ p0] at this
    rw [div_le_iff₀ n0]
    change s ≤ (kk + 1) * (2 * c * n) at this
    nlinarith
  set u : RP F → ℝ := fun w => (t w - 2 * c * kk - e0) / 2
  have us : ∑ w, u w = 0 := by
    have : ∑ w, u w = (s - n * (2 * c * kk) - n * e0) / 2 := by
      simp only [u, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    rw [this, show n * e0 = s - 2 * c * kk * n from mul_div_cancel₀ _ n0.ne']
    ring
  obtain ⟨q, hq⟩ := C2 _ (abI_idl_of_sum_eq_zero u us)
  have bq : ∀ w, |Real.log |reE w q.val| + u w| ≤ R := fun w => by
    have b := (norm_le_pi_norm _ w).trans (hR _ hq)
    have ee : ((((principalIdele₂ F q * expIdele₂ u).1.1 w : ℝˣ)) : ℝ) = reE w q.val * Real.exp (u w) := rfl
    simp only [ee, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs] at b
    rwa [Real.log_mul (abs_ne_zero.2 ((map_ne_zero _).2 q.ne_zero)) (Real.exp_ne_zero _), Real.log_exp] at b
  refine ⟨Q.rat (sc Q q * d0⁻¹) * aD F c ^ (-kk), (mem_Gam Q c _).2 ⟨_, _, rfl⟩, ?_⟩
  have re : Q.rat (sc Q q * d0⁻¹) * aD F c ^ (-kk) * x = Q.rat (sc Q q) * (aD F c ^ (-kk) * x1) := by
    rw [map_mul, mul_assoc (Q.rat (sc Q q)), ← centralGenerator_zpow_mul_comm c (-kk) (Q.rat d0⁻¹)]
    simp only [x1, mul_assoc]
  rw [re]
  refine ⟨⟨_, ?_, ofAdd_toAdd _⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by
      have := (norm_nonneg _).trans (hR _ hq); positivity)]
    intro w
    rw [fst_mul, fst_mul, rat_sc_fst, centralGenerator_zpow_fst, Real.norm_eq_abs]
    have b := abs_le.1 (bq w)
    have hu : u w = (t w - 2 * c * kk - e0) / 2 := rfl
    have ht : x1.1.toAdd w = t w := rfl
    rw [ht, abs_le]
    push_cast
    constructor <;> nlinarith [b.1, b.2]
  · show (Q.rat (sc Q q)).2 * ((aD F c ^ (-kk)).2 * x1.2) ∈ S
    rw [snd_centralGenerator_zpow_eq_one, one_mul, x12, rat_sc_snd]
    refine Set.mul_mem_mul ⟨_, hq, ?_⟩ (Set.mul_mem_mul hy hk)
    simp [expIdele₂]
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Quaternion Classical Topology Pointwise
open NumberField Matrix Filter MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ reE abI adelicDet principalIdele₂ IdeleGroup₃)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
open QuaternionJacquetLanglands.Lat
section forms
variable {Γ : Type} [Group Γ] (Δ : Subgroup Γ) (R : Type) [CommRing R] [TopologicalSpace Γ]
omit [TopologicalSpace Γ] in
theorem formsOfLevel_antitone₂ {K L : Subgroup Γ} (h : L ≤ K) : FormsOfLevel₃ Δ R K ≤ FormsOfLevel₃ Δ R L :=
  fun _ hf => ⟨hf.1, fun k hk => hf.2 k (h hk)⟩
theorem exists_open_level_of_mem_formsOfOpenLevel {f : Γ → R} (hf : f ∈ FormsOfOpenLevel Δ R) : ∃ K : Subgroup Γ, IsOpen (K : Set Γ) ∧ f ∈ FormsOfLevel₃ Δ R K := by
  let S : Submodule R (Γ → R) :=
    { carrier := {f | ∃ K : Subgroup Γ, IsOpen (K : Set Γ) ∧ f ∈ FormsOfLevel₃ Δ R K}
      add_mem' := fun {a b} ⟨K, hK, ha⟩ ⟨L, hL, hb⟩ => ⟨K ⊓ L, hK.inter hL,
        add_mem (formsOfLevel_antitone₂ Δ R inf_le_left ha) (formsOfLevel_antitone₂ Δ R inf_le_right hb)⟩
      zero_mem' := ⟨⊤, isOpen_univ, zero_mem _⟩
      smul_mem' := fun c f ⟨K, hK, h⟩ => ⟨K, hK, Submodule.smul_mem _ c h⟩ }
  have : FormsOfOpenLevel Δ R ≤ S := iSup₂_le fun K hK f hf => ⟨K, hK, hf⟩
  exact this hf
variable [IsTopologicalGroup Γ]
theorem sk_lc {K : Subgroup Γ} (hK : IsOpen (K : Set Γ)) {f : Γ → R} (hf : f ∈ FormsOfLevel₃ Δ R K) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_exists_open f).2 fun x => ⟨(x⁻¹ * ·) ⁻¹' K, hK.preimage (continuous_const.mul continuous_id),
    by simp, fun y hy => by
      have := hf.2 _ hy x
      rw [mul_inv_cancel_left] at this
      exact this⟩
theorem rt_mem_SF {f : Γ → R} (hf : f ∈ FormsOfOpenLevel Δ R) (g : Γ) : SymplecticTransfer.rt g f ∈ FormsOfOpenLevel Δ R := by
  obtain ⟨K, hK, h⟩ := exists_open_level_of_mem_formsOfOpenLevel Δ R hf
  let L : Subgroup Γ := K.comap (MulAut.conj g⁻¹).toMonoidHom
  have hL : IsOpen (L : Set Γ) := hK.preimage (by
    show Continuous fun x => g⁻¹ * x * (g⁻¹)⁻¹
    fun_prop)
  have : SymplecticTransfer.rt g f ∈ FormsOfLevel₃ Δ R L := ⟨fun γ hγ x => by
    show f (γ * x * g) = f (x * g)
    rw [mul_assoc]; exact h.1 γ hγ _, fun k hk x => by
    show f (x * k * g) = f (x * g)
    have := h.2 _ hk (x * g)
    rw [← this]
    congr 1
    show x * k * g = x * g * (g⁻¹ * k * (g⁻¹)⁻¹)
    group⟩
  exact (le_iSup₂_of_le (f := fun K (_ : K ∈ {K : Subgroup Γ | IsOpen (K : Set Γ)}) => FormsOfLevel₃ Δ R K) L hL le_rfl) this
end forms
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (Q : Quat F)
theorem u_inj : Function.Injective Q.u := fun a b h => by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
  have : Nontrivial (FiniteAdeles₄ F) := (AutomorphicRepresentationsGL.ev (⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP
    (RingOfIntegers.not_isField F)⟩ : Pl F)).domain_nontrivial
  exact Units.ext (Q.ι.toRingHom.injective (congrArg Units.val h))
theorem mem_lattice_iff_existsUnique_unit_mul_zpow (hA : Alg) {c : ℝ} (hc : 0 < c) (g : RealCenterTimesFiniteGL2 F) :
    g ∈ Q.Gam c ↔ ∃! p : Q.Dˣ × ℤ, g = Q.rat p.1 * aD F c ^ p.2 := by
  refine ⟨fun h => ?_, fun ⟨p, e, _⟩ => (mem_Gam Q c g).2 ⟨p.1, p.2, e⟩⟩
  obtain ⟨d, k, rfl⟩ := (mem_Gam Q c g).1 h
  refine ⟨(d, k), rfl, fun p hp => ?_⟩
  have h2 := congrArg Prod.snd hp
  simp only [Prod.snd_mul, snd_centralGenerator_zpow_eq_one, mul_one, rat_snd] at h2
  have h1 := congrArg nH hp
  rw [nH_rat_mul_aD_zpow Q hA, nH_rat_mul_aD_zpow Q hA] at h1
  have n0 := (card_pos (F := F)).ne'
  have : (k : ℝ) = p.2 := mul_left_cancel₀ (mul_ne_zero two_ne_zero hc.ne') (mul_right_cancel₀ n0 h1)
  exact Prod.ext (u_inj Q h2).symm (by exact_mod_cast this.symm)
theorem cntQ (c : ℝ) : Countable (Q.Gam c) := by
  have : Module.Finite F Q.D := Module.finite_of_finrank_pos (by rw [Q.dim]; norm_num)
  have : Countable Q.D := (Module.finBasis F Q.D).equivFun.injective.countable
  have : Countable Q.Dˣ := Units.val_injective.countable
  have s : (Q.Gam c : Set (RealCenterTimesFiniteGL2 F)) ⊆ Set.range fun p : Q.Dˣ × ℤ => Q.rat p.1 * aD F c ^ p.2 := fun g h =>
    let ⟨d, k, e⟩ := (mem_Gam Q c g).1 h
    ⟨(d, k), e.symm⟩
  exact ((Set.countable_range _).mono s).to_subtype
theorem fdQ (hA : Alg) (hC : Cls) {c : ℝ} (hc : 0 < c) : ∃ D : Set (RealCenterTimesFiniteGL2 F), MeasurableSet D ∧
    (∃ A, IsCompact A ∧ D ⊆ A) ∧ ∀ μ, IsFundamentalDomain (Q.Gam c) D μ := by
  have lg := locallyCompactGroup_quaternion_adelic (F := F)
  have := cntQ Q c
  have : DiscreteTopology (Q.Gam c) := SymplecticTransfer.disc_of_inter fun A h => fin_inter Q hA hC hc h
  obtain ⟨A, cA, hA'⟩ := cocpt Q hC hc
  obtain ⟨D, hDm, hDA, hfd⟩ := UnitaryTraceComparison.AdelicTopologyLemmas.exists_fd (Q.Gam c) cA.measurableSet hA'
  exact ⟨D, hDm, ⟨A, cA, hDA⟩, hfd⟩
theorem quaternion_lattice_cocompact_of_classFinite : Alg → Cls → QuaternionUnitsCocompactLattice := fun hA hC F _ _ _ Q => by
  have lg := locallyCompactGroup_quaternion_adelic (F := F)
  have := cntQ Q 1
  obtain ⟨D, -, ⟨A, cA, hDA⟩, hfd⟩ := fdQ Q hA hC (c := 1) one_pos
  exact ⟨lg, fun μ _ => SimpleTraceFormula.DivisionAlgebraAdeles.of_fd cA hDA hfd μ, fun c hc => ⟨cntQ Q c,
    fun A h => fin_inter Q hA hC hc h, mem_lattice_iff_existsUnique_unit_mul_zpow Q hA hc, fdQ Q hA hC hc⟩⟩
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Quaternion Classical Topology Pointwise
open NumberField Matrix Filter MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ reE abI adelicDet principalIdele₂ IdeleGroup₃)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
open QuaternionJacquetLanglands.Lat
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (Q : Quat F)
theorem continuous_of_mem_formsOfOpenLevel {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ FormsOfOpenLevel Q.Γ ℂ) : Continuous f := by
  obtain ⟨K, hK, h⟩ := exists_open_level_of_mem_formsOfOpenLevel Q.Γ ℂ hf
  exact (sk_lc Q.Γ ℂ hK h).continuous
theorem formsOfOpenLevel_apply_lattice_smul {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ FormsOfOpenLevel Q.Γ ℂ) (c : ℝ) (γ : Q.Gam c) (x : RealCenterTimesFiniteGL2 F) : f (γ • x).2 = f x.2 := by
  obtain ⟨K, -, h⟩ := exists_open_level_of_mem_formsOfOpenLevel Q.Γ ℂ hf
  obtain ⟨d, k, e⟩ := (mem_Gam Q c _).1 γ.2
  have e2 : (γ.1).2 = Q.u d := by rw [e, Prod.snd_mul, snd_centralGenerator_zpow_eq_one, mul_one, rat_snd]
  show f ((γ.1).2 * x.2) = _
  rw [e2]
  exact h.1 _ ⟨d, rfl⟩ _
section int
variable [SimpleTraceFormula.LG (RealCenterTimesFiniteGL2 F)] {c : ℝ} [Countable (Q.Gam c)] (μ : Measure (RealCenterTimesFiniteGL2 F)) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] {D : Set (RealCenterTimesFiniteGL2 F)}
theorem setIntegral_right_translate_eq (hDm : MeasurableSet D) (hfd : ∀ μ, IsFundamentalDomain (Q.Gam c) D μ)
    {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ FormsOfOpenLevel Q.Γ ℂ) (g : FiniteAdelicGL2 F) :
    ∫ x in D, SymplecticTransfer.rt g f x.2 ∂μ = ∫ x in D, f x.2 ∂μ := by
  let gh : RealCenterTimesFiniteGL2 F := (1, g)
  let D' : Set (RealCenterTimesFiniteGL2 F) := (· * gh) '' D
  have pre : (· * gh) ⁻¹' D' = D := Set.preimage_image_eq _ (mul_left_injective gh)
  have e := (measurePreserving_mul_right μ gh).setIntegral_preimage_emb
    (Homeomorph.mulRight gh).measurableEmbedding (fun x => f x.2) D'
  rw [pre] at e
  have m' : MeasurableSet D' := (Homeomorph.mulRight gh).measurableEmbedding.measurableSet_image.2 hDm
  have fd' : IsFundamentalDomain (Q.Gam c) D' μ := IsFundamentalDomain.mk' m'.nullMeasurableSet fun y => by
    have st := SimpleTraceFormula.Soft.strict (Q.Gam c) D hfd (y * gh⁻¹)
    have cv : ∀ γ : Q.Gam c, γ • y ∈ D' ↔ γ • (y * gh⁻¹) ∈ D := fun γ => by
      constructor
      · rintro ⟨z, hz, e⟩
        have : γ • (y * gh⁻¹) = z := by
          show γ.1 * (y * gh⁻¹) = z
          rw [← mul_assoc]
          exact mul_inv_eq_of_eq_mul (Eq.symm e)
        rwa [this]
      · intro h
        refine ⟨_, h, ?_⟩
        show γ.1 * (y * gh⁻¹) * gh = γ.1 * y
        group
    simpa only [cv] using st
  have : ∀ x : RealCenterTimesFiniteGL2 F, SymplecticTransfer.rt g f x.2 = f (x * gh).2 := fun x => by
    show f (x.2 * g) = f (x.2 * g)
    rfl
  simp only [this]
  rw [e]
  exact fd'.setIntegral_eq (hfd μ) fun γ x => formsOfOpenLevel_apply_lattice_smul Q hf c γ x
theorem int_pos {A : Set (RealCenterTimesFiniteGL2 F)} (hA : IsCompact A) (hDA : D ⊆ A) (hfd : IsFundamentalDomain (Q.Gam c) D μ)
    {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ FormsOfOpenLevel Q.Γ ℂ) (h0 : ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) (hne : f ≠ 0) :
    0 < (∫ x in D, f x.2 ∂μ).re ∧ (∫ x in D, f x.2 ∂μ).im = 0 := by
  have cf := continuous_of_mem_formsOfOpenLevel Q hf
  let ρ : RealCenterTimesFiniteGL2 F → ℝ := fun x => (f x.2).re
  have cρ : Continuous ρ := Complex.continuous_re.comp (cf.comp continuous_snd)
  have e : ∫ x in D, f x.2 ∂μ = ((∫ x in D, ρ x ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun x => Complex.ext (by simp [ρ]) (by simp [ρ, (h0 _).2]))
  have ip : IntegrableOn ρ D μ := (cρ.continuousOn.integrableOn_compact hA).mono_set hDA
  have pos : 0 < ∫ x in D, ρ x ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (h0 _).1) ip]
    by_contra hz
    have hz : μ (Function.support ρ ∩ D) = 0 := by simpa using hz
    have inv : ∀ γ : Q.Gam c, γ • Function.support ρ = Function.support ρ := fun γ => by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem, Function.mem_support, Function.mem_support]
      simp only [ρ]
      rw [formsOfOpenLevel_apply_lattice_smul Q hf c γ⁻¹ x]
    have z := hfd.measure_zero_of_invariant _ inv hz
    obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
    have : (f g).re ≠ 0 := fun h => hg (Complex.ext h (h0 g).2)
    have op : IsOpen (Function.support ρ) := by
      have : Function.support ρ = ρ ⁻¹' {0}ᶜ := rfl
      rw [this]
      exact isOpen_compl_singleton.preimage cρ
    exact (op.measure_pos μ ⟨(1, g), this⟩).ne' z
  rw [e]
  exact ⟨by simpa using pos, by simp⟩
end int
theorem mean : QuaternionUnitsCocompactLattice → Mean := fun hL F _ _ _ Q => by
  obtain ⟨lg, uh, h⟩ := hL F Q
  obtain ⟨cnt, -, -, D, Dm, ⟨A, Ac, DA⟩, fd⟩ := h 1 one_pos
  let μ : Measure (RealCenterTimesFiniteGL2 F) := Measure.haar
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := uh μ inferInstance
  have hi : ∀ f ∈ FormsOfOpenLevel Q.Γ ℂ, IntegrableOn (fun x : RealCenterTimesFiniteGL2 F => f x.2) D μ := fun f hf =>
    (((continuous_of_mem_formsOfOpenLevel Q hf).comp continuous_snd).continuousOn.integrableOn_compact Ac).mono_set DA
  let m₀ : FormsOfOpenLevel Q.Γ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x in D, f.1 x.2 ∂μ
      map_add' := fun a b => integral_add (hi _ a.2) (hi _ b.2)
      map_smul' := fun c a => integral_const_mul c _ }
  obtain ⟨m, hm⟩ := LinearMap.exists_extend m₀
  have me : ∀ f (hf : f ∈ FormsOfOpenLevel Q.Γ ℂ), m f = ∫ x in D, f x.2 ∂μ := fun f hf =>
    LinearMap.congr_fun hm ⟨f, hf⟩
  refine ⟨m, fun f hf g => ?_, fun f hf h0 hne => ?_⟩
  · rw [me f hf, me _ (rt_mem_SF Q.Γ ℂ hf g)]
    exact setIntegral_right_translate_eq Q μ Dm fd hf g
  · rw [me f hf]
    exact int_pos Q μ Ac DA (fd μ) hf h0 hne
end QuaternionJacquetLanglands
end
end
