import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.ProductTestFunctions
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
section
open scoped NumberField Topology
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Glob
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem sc_of {R : Type} [Field R] (f : K →+* R) (x : Rˣ) (k : ℤ) (hn : 0 < n) {γ : GL (Fin n) K}
    (h : GeneralLinearGroup.map f γ * GeneralLinearGroup.scalar _ x ^ k = 1) :
    ∃ t : K, t ≠ 0 ∧ γ.val = Matrix.diagonal (fun _ => t) ∧ (k = 0 → t = 1) := by
  have h2 : (GeneralLinearGroup.map f γ).val * (Matrix.diagonal fun _ => (x ^ k).val) = 1 := by
    have := congrArg Units.val h
    rw [← map_zpow] at this
    exact this
  have e : ∀ i j, f (γ.val i j) * (x ^ k).val = (1 : Matrix (Fin n) (Fin n) R) i j := fun i j => by
    have := congrFun (congrFun h2 i) j
    rwa [Matrix.mul_diagonal] at this
  have y0 : (x ^ k).val ≠ 0 := (x ^ k).ne_zero
  let i0 : Fin n := ⟨0, hn⟩
  have e0 := e i0 i0
  rw [Matrix.one_apply_eq] at e0
  refine ⟨γ.val i0 i0, fun z => ?_, ?_, fun k0 => ?_⟩
  · rw [z] at e0; simp at e0
  · ext i j
    by_cases hij : i = j
    · subst hij
      have := e i i
      rw [Matrix.one_apply_eq, ← e0] at this
      simpa using f.injective (mul_right_cancel₀ y0 this)
    · have := e i j
      rw [Matrix.one_apply_ne hij] at this
      have := (mul_eq_zero.1 this).resolve_right y0
      simpa [hij] using f.injective (this.trans (map_zero f).symm)
  · subst k0
    simp only [zpow_zero, Units.val_one, mul_one] at e0
    exact f.injective (e0.trans (map_one f).symm)
theorem del_one (hn : 0 < n) {c : ℝ} (hc : 0 < c) {S : Finset (Pl K)} {δ : GA K (Fin n)} (h : δ ∈ Gam K n c)
    (h1 : δ.1 = 1) (hK : ∀ w ∉ S, cp w δ.2 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (hW : ∀ w ∈ S, cp w δ.2 ∈ GLUniformizerDomain w n) : δ = 1 := by
  obtain ⟨⟨γ, k⟩, rfl⟩ := Soft.mem_Gam.1 h
  have key : ∃ t : K, t ≠ 0 ∧ γ.val = Matrix.diagonal (fun _ => t) ∧ (k = 0 → t = 1) := by
    obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
    by_cases hw : w.IsReal
    · have := congrFun (congrArg (·.1) h1) ⟨w, hw⟩
      exact sc_of (AutomorphicRepresentationsGL.reE ⟨w, hw⟩) (Units.mk0 (Real.exp c) (Real.exp_ne_zero c)) k hn this
    · have hw' := NumberField.InfinitePlace.not_isReal_iff_isComplex.1 hw
      have := congrFun (congrArg (·.2) h1) ⟨w, hw'⟩
      exact sc_of (AutomorphicRepresentationsGL.coE ⟨w, hw'⟩) (Units.mk0 (Complex.exp c) (Complex.exp_ne_zero c)) k hn this
  obtain ⟨t, t0, hd, ht⟩ := key
  set δ := rationalToAdelicGL₄ K (Fin n) γ * scA (aI c) ^ k with hδ
  have h2 : δ.2 = GeneralLinearGroup.map (algebraMap K (FiniteAdeles₄ K)) γ := by
    have : (scA (aI c) ^ k : GA K (Fin n)).2 = 1 := by
      have e := map_zpow (MonoidHom.snd _ _ : GA K (Fin n) →* GF K n) (scA (aI c)) k
      have o : (scA (aI c) : GA K (Fin n)).2 = 1 := map_one _
      exact e.trans (by show (scA (aI c) : GA K (Fin n)).2 ^ k = 1; rw [o, _root_.one_zpow])
    rw [hδ, Prod.snd_mul, this, mul_one]; rfl
  have nm : ∀ w, ‖(cp w δ.2).val.det‖ = 1 := fun w => by
    by_cases hw : w ∈ S
    · set T := ev w (algebraMap K (FiniteAdeles₄ K) t) with hT
      have T0 : T ≠ 0 := map_ne_zero ((ev w).comp (algebraMap K (FiniteAdeles₄ K))) |>.2 t0
      have v : (cp w δ.2).val = Matrix.diagonal fun _ => T := by
        rw [h2]
        refine Matrix.ext fun i j => ?_
        show ev w (algebraMap K (FiniteAdeles₄ K) (γ.val i j)) = _
        rw [hd]
        by_cases hij : i = j
        · subst hij; simp [hT]
        · simp [hij]
      have dt : ‖(cp w δ.2).val.det‖ = ‖T‖ ^ n := by rw [v]; simp
      obtain ⟨m, hm⟩ := SymplecticTransfer.exists_norm_zpow T0
      obtain ⟨a, b⟩ := (SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff hn).1 (hW w hw)
      have hq := SymplecticTransfer.one_lt_residueCard₇ w
      have e := (SupercuspidalOrbitalVanishing.norm_det_eq_zpow_detValuation (cp w δ.2)).symm.trans dt
      rw [hm, ← zpow_natCast, ← _root_.zpow_mul, zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ w) hq.ne'] at e
      have n0 : (0 : ℤ) < n := by exact_mod_cast hn
      have m0 : m = 0 := by
        rcases lt_trichotomy m 0 with l | l | l
        · nlinarith
        · exact l
        · nlinarith
      rw [dt, hm, m0]; simp
    · exact SymplecticTransfer.norm_det_integralGLSubgroup (hK w hw)
  have ab : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet δ) = 1 := by
    rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod]
    have e : AutomorphicRepresentationsGL.abF (AutomorphicRepresentationsGL.adelicDet δ).2 = 1 := by
      refine (finprod_congr fun v => ?_).trans finprod_one
      have := nm v
      rw [← this]
      exact congrArg norm (RingHom.map_det (ev v) δ.2.val)
    rw [e]
    simp [AutomorphicRepresentationsGL.adelicDet, h1]
  have tg := Soft.tG_ratG_mul_scA_zpow (K := K) hn c (γ, k)
  rw [← hδ, AutomorphicRepresentationsGL.tG, ab, Real.log_one, zero_div] at tg
  have k0 : k = 0 := by
    have := mul_eq_zero.1 tg.symm
    rcases this with a | a
    · exact_mod_cast a
    · exact absurd a hc.ne'
  have g1 : γ = 1 := Units.ext (by rw [hd, ht k0]; simp)
  rw [hδ, g1, k0]; simp
end SimpleTraceFormula.Glob
end
end
section
open scoped NumberField Topology ComplexConjugate
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Glob
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Classical in
def In (S : Finset (Pl K)) (g : GF K n) : ℂ := if ∀ w ∉ S, cp w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) then 1 else 0
def FiniteTestFunction (S : Finset (Pl K)) (f : ∀ v : Pl K, GLv (Fin n) v → ℂ) (g : GF K n) : ℂ := In S g * ∏ w ∈ S, f w (cp w g)
theorem component_awayFrom_eq_one {S : Finset (Pl K)} (k : FiniteAdelicGLAwayFrom₂ n S) {w} (hw : w ∈ S) : cp w k.1 = 1 := by
  have := k.2
  simp only [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf] at this
  exact this w hw
theorem one_e {S : Finset (Pl K)} {e} (he : IsSpl (n := n) S e) (g) : one S (e g).1 = In S g := by
  unfold one In
  congr 1
  refine propext ⟨fun h w hw => ?_, fun h w => ?_⟩
  · rw [← (he g).2 w hw]; exact h w
  · by_cases hw : w ∈ S
    · rw [component_awayFrom_eq_one _ hw]; exact one_mem _
    · rw [(he g).2 w hw]; exact h w hw
theorem finiteTestFunction_isLocallyConstantCompactSupport (sf : Soft K n) {S : Finset (Pl K)} {f : ∀ v : Pl K, GLv (Fin n) v → ℂ} (hf : ∀ w ∈ S, IsLocallyConstantCompactSupport₂ (f w)) :
    IsLocallyConstantCompactSupport₂ (FiniteTestFunction S f) := by
  have := sf.lgF
  obtain ⟨e, he⟩ := sf.spl S
  let P : (∀ v : S, GLv (Fin n) v.1) → ℂ := fun y => ∏ w : S, f w.1 (y w)
  have eq : FiniteTestFunction S f = fun g => one S (e g).1 * P (e g).2 := funext fun g => by
    rw [one_e he, FiniteTestFunction, ← Finset.prod_coe_sort]
    exact congrArg _ (Finset.prod_congr rfl fun w _ => congrArg _ ((he g).1 w).symm)
  have lP : IsLocallyConstant P := by
    have : ∀ s : Finset S, IsLocallyConstant fun y : ∀ v : S, GLv (Fin n) v.1 => ∏ w ∈ s, f w.1 (y w) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact IsLocallyConstant.const 1
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact ((hf a.1 a.2).1.comp_continuous (continuous_apply a)).mul ih
    exact this _
  have cP : IsCompact (Set.pi Set.univ fun w : S => tsupport (f w.1)) := isCompact_univ_pi fun w => (hf w.1 w.2).2
  have c1 := sf.one_locConstCompact S
  rw [eq]
  refine ⟨(c1.1.comp_continuous (continuous_fst.comp e.continuous)).mul (lP.comp_continuous (continuous_snd.comp e.continuous)), ?_⟩
  refine HasCompactSupport.intro ((c1.2.prod cP).image e.symm.continuous) fun x hx => not_not.1 fun nz => hx ?_
  have ⟨a, b⟩ := mul_ne_zero_iff.1 nz
  exact ⟨e x, ⟨subset_tsupport _ a, fun w _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 b w (Finset.mem_univ _))⟩, e.toMulEquiv.symm_apply_apply x⟩
section bump
theorem exists_ne_zero_of_convolution_ne_zero₂ {G : Type} [Group G] [MeasurableSpace G] {m : Measure G} {a b : G → ℂ} {x : G} (h : cv m a b x ≠ 0) :
    ∃ y, a y ≠ 0 ∧ b (y⁻¹ * x) ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h (integral_eq_zero_of_ae (.of_forall fun y => ?_))
  show a y * b (y⁻¹ * x) = 0
  by_cases e : a y = 0
  · simp [e]
  · simp [hn y e]
variable [LG (ArchimedeanGL₄ K n)]
theorem ex_A (sf : Soft K n) (m : Measure (ArchimedeanGL₄ K n)) [IsTwoSidedHaarMeasure m] (hn : 0 < n) {c : ℝ} (hc : 0 < c) {Q : Set (GF K n)}
    (hQ : IsCompact Q) : ∃ A, TensorTestFunction.T4 m A ∧ A 1 ≠ 0 ∧ ∀ δ ∈ Gam K n c, δ.2 ∈ Q → A δ.1 ≠ 0 → δ.1 = 1 := by
  obtain ⟨Q₁, h₁, n₁⟩ := exists_compact_mem_nhds (1 : ArchimedeanGL₄ K n)
  have fin := sf.disc hn c hc (Q₁ ×ˢ Q : Set (GA K (Fin n))) (h₁.prod hQ)
  let B : Set (ArchimedeanGL₄ K n) := (Prod.fst '' ((Q₁ ×ˢ Q : Set (GA K (Fin n))) ∩ Gam K n c)) \ {1}
  have Bf : B.Finite := (fin.image _).subset Set.sdiff_subset
  have U : Q₁ ∩ Bᶜ ∈ 𝓝 (1 : ArchimedeanGL₄ K n) := inter_mem n₁ (Bf.isClosed.isOpen_compl.mem_nhds (by simp [B]))
  have tt : Tendsto (fun p : ArchimedeanGL₄ K n × ArchimedeanGL₄ K n => p.1⁻¹ * p.2) (𝓝 (1, 1)) (𝓝 1) := by
    have : Continuous (fun p : ArchimedeanGL₄ K n × ArchimedeanGL₄ K n => p.1⁻¹ * p.2) := continuous_fst.inv.mul continuous_snd
    simpa using this.tendsto (1, 1)
  obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1 (tt U)
  obtain ⟨V, oV, oneV, VV⟩ := exists_open_nhds_one_mul_subset (inter_mem hu hw)
  obtain ⟨a, sa, ha, pos, a1⟩ := sf.bump V (oV.mem_nhds oneV)
  have ca := (sf.smoothInverse a sa).1
  have mul : ∀ p, cv m a a p ≠ 0 → p ∈ u ∩ w := fun p h => by
    obtain ⟨z, h1, h2⟩ := exists_ne_zero_of_convolution_ne_zero₂ h
    have := VV (Set.mul_mem_mul (ha h1) (ha h2))
    simpa using this
  obtain ⟨cH, sH⟩ := TensorTestFunction.continuous_hasCompactSupport_convolution m ca sa.1 ca sa.1
  have H1 : cv m a a 1 ≠ 0 := by
    let r : ArchimedeanGL₄ K n → ℝ := fun y => (a y).re * (a y⁻¹).re
    have cr : Continuous r := (Complex.continuous_re.comp ca).mul (Complex.continuous_re.comp (ca.comp continuous_inv))
    have sr : HasCompactSupport r := (HasCompactSupport.comp_left sa.1 Complex.zero_re).mul_right
    have ps : 0 < ∫ y, r y ∂m := cr.integral_pos_of_hasCompactSupport_nonneg_nonzero sr
      (fun y => mul_nonneg (pos y).1 (pos y⁻¹).1) (x := 1) (by simp [r, a1])
    have e : cv m a a 1 = ((∫ y, r y ∂m : ℝ) : ℂ) := by
      rw [cv, ← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun y => ?_)
      show a y * a (y⁻¹ * 1) = ((r y : ℝ) : ℂ)
      rw [mul_one]
      apply Complex.ext <;> simp [r, (pos y).2, (pos y⁻¹).2]
    rw [e]; exact_mod_cast ps.ne'
  have A1 : cv m (adj (cv m a a)) (cv m a a) 1 ≠ 0 := by
    let r : ArchimedeanGL₄ K n → ℝ := fun y => ‖cv m a a y⁻¹‖ ^ 2
    have cr : Continuous r := ((cH.comp continuous_inv).norm).pow 2
    have sr : HasCompactSupport r := by
      have s1 : HasCompactSupport fun y => cv m a a y⁻¹ := sH.comp_homeomorph (Homeomorph.inv _)
      exact (HasCompactSupport.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) s1 (by simp))
    have ps : 0 < ∫ y, r y ∂m := cr.integral_pos_of_hasCompactSupport_nonneg_nonzero sr
      (fun y => by positivity) (x := 1) (by simpa [r] using H1)
    have e : cv m (adj (cv m a a)) (cv m a a) 1 = ((∫ y, r y ∂m : ℝ) : ℂ) := by
      rw [cv, ← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun y => ?_)
      show conj (cv m a a y⁻¹) * cv m a a (y⁻¹ * 1) = ((r y : ℝ) : ℂ)
      rw [mul_one, Complex.conj_mul']
      simp [r]
    rw [e]; exact_mod_cast ps.ne'
  refine ⟨_, TensorTestFunction.T4.ex sf m sa, A1, fun δ hδ hq hA => ?_⟩
  obtain ⟨y, h1, h2⟩ := exists_ne_zero_of_convolution_ne_zero₂ hA
  have p1 : y⁻¹ ∈ u ∩ w := mul _ fun z => h1 (by simp [adj, z])
  have p2 := mul _ h2
  have hU : (y⁻¹)⁻¹ * (y⁻¹ * δ.1) ∈ Q₁ ∩ Bᶜ := huw (Set.mk_mem_prod p1.1 p2.2)
  rw [inv_inv, mul_inv_cancel_left] at hU
  by_contra ne
  exact hU.2 ⟨⟨δ, ⟨⟨hU.1, hq⟩, hδ⟩, rfl⟩, ne⟩
end bump
section ker
variable {S : Finset (Pl K)} {f : ∀ v : Pl K, GLv (Fin n) v → ℂ}
theorem Fg_supp {g : GF K n} (h : FiniteTestFunction S f g ≠ 0) (w) : (w ∉ S → cp w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) ∧ (w ∈ S → f w (cp w g) ≠ 0) := by
  have ⟨a, b⟩ := mul_ne_zero_iff.1 h
  refine ⟨fun hw => ?_, fun hw => Finset.prod_ne_zero_iff.1 b w hw⟩
  by_contra n
  exact a (if_neg fun h => n (h w hw))
theorem automorphicKernel_one_one_eq (hn : 0 < n) {c : ℝ} (hc : 0 < c) {A : ArchimedeanGL₄ K n → ℂ} (hW : ∀ w ∈ S, ∀ g, f w g ≠ 0 → g ∈ GLUniformizerDomain w n)
    (hA : ∀ δ ∈ Gam K n c, δ.2 ∈ tsupport (FiniteTestFunction S f) → A δ.1 ≠ 0 → δ.1 = 1) :
    AutomorphicKernel (Gam K n c) (fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2) 1 1 = A 1 * FiniteTestFunction S f 1 := by
  refine (tsum_eq_single (1 : Gam K n c) fun δ hδ => ?_).trans (by simp)
  by_contra ne
  simp only [inv_one, one_mul, mul_one] at ne
  have ⟨a, b⟩ := mul_ne_zero_iff.1 ne
  have d1 := hA δ.1 δ.2 (subset_tsupport _ b) a
  exact hδ (Subtype.ext (del_one hn hc (S := S) δ.2 d1 (fun w hw => (Fg_supp b w).1 hw)
    fun w hw => hW w hw _ ((Fg_supp b w).2 hw)))
end ker
end SimpleTraceFormula.Glob
end
end
section
open scoped NumberField Topology ComplexConjugate
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Glob
section abs
open TensorTestFunction LocalHarmonicAnalysis
variable {H G G' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G'] (e : H ≃ₜ* G × G')
  {μ : Measure H} [IsTwoSidedHaarMeasure μ] {m : Measure G} [IsTwoSidedHaarMeasure m] {m' : Measure G'} [IsTwoSidedHaarMeasure m']
theorem loc_ne (fac : TraceClassFactorisation) (td : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G') (hm : μ.map e = m.prod m') (π : UnitaryContinuousRep H) {V} (hV : π.IrrSub V)
    {ρ : Rp G'} {φ : ρ.Y →ₗ[ℂ] π.E} (g : ρ.Good) (ad : SymplecticTransfer.Admis ρ.π) (φ0 : φ ≠ 0) (iV : ∀ y, φ y ∈ V)
    (it : ∀ g y, φ (ρ.π g y) = π.ρ (j2 e g) (φ y)) {a : H → ℂ} (ca : Continuous a) (sa : HasCompactSupport a)
    {f : G' → ℂ} (lf : IsLocallyConstantCompactSupport₂ f) (hs : ∀ x, a x = a (j1 e (e x).1) * f (e x).2) {z} (hz : z ∈ V)
    (h : Op π μ a z ≠ 0) : opR m' ρ f ≠ 0 := by
  intro o
  have k := ((fac H G G' m' (j1 e) (j2 e) (generates_factorInclusions e) td π V hV ρ φ g ad φ0 iV it).2.1 f lf).1 o
  have eq : a = tp e (fun p => a (j1 e p)) f := funext hs
  have c1 : Continuous fun p => a (j1 e p) := ca.comp (j1_cont e)
  have s1 : HasCompactSupport fun p => a (j1 e p) := by
    refine HasCompactSupport.intro (sa.image (continuous_fst.comp e.continuous)) fun p hp => not_not.1 fun nz => hp ?_
    exact ⟨j1 e p, subset_tsupport _ nz, congrArg Prod.fst (e.toMulEquiv.apply_symm_apply (p, 1))⟩
  have i1 := c1.integrable_of_hasCompactSupport (μ := m) s1
  have i2 : Integrable f m' := lf.1.continuous.integrable_of_hasCompactSupport lf.2
  have t := integratedOperator_tensorTestFunction e hm π i1 i2
  rw [← eq] at t
  rw [t, ContinuousLinearMap.mul_apply] at h
  exact h (by rw [show Op (π.comp (j2 e) (j2_cont e)) m' f z = 0 from k z hz, map_zero])
end abs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cp_jF_self₂ (v : Pl K) (g : GLv (Fin n) v) : cp v (finitePlaceEmbeddingGL v g).2 = g := AutomorphicRepresentationsGL.Loc.cp_jF_snd v g
theorem cp_jF_of_ne {v w : Pl K} (h : w ≠ v) (g : GLv (Fin n) v) : cp w (finitePlaceEmbeddingGL v g).2 = 1 := AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h g
theorem ex_E (sf : Soft K n) (v : Pl K) : ∃ E : GA K (Fin n) ≃ₜ* (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n {v}) × GLv (Fin n) v,
    (∀ x, (E x).2 = cp v x.2) ∧ (∀ x, (E x).1.1 = x.1) ∧ (∀ x, ∀ w, w ≠ v → cp w (E x).1.2.1 = cp w x.2) ∧
    ∀ p b, E.symm (p, b) = ((p.1, p.2.1) : GA K (Fin n)) * finitePlaceEmbeddingGL v b := by
  have := sf.lgA
  obtain ⟨e, he⟩ := sf.spl {v}
  have mv : v ∈ ({v} : Finset (Pl K)) := Finset.mem_singleton_self v
  have nv : ∀ w, w ≠ v → w ∉ ({v} : Finset (Pl K)) := fun w h => by simpa using h
  have sv : ∀ g, (e g).2 ⟨v, mv⟩ = cp v g := fun g => (he g).1 ⟨v, mv⟩
  let E0 : GA K (Fin n) ≃* (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n {v}) × GLv (Fin n) v :=
    { toFun := fun x => ((x.1, (e x.2).1), (e x.2).2 ⟨v, mv⟩)
      invFun := fun p => ((p.1.1, p.1.2.1) : GA K (Fin n)) * finitePlaceEmbeddingGL v p.2
      left_inv := fun x => by
        refine Prod.ext (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) (sf.ext _ _ fun w => ?_)
        show cp w ((e x.2).1.1 * (finitePlaceEmbeddingGL v _).2) = _
        rw [map_mul]
        by_cases hw : w = v
        · subst hw
          rw [component_awayFrom_eq_one _ mv, cp_jF_self₂, one_mul]; exact sv _
        · rw [cp_jF_of_ne hw, mul_one, (he x.2).2 w (nv w hw)]
      right_inv := fun p => by
        obtain ⟨⟨a, b⟩, c⟩ := p
        have c1 : ∀ w, w ≠ v → cp w (b.1 * (finitePlaceEmbeddingGL v c).2) = cp w b.1 := fun w hw => by
          rw [map_mul, cp_jF_of_ne hw, mul_one]
        have c2 : cp v (b.1 * (finitePlaceEmbeddingGL v c).2) = c := by rw [map_mul, cp_jF_self₂, component_awayFrom_eq_one _ mv, one_mul]
        refine Prod.ext (Prod.ext (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) (Subtype.ext (sf.ext _ _ fun w => ?_))) ?_
        · show cp w (e (b.1 * (finitePlaceEmbeddingGL v c).2)).1.1 = _
          by_cases hw : w = v
          · subst hw; rw [component_awayFrom_eq_one _ mv, component_awayFrom_eq_one _ mv]
          · rw [(he _).2 w (nv w hw), c1 w hw]
        · show (e (b.1 * (finitePlaceEmbeddingGL v c).2)).2 ⟨v, mv⟩ = c
          rw [sv, c2]
      map_mul' := fun x y => by
        simp only [Prod.snd_mul, map_mul]; rfl }
  let E : GA K (Fin n) ≃ₜ* (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n {v}) × GLv (Fin n) v :=
    { E0 with
      continuous_toFun := (continuous_fst.prodMk ((continuous_fst.comp e.continuous).comp continuous_snd)).prodMk
        ((continuous_apply _).comp (continuous_snd.comp (e.continuous.comp continuous_snd)))
      continuous_invFun := (continuous_fst.fst.prodMk (continuous_subtype_val.comp continuous_fst.snd)).mul
        ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v).comp continuous_snd) }
  refine ⟨E, fun x => sv _, fun x => rfl, fun x w hw => (he x.2).2 w (nv w hw), fun p b => rfl⟩
variable {S : Finset (Pl K)} {f : ∀ v : Pl K, GLv (Fin n) v → ℂ}
theorem In_congr {g g' : GF K n} (h : ∀ w ∉ S, cp w g' ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ↔ cp w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) :
    In S g' = In S g := by
  unfold In
  congr 1
  exact propext (forall_congr' fun w => imp_congr_right fun hw => h w hw)
theorem Fg_split {v : Pl K} (hv : v ∈ S) {g g' : GF K n} (h : ∀ w, w ≠ v → cp w g' = cp w g) (h1 : cp v g' = 1)
    (f1 : f v 1 = 1) : FiniteTestFunction S f g = FiniteTestFunction S f g' * f v (cp v g) := by
  classical
  have i : In S g' = In S g := In_congr fun w hw => by
    rw [h w fun e => hw (e ▸ hv)]
  have p : ∏ w ∈ S.erase v, f w (cp w g') = ∏ w ∈ S.erase v, f w (cp w g) :=
    Finset.prod_congr rfl fun w hw => by rw [h w (Finset.ne_of_mem_erase hw)]
  simp only [FiniteTestFunction, ← Finset.mul_prod_erase S _ hv, i, p, h1, f1]
  ring
theorem Fg_left {k : FiniteAdelicGLAwayFrom₂ n S} (hk : one S k = 1) (g : GF K n) : FiniteTestFunction S f (k.1⁻¹ * g) = FiniteTestFunction S f g := by
  have hk' : ∀ w, cp w k.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
    by_contra nn
    simp [one, nn] at hk
  have i : In S (k.1⁻¹ * g) = In S g := In_congr fun w hw => by
    rw [map_mul, map_inv]
    exact Subgroup.mul_mem_cancel_left _ (inv_mem (hk' w))
  simp only [FiniteTestFunction, i]
  refine congrArg _ (Finset.prod_congr rfl fun w hw => ?_)
  rw [map_mul, map_inv, component_awayFrom_eq_one k hw, inv_one, one_mul]
theorem Fg_cusp (sf : Soft K n) {A : ArchimedeanGL₄ K n → ℂ} {v : Pl K} (hv : v ∈ S) (h : CuspLoc (f v))
    (c : Continuous fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2)
    (s : HasCompactSupport fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2) :
    CuspFn (AdelicUnipotentRadicals K n) fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2 := by
  classical
  let ψ : GA K (Fin n) → ℂ := fun g => A g.1 * (In S g.2 * ∏ w ∈ S.erase v, f w (cp w g.2))
  have e : (fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2) = fun g => ψ g * f v (cp v g.2) := funext fun g => by
    simp only [ψ, FiniteTestFunction, ← Finset.mul_prod_erase S _ hv]
    ring
  rw [e] at c s ⊢
  refine sf.cuspFn v ψ (f v) (fun g x => ?_) h c s
  have c1 : ∀ w, w ≠ v → cp w (g * finitePlaceEmbeddingGL v x).2 = cp w g.2 := fun w hw => by
    rw [Prod.snd_mul, map_mul, cp_jF_of_ne hw, mul_one]
  have i : In S (g * finitePlaceEmbeddingGL v x).2 = In S g.2 := In_congr fun w hw => by rw [c1 w fun e => hw (e ▸ hv)]
  simp only [ψ, i]
  refine congrArg₂ _ (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) (congrArg _ (Finset.prod_congr rfl fun w hw => ?_))
  rw [c1 w (Finset.ne_of_mem_erase hw)]
end SimpleTraceFormula.Glob
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix Polynomial NumberField
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.LocalComponentMaps
theorem conj_aeval {E A A' M : Type} [CommRing E] [Ring A] [Algebra E A] [Ring A'] [Algebra E A'] [Ring M]
    (f : A →+* M) (f' : A' →+* M) (u : M) (hs : ∀ e, u * f (algebraMap E A e) = f' (algebraMap E A' e) * u)
    {a : A} {a' : A'} (h : u * f a = f' a' * u) (p : E[X]) :
    u * f (aeval a p) = f' (aeval a' p) * u := by
  induction p using Polynomial.induction_on with
  | C e => simpa using hs e
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | monomial k e ih =>
    have e1 : (C e * X ^ (k + 1) : E[X]) = C e * X ^ k * X := by ring
    have e2 : aeval a (C e * X ^ k * X : E[X]) = aeval a (C e * X ^ k : E[X]) * a := by rw [map_mul, aeval_X]
    have e3 : aeval a' (C e * X ^ k * X : E[X]) = aeval a' (C e * X ^ k : E[X]) * a' := by rw [map_mul, aeval_X]
    rw [e1, e2, e3, map_mul f, map_mul f', ← mul_assoc, ih, mul_assoc, h, mul_assoc]
theorem conj_gl {E A A' R : Type} {n : ℕ} [CommRing E] [Ring A] [Algebra E A] [Ring A'] [Algebra E A'] [CommRing R]
    (f : A →+* Matrix (Fin n) (Fin n) R) (f' : A' →+* Matrix (Fin n) (Fin n) R) (φ : E →+* R)
    (hf : ∀ e, f (algebraMap E A e) = scalar _ (φ e)) (hf' : ∀ e, f' (algebraMap E A' e) = scalar _ (φ e))
    {u X X' Y Y' : GL (Fin n) R} {a : A} {a' : A'} (h : u * X * u⁻¹ = X') (hX : X.val = f a) (hX' : X'.val = f' a')
    (p : E[X]) (hY : Y.val = f (aeval a p)) (hY' : Y'.val = f' (aeval a' p)) : u * Y * u⁻¹ = Y' := by
  rw [mul_inv_eq_iff_eq_mul] at h ⊢
  have h2 := congrArg Units.val h
  simp only [Units.val_mul, hX, hX'] at h2
  refine Units.ext ?_
  simp only [Units.val_mul, hY, hY']
  refine conj_aeval f f' u.val (fun e => ?_) h2 p
  rw [hf, hf']
  exact ((Matrix.scalar_commute (φ e) (fun r => mul_comm _ _) u.val).eq).symm
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
def fI (A : Arch n (E := E) B) (w : CP E) : B →+* Matrix (Fin n) (Fin n) ℂ :=
  if A.φ (A.ix w) = AutomorphicRepresentationsGL.coE w then A.ψ (A.ix w) else ((starRingEnd ℂ).mapMatrix).comp (A.ψ (A.ix w))
theorem iI_val_eq (A : Arch n (E := E) B) (w : CP E) (x : Bˣ) : ((iI A (rationalUnits A x).1).2 w).val = fI A w x.val := by
  unfold fI
  show (if A.φ (A.ix w) = AutomorphicRepresentationsGL.coE w then _ else _ : GL (Fin n) ℂ).val = _
  split_ifs <;> rfl
theorem fI_scalar (A : Arch n (E := E) B) (w : CP E) (a : E) :
    fI A w (algebraMap E B a) = scalar _ (AutomorphicRepresentationsGL.coE w a) := by
  have hm : InfinitePlace.mk (A.φ (A.ix w)) = w.1 := (A.bij.2 w.1).choose_spec
  have hm2 : InfinitePlace.mk (AutomorphicRepresentationsGL.coE w) = w.1 := InfinitePlace.mk_embedding w.1
  unfold fI
  split_ifs with h
  · rw [A.scal, h]
  · rw [RingHom.comp_apply, A.scal]
    rcases InfinitePlace.mk_eq_iff.1 (hm.trans hm2.symm) with e | e
    · exact absurd e h
    · ext i j
      simp [← e, ComplexEmbedding.conjugate_coe_eq, Matrix.diagonal_apply]
      split_ifs <;> simp
def fF {w : Pl E} (ψ : Spl B n w) : B →+* Matrix (Fin n) (Fin n) (Fv E w) :=
  (ψ.toRingEquiv.toRingHom).comp (Algebra.TensorProduct.includeRight (R := E) (A := Fv E w) (B := B)).toRingHom
theorem spl_val (A : Arch n (E := E) B) {w : Pl E} (ψ : Spl B n w) (x : Bˣ) :
    (spl ψ (prB w (rationalUnits A x).2)).val = fF ψ x.val := rfl
theorem fF_algebraMap_eq_scalar {w : Pl E} (ψ : Spl B n w) (a : E) :
    fF ψ (algebraMap E B a) = scalar _ (algebraMap E (Fv E w) a) := by
  have e : ((1 : Fv E w) ⊗ₜ[E] algebraMap E B a) = algebraMap (Fv E w) (LocalAlgebraAt B w) (algebraMap E (Fv E w) a) := by
    rw [Algebra.algebraMap_eq_smul_one a, TensorProduct.tmul_smul, Algebra.TensorProduct.algebraMap_apply]
    show a • ((1 : Fv E w) ⊗ₜ[E] (1 : B)) = (algebraMap E (Fv E w) a) ⊗ₜ[E] (1 : B)
    rw [Algebra.algebraMap_eq_smul_one a, TensorProduct.smul_tmul']
  show ψ ((1 : Fv E w) ⊗ₜ[E] algebraMap E B a) = _
  rw [e, AlgEquiv.commutes]
  rfl
theorem map_sc' {R : Type} [CommRing R] (φ : E →+* R) (a : E) :
    φ.mapMatrix (algebraMap E (Matrix (Fin n) (Fin n) E) a) = scalar _ (φ a) := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  split_ifs <;> simp
theorem component_rational_val (w : Pl E) (x : GL (Fin n) E) :
    (cp w (rationalToAdelicGL₄ E _ x).2).val = (algebraMap E (Fv E w)).mapMatrix x.val := rfl
theorem component_conj_awayFrom {S : Finset (Pl E)} (w : Pl E) (y k : FiniteAdelicGLAwayFrom₂ n S) :
    cp w (y * k * y⁻¹).1 = cp w y.1 * cp w k.1 * (cp w y.1)⁻¹ := by
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
end SimpleTraceFormula.LocalComponentMaps
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
open LocalComponentMaps
theorem yc (hs : AdelicGroupProperties) (hap : AdelicToriProperties) (hc : CharpolyOfRepresentation) : SimultaneousConjugatorExists := by
  intro n E _ _ _ B _ _ _ A S h1 descentField1 hd hS hsp fr e he γ b hγ hb
  have hn : 0 < n := by omega
  have hR : IsEmpty (RP E) :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩
  have hdeg : (minpoly E b.val).natDegree = n := by
    rw [hb, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hsep : γ.val.charpoly.Separable := hγ.separable
  have h0 : γ.val.charpoly.eval 0 ≠ 0 := by
    intro h
    have hdet : IsUnit γ.val.det := (Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit
    rw [← coeff_zero_eq_eval_zero] at h
    rw [Matrix.det_eq_sign_charpoly_coeff, h, mul_zero] at hdet
    exact not_isUnit_zero hdet
  have c1 : IsConj (e (rationalToAdelicGL₄ E _ γ)).1.2 (fr.e (rationalUnits A b)).1.2 := by
    refine ((hap E n hn).1 S _ (e (rationalToAdelicGL₄ E _ γ)).1.2 hsep h0 ?_).2.2.2 _ ?_
    · intro w hw
      rw [(he _).2.1 w hw, component_rational_val]
      exact Matrix.charpoly_map _ _
    · intro w hw
      rw [fr.fin _ w hw, spl_val, ← hb]
      exact hc E B n hn descentField1 hd (Fv E w) (algebraMap E _) (fF (fr.ψ w hw)) (fF_algebraMap_eq_scalar _) b.val hdeg
  have c2 : IsConj (e (rationalToAdelicGL₄ E _ γ)).1.1 (fr.e (rationalUnits A b)).1.1 := by
    refine ((hap E n hn).2.1 (e (rationalToAdelicGL₄ E _ γ)).1.1 (fun w => (hR.false w).elim) (fun w => ?_)).2.2 _
      (fun w => (hR.false w).elim) (fun w => ?_)
    · rw [(he _).1]
      show (γ.val.map (AutomorphicRepresentationsGL.coE w)).charpoly.Separable
      rw [Matrix.charpoly_map]
      exact hsep.map
    · rw [(he _).1, fr.inf, iI_val_eq]
      show _ = (γ.val.map (AutomorphicRepresentationsGL.coE w)).charpoly
      rw [Matrix.charpoly_map, ← hb]
      exact hc E B n hn descentField1 hd ℂ (AutomorphicRepresentationsGL.coE w) (fI A w) (fI_scalar A w) b.val hdeg
  obtain ⟨y2, hy2⟩ := isConj_iff.1 c1
  obtain ⟨y1, hy1⟩ := isConj_iff.1 c2
  refine ⟨(y1, y2), fun p x x' hx hx' => ?_⟩
  refine Prod.ext (Prod.ext (funext fun w => (hR.false w).elim) (funext fun w => ?_))
    (Subtype.ext ((hs E n).ext _ _ fun v => ?_))
  · show y1.2 w * (e (rationalToAdelicGL₄ E _ x)).1.1.2 w * (y1.2 w)⁻¹ = (fr.e (rationalUnits A x')).1.1.2 w
    have hw := congrFun (congrArg Prod.snd hy1) w
    change y1.2 w * (e (rationalToAdelicGL₄ E _ γ)).1.1.2 w * (y1.2 w)⁻¹ = (fr.e (rationalUnits A b)).1.1.2 w at hw
    rw [(he _).1, fr.inf] at hw ⊢
    refine conj_gl (AutomorphicRepresentationsGL.coE w).mapMatrix (fI A w) (AutomorphicRepresentationsGL.coE w) (map_sc' _) (fI_scalar A w) hw rfl (iI_val_eq A w b) p ?_ ?_
    · rw [← hx]; rfl
    · rw [← hx']; exact iI_val_eq A w x'
  · by_cases hv : v ∈ S
    · exact (Glob.component_awayFrom_eq_one _ hv).trans (Glob.component_awayFrom_eq_one _ hv).symm
    · show cp v (y2 * (e (rationalToAdelicGL₄ E _ x)).1.2 * y2⁻¹).1 = cp v (fr.e (rationalUnits A x')).1.2.1
      have hw := congrArg (fun t : FiniteAdelicGLAwayFrom₂ n S => cp v t.1) hy2
      simp only [component_conj_awayFrom] at hw
      rw [component_conj_awayFrom, (he _).2.1 v hv, fr.fin _ v hv]
      rw [(he _).2.1 v hv, fr.fin _ v hv] at hw
      refine conj_gl (algebraMap E (Fv E v)).mapMatrix (fF (fr.ψ v hv)) (algebraMap E (Fv E v)) (map_sc' _)
        (fF_algebraMap_eq_scalar _) hw (component_rational_val v γ) (spl_val A _ b) p ?_ ?_
      · rw [← hx]; exact component_rational_val v x
      · rw [← hx']; exact spl_val A _ x'
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
