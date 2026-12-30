import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Lemmas
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
open scoped Topology ENNReal
open MeasureTheory Filter Set
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI G1 Γ1 tG pj res1 Cen Cusp adelicUnipotentRadical)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CuspidalSpectrum
open SymplecticTransfer hiding pj GA G1
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {c : ℝ}
def aH : Multiplicative ℝ →* GA K (Fin n) := MonoidHom.mk' (fun t => scA (aI t.toAdd)) fun a b => by
  rw [toAdd_mul, AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.adelicScalar_mul]
theorem a_pow (k : ℤ) : (scA (aI c) : GA K (Fin n)) ^ k = scA (aI (k * c)) :=
  ((aH (K := K) (n := n)).map_zpow (.ofAdd c) k).symm.trans (by simp [aH])
def rG (γ : GL (Fin n) K) : Γ1 K (Fin n) := ⟨⟨_, AutomorphicRepresentationsGL.rat_mem γ⟩, γ, rfl⟩
theorem proj_rational_mul_scalar_mul (γ : GL (Fin n) K) (t g) : pj (rationalToAdelicGL₄ K _ γ * scA (aI t) * g) = rG γ • pj g := by
  rw [mul_assoc, AutomorphicRepresentationsGL.normOneProj_mul, UnitaryConverseTheorem.Spec.projection_scalar_mul]; exact congrArg (· * _) (AutomorphicRepresentationsGL.normOneProj_coe (rG γ).1)
theorem tG_ratG_mul_scA_mul (γ : GL (Fin n) K) (t g) : tG (rationalToAdelicGL₄ K _ γ * scA (aI t) * g) = tG g + t := by
  rw [AutomorphicRepresentationsGL.logNormDet_mul, AutomorphicRepresentationsGL.logNormDet_mul, AutomorphicRepresentationsGL.tG_scA_aI, show tG (rationalToAdelicGL₄ K _ γ) = 0 from AutomorphicRepresentationsGL.tG_eq_zero_of_mem_G1 (rG γ).1]; ring
theorem gam_of (γ : GL (Fin n) K) (k : ℤ) : rationalToAdelicGL₄ K _ γ * scA (aI (k * c)) ∈ Gam K n c :=
  mul_mem (Subgroup.mem_sup_left ⟨γ, rfl⟩) (Subgroup.mem_sup_right ⟨k, a_pow k⟩)
variable (S : Soft K n) (hc : 0 < c)
include S hc
theorem of_gam {g} (h : g ∈ Gam K n c) : ∃ γ, ∃ k : ℤ, g = rationalToAdelicGL₄ K _ γ * scA (aI (k * c)) :=
  let ⟨p, e, _⟩ := (S.mem (NeZero.pos n) c hc g).1 h; ⟨p.1, p.2, a_pow (K := K) (n := n) p.2 ▸ e⟩
theorem rad_gam {wt} {u : GA K (Fin n)} (hu : u ∈ adelicUnipotentRadical K _ wt) : u ∈ Gam K n c ↔ ∃ γ, rationalToAdelicGL₄ K _ γ = u := by
  refine ⟨fun h => ?_, by rintro ⟨γ, rfl⟩; exact Subgroup.mem_sup_left ⟨γ, rfl⟩⟩
  obtain ⟨γ, k, e⟩ := of_gam S hc h
  have := tG_ratG_mul_scA_mul γ (k * c) 1
  rw [mul_one, ← e, tG, tG, AutomorphicRepresentationsGL.adelicDet_eq_one_of_mem_unipotentRadical hu, AutomorphicRepresentationsGL.adelicDet_one, left_eq_add] at this
  exact ⟨γ, by rw [e, this, AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one, mul_one]⟩
variable [LG (GA K (Fin n))] [Countable (Gam K n c)] {μ : Measure (GA K (Fin n))} [IsTwoSidedHaarMeasure μ] {D : Set (GA K (Fin n))}
  (hD : IsFundamentalDomain (Gam K n c) D μ) {μ1 : Measure (G1 K (Fin n))} [μ1.IsHaarMeasure] {D1 : Set (G1 K (Fin n))}
  (h1 : IsFundamentalDomain (Γ1 K (Fin n)) D1 μ1)
theorem fd_strip {E : Set (G1 K (Fin n))} (hE : MeasurableSet E) (h : ∀ ν, IsFundamentalDomain (Γ1 K (Fin n)) E ν) :
    IsFundamentalDomain (Gam K n c) (pj ⁻¹' E ∩ tG ⁻¹' Ico 0 c) μ := by
  refine .mk' ((AutomorphicRepresentationsGL.continuous_normOneProj.measurable hE).inter (AutomorphicRepresentationsGL.continuous_logNormDet.measurable measurableSet_Ico)).nullMeasurableSet fun x => ?_
  obtain ⟨γ, hγ⟩ : ∃ γ, rG γ • pj x ∈ E := by
    have := (h (.dirac (pj x))).ae_covers; rw [ae_dirac_eq, eventually_pure] at this
    obtain ⟨⟨y, γ, e⟩, a⟩ := this
    exact ⟨γ, by rwa [show rG γ = ⟨y, γ, e⟩ from Subtype.ext (Subtype.ext e)]⟩
  obtain ⟨k, hk, uk⟩ := existsUnique_add_zsmul_mem_Ico hc (tG x) 0
  rw [zero_add] at hk uk
  refine ⟨⟨_, gam_of γ k⟩, ⟨(congrArg (· ∈ E) (proj_rational_mul_scalar_mul γ _ x)).mpr hγ,
    (congrArg (· ∈ Ico 0 c) (tG_ratG_mul_scA_mul γ _ x)).mpr (by simpa using hk)⟩, fun ⟨y, hy⟩ ⟨a, b⟩ => ?_⟩
  obtain ⟨γ', k', rfl⟩ := of_gam S hc hy
  replace a := (congrArg (· ∈ E) (proj_rational_mul_scalar_mul γ' _ x)).mp a
  obtain rfl := uk k' (by simpa using (congrArg (· ∈ Ico 0 c) (tG_ratG_mul_scA_mul γ' _ x)).mp b)
  have : (rG γ')⁻¹ = (rG γ)⁻¹ := by
    by_contra ne
    have := (h (.dirac (pj x))).aedisjoint ne
    rw [Function.onFun, AEDisjoint, Measure.dirac_apply_of_mem] at this
    · exact one_ne_zero this
    · exact ⟨mem_inv_smul_set_iff.2 a, mem_inv_smul_set_iff.2 hγ⟩
  exact Subtype.ext (congrArg (fun z : Γ1 K (Fin n) => z.1.1 * _) (inv_injective this))
include hD h1
theorem nrm : ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ⊤ ∧ ∀ φ : GA K (Fin n) → ℂ, Continuous φ →
    (∀ γ ∈ Gam K n c, ∀ g, φ (γ * g) = φ g) → (∀ g, ‖φ g‖ = ‖φ (pj g).1‖) →
    eLpNorm φ 2 (μ.restrict D) = k * eLpNorm (res1 φ) 2 (μ1.restrict D1) := by
  obtain ⟨E, hE, h⟩ := LocalHarmonicAnalysis.exists_fd (Γ1 K (Fin n))
  have f := fd_strip (μ := μ) S hc hE h
  have ms : MeasurableSet (tG ⁻¹' Ico 0 c : Set (GA K (Fin n))) := AutomorphicRepresentationsGL.continuous_logNormDet.measurable measurableSet_Ico
  have mp : Measurable (pj : GA K (Fin n) → _) := AutomorphicRepresentationsGL.continuous_normOneProj.measurable
  let ν := (μ.restrict (tG ⁻¹' Ico 0 c)).map (pj : GA K (Fin n) → _)
  have ap : ∀ B, MeasurableSet B → ν B = μ (pj ⁻¹' B ∩ tG ⁻¹' Ico 0 c) := fun B hB => by
    rw [Measure.map_apply mp hB, Measure.restrict_apply (mp hB)]
  have : ν.IsMulLeftInvariant := ⟨fun g => Measure.ext fun B hB => by
    rw [Measure.map_apply (measurable_const_mul g) hB, ap _ hB, ap _ (measurable_const_mul g hB),
      ← measure_preimage_mul μ g.1 (pj ⁻¹' B ∩ _)]
    congr 1; ext x; simp [AutomorphicRepresentationsGL.normOneProj_mul, AutomorphicRepresentationsGL.normOneProj_coe, AutomorphicRepresentationsGL.logNormDet_mul, AutomorphicRepresentationsGL.tG_eq_zero_of_mem_G1]⟩
  have : IsFiniteMeasureOnCompacts ν := ⟨fun Q hQ => by
    rw [ap _ hQ.measurableSet]
    have ct : Continuous fun q : ℝ × G1 K (Fin n) => scA (aI q.1) * q.2.1 :=
      (AutomorphicRepresentationsGL.continuous_adelicScalar.comp (AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)
    exact lt_of_le_of_lt (measure_mono fun x hx => by exact ⟨(tG x, pj x), ⟨Ico_subset_Icc_self hx.2, hx.1⟩, AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj x⟩)
      (((isCompact_Icc (a := 0) (b := c)).prod hQ).image ct).measure_lt_top⟩
  obtain ⟨k, hk⟩ : ∃ k : NNReal, ν = k • μ1 := ⟨_, Measure.isMulLeftInvariant_eq_smul ν μ1⟩
  have k0 : k ≠ 0 := by
    rintro rfl
    exact f.measure_ne_zero (NeZero.ne μ) (by rw [← ap _ hE, hk]; simp)
  refine ⟨(k : ℝ≥0∞) ^ (1 / 2 : ℝ), by simp [k0], by simp [k0], fun φ a b d => ?_⟩
  have cr : Continuous (res1 φ) := a.comp continuous_subtype_val
  rw [WhittakerL2Bounds.eL2, WhittakerL2Bounds.eL2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    hD.setLIntegral_eq f _ fun γ x => by rw [show γ • x = γ.1 * x from rfl, b _ γ.2],
    h1.setLIntegral_eq (h μ1) (fun y => ‖res1 φ y‖ₑ ^ 2) fun y x => congrArg (‖·‖ₑ ^ 2) (b _ (Subgroup.mem_sup_left y.2) x.1),
    ← smul_eq_mul, ← ENNReal.smul_def, ← lintegral_smul_measure, ← Measure.restrict_smul, ← hk,
    setLIntegral_map hE (cr.measurable.enorm.pow_const 2) mp, Measure.restrict_restrict (mp hE)]
  congr 1
  exact lintegral_congr fun g => by rw [← ofReal_norm, d, ofReal_norm]; rfl
  all_goals first | exact cr.aestronglyMeasurable | exact a.aestronglyMeasurable
omit S hc hD h1 in
theorem exists_quotientMeasure_transport {H H' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [MeasurableSpace H'] [BorelSpace H'] {Γ U : Subgroup H}
    {Γ' U' : Subgroup H'} (e : U ≃ₜ* U') (h : ∀ u, u.1 ∈ Γ ↔ (e u).1 ∈ Γ') {ν E} (q : IsQ Γ U ν E) :
    ∃ ν' E', IsQ Γ' U' ν' E' ∧ ∀ f : U' → ℂ, ∫ u in E', f u ∂ν' = ∫ u in E, f (e u) ∂ν := by
  obtain ⟨C, hC, hE⟩ := q.2.2.2
  have := q.1
  refine ⟨ν.map e, e '' E, ⟨e.isHaarMeasure_map ν, AutomorphicRepresentationsGL.fd_iso e h q.2.1, ?_, _, hC.image e.continuous,
    image_mono hE⟩, AutomorphicRepresentationsGL.setInt_iso e⟩
  refine (e.toHomeomorph.measurableEmbedding.map_apply _ _).trans ?_
  rw [show e.toHomeomorph ⁻¹' (e '' E) = E from e.injective.preimage_image E, q.2.2.1]
omit S hc hD h1
def HasSplitCentralExponent₂ (s : ℂ) (φ : GA K (Fin n) → ℂ) : Prop := ∀ (t : ℝ) g, φ (scA (aI t) * g) = Complex.exp (s * t) * φ g
def ex (s : ℂ) : (G1 K (Fin n) → ℂ) →ₗ[ℂ] (GA K (Fin n) → ℂ) :=
  AutomorphicRepresentationsGL.mulFn (fun g => Complex.exp (s * tG g)) ∘ₗ LinearMap.funLeft ℂ ℂ pj
variable {s : ℂ} {φ : GA K (Fin n) → ℂ} {V : Submodule ℂ (GA K (Fin n) → ℂ)}
theorem ex_ap (ψ) (g : GA K (Fin n)) : ex s ψ g = Complex.exp (s * tG g) * ψ (pj g) := rfl
theorem res_ex (ψ : G1 K (Fin n) → ℂ) : res1 (ex s ψ) = ψ := funext fun g => by
  show ex s ψ g.1 = _
  simp [ex_ap, AutomorphicRepresentationsGL.tG_eq_zero_of_mem_G1, AutomorphicRepresentationsGL.normOneProj_coe]
theorem HasSplitCentralExponent₂.eq (h : HasSplitCentralExponent₂ s φ) : ex s (res1 φ) = φ := funext fun g => (h _ _).symm.trans (congrArg φ (AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj g))
theorem ex_cs (ψ : G1 K (Fin n) → ℂ) : HasSplitCentralExponent₂ s (ex s ψ) := fun t g => by
  rw [ex_ap, ex_ap, UnitaryConverseTheorem.Spec.projection_scalar_mul, AutomorphicRepresentationsGL.logNormDet_mul, AutomorphicRepresentationsGL.tG_scA_aI, ← mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
theorem HasSplitCentralExponent₂.sub {φ'} (h : HasSplitCentralExponent₂ s φ) (h' : HasSplitCentralExponent₂ s φ') : HasSplitCentralExponent₂ s (φ - φ') := fun t g => by simp [h t g, h' t g, mul_sub]
theorem map_ex (h : Cen V s) : (V.map res1).map (ex s) = V := le_antisymm
  (by rintro _ ⟨_, ⟨φ, a, rfl⟩, rfl⟩; rwa [HasSplitCentralExponent₂.eq (h φ a)]) fun φ a => ⟨_, ⟨φ, a, rfl⟩, HasSplitCentralExponent₂.eq (h φ a)⟩
def eU (wt : Fin n → ℤ) : adelicUnipotentRadical K _ wt ≃ₜ* (adelicUnipotentRadical K _ wt).subgroupOf (G1 K (Fin n)) where
  toFun u := ⟨⟨u.1, AutomorphicRepresentationsGL.mem_normOneSubgroup.2 (by rw [AutomorphicRepresentationsGL.adelicDet_eq_one_of_mem_unipotentRadical u.2, AutomorphicRepresentationsGL.ideleNorm_one₂])⟩, u.2⟩
  invFun u := ⟨u.1.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
include hc in
theorem re0 (hs : Complex.exp (s * c) = 1) : s.re = 0 := by
  have := congrArg norm hs
  rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at this
  simpa [hc.ne'] using this
include S hc
theorem cusp_iff (h : HasSplitCentralExponent₂ s φ) : Cuspidal (Gam K n c) (AdelicUnipotentRadicals K n) φ ↔ Cuspidal (Γ1 K _) (AutomorphicRepresentationsGL.𝒩 K _) (res1 φ) := by
  constructor
  · rintro a _ ⟨i, hi, rfl⟩ ν E q g
    obtain ⟨ν', E', q', e⟩ := exists_quotientMeasure_transport (Γ' := Gam K n c) (eU _).symm (fun u => (rad_gam S hc u.2).symm) q
    exact (e fun u => φ (u.1 * g.1)).symm.trans (a _ ⟨i, hi, rfl⟩ _ _ q' g.1)
  · rintro a _ ⟨i, hi, rfl⟩ ν E q g
    obtain ⟨ν', E', q', e⟩ := exists_quotientMeasure_transport (Γ' := Γ1 K (Fin n)) (eU fun a => if a ≤ i then 1 else 0)
      (fun u => (rad_gam S hc u.2).trans (AutomorphicRepresentationsGL.mem_Γ1 (g := (eU _ u).1)).symm) q
    have := (e fun u => res1 φ (u.1 * pj g)).symm.trans (a _ ⟨i, hi, rfl⟩ _ _ q' (pj g))
    refine .trans ?_ ((congrArg (Complex.exp (s * tG g) * ·) this).trans (mul_zero _))
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => .trans (congrArg φ ?_) (h _ _))
    show u.1 * g = _ * (u.1 * (pj g).1)
    rw [← mul_assoc, AutomorphicRepresentationsGL.adelicScalar_comm, mul_assoc, AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj]
variable (hs : Complex.exp (s * c) = 1)
include hD h1 hs
theorem nrm' : ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ⊤ ∧ ∀ s φ, Complex.exp (s * c) = 1 → HasSplitCentralExponent₂ s φ → Continuous φ →
    (∀ γ ∈ Gam K n c, ∀ g, φ (γ * g) = φ g) →
    eLpNorm φ 2 (μ.restrict D) = k * eLpNorm (res1 φ) 2 (μ1.restrict D1) :=
  let ⟨k, a, b, d⟩ := nrm S hc hD h1
  ⟨k, a, b, fun s φ hs h x y => d φ x y fun g => by
    rw [← congrFun h.eq g, ex_ap, norm_mul, Complex.norm_exp]; simp [re0 hc hs]; rfl⟩
theorem c2_iff (h : HasSplitCentralExponent₂ s φ) : φ ∈ C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D ↔ res1 φ ∈ C2 (Γ1 K _) (AutomorphicRepresentationsGL.𝒩 K _) μ1 D1 := by
  obtain ⟨k, k0, k1, hk⟩ := nrm' S hc hD h1 hs
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have cr : Continuous (res1 φ) := a.1.comp continuous_subtype_val
    refine ⟨cr, fun γ b g => a.2.1 _ (Subgroup.mem_sup_left b) _, MeasureTheory.memLp_iff.2 ?_,
      (cusp_iff S hc h).1 a.2.2.2⟩
    have := MeasureTheory.memLp_iff.1 a.2.2.1
    rw [hk s φ hs h a.1 a.2.1] at this
    exact ENNReal.lt_top_of_mul_ne_top_right this.ne k0
  have cr : Continuous φ := h.eq ▸ (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp AutomorphicRepresentationsGL.continuous_logNormDet))).mul (a.1.comp AutomorphicRepresentationsGL.continuous_normOneProj)
  have iv : ∀ γ ∈ Gam K n c, ∀ g, φ (γ * g) = φ g := fun γ b g => by
    obtain ⟨γ, m, rfl⟩ := of_gam S hc b
    rw [← h.eq, ex_ap, ex_ap, proj_rational_mul_scalar_mul, tG_ratG_mul_scA_mul, show res1 φ (rG γ • pj g) = _ from a.2.1 _ (rG γ).2 _]
    push_cast
    rw [mul_add, Complex.exp_add, mul_left_comm, Complex.exp_int_mul, hs]; simp
  exact ⟨cr, iv, MeasureTheory.memLp_iff.2 (by rw [hk s φ hs h cr iv]; exact ENNReal.mul_lt_top k1.lt_top a.2.2.1),
    (cusp_iff S hc h).2 a.2.2.2⟩
theorem ci_iff (h : Cen V s) :
    ClosedInv (Gam K n c) (AdelicUnipotentRadicals K n) μ D V ↔ ClosedInv (Γ1 K _) (AutomorphicRepresentationsGL.𝒩 K _) μ1 D1 (V.map res1) := by
  obtain ⟨k, k0, k1, hk⟩ := nrm' S hc hD h1 hs
  have hk' : ∀ φ φ', HasSplitCentralExponent₂ s φ → HasSplitCentralExponent₂ s φ' → φ ∈ C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D → φ' ∈ C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D →
      eLpNorm (φ - φ') 2 (μ.restrict D) = k * eLpNorm (res1 φ - res1 φ') 2 (μ1.restrict D1) := fun φ φ' a a' b b' =>
    hk s _ hs (a.sub a') (b.1.sub b'.1) fun γ d g => by simp [b.2.1 γ d, b'.2.1 γ d]
  have c2 := fun φ => c2_iff (φ := φ) S hc hD h1 hs
  refine ⟨fun a => ⟨?_, ?_, fun ψ b d => ⟨ex s ψ, ?_, res_ex ψ⟩⟩, fun a => ?_⟩
  · rintro _ ⟨φ, b, rfl⟩; exact (c2 φ (h φ b)).1 (a.1 b)
  · rintro g _ ⟨φ, b, rfl⟩; exact ⟨_, a.2.1 g.1 φ b, rfl⟩
  · have m := (c2 _ (ex_cs ψ)).2 (by rwa [res_ex])
    refine a.2.2 _ m fun ε e => ?_
    obtain ⟨_, ⟨φ, p, rfl⟩, q⟩ := d (ε / k) (ENNReal.div_pos e.ne' k1)
    refine ⟨φ, p, ?_⟩
    rw [hk' _ _ (ex_cs ψ) (h φ p) m (a.1 p), res_ex, mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (.inl k0) (.inl k1)).1 q
  have a1 : ∀ φ ∈ V, φ ∈ C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D := fun φ b => (c2 φ (h φ b)).2 (a.1 ⟨φ, b, rfl⟩)
  have up : ∀ φ, HasSplitCentralExponent₂ s φ → res1 φ ∈ V.map res1 → φ ∈ V := fun φ b d => map_ex h ▸ ⟨_, d, b.eq⟩
  refine ⟨a1, fun g φ b => ?_, fun φ b d => ?_⟩
  · have := V.smul_mem (Complex.exp (s * tG g)) (up (rt (pj g).1 φ) (fun t x => by simp only [rt, mul_assoc, h φ b t])
      (a.2.1 (pj g) _ ⟨φ, b, rfl⟩))
    refine (congrArg (· ∈ V) (funext fun x => ?_)).mp this
    refine (h φ b _ _).symm.trans (congrArg φ ?_)
    rw [← mul_assoc, AutomorphicRepresentationsGL.adelicScalar_comm, mul_assoc, AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj]
  have cs : HasSplitCentralExponent₂ s φ := fun t g => by
    rw [AutomorphicRepresentationsGL.adelicScalar_comm]
    refine congrFun (eig_closed hD (AutomorphicRepresentationsGL.adelicScalar_comm (aI t)) (c := Complex.exp (s * t)) b fun ε e => ?_) g
    obtain ⟨φ', p, q⟩ := d ε e
    exact ⟨φ', a1 _ p, funext fun x => by rw [rt, ← AutomorphicRepresentationsGL.adelicScalar_comm]; exact h φ' p t x, q⟩
  refine up φ cs (a.2.2 _ ((c2 φ cs).1 b) fun ε e => ?_)
  obtain ⟨φ', p, q⟩ := d (k * ε) (ENNReal.mul_pos k0 e.ne')
  rw [hk' _ _ cs (h _ p) b (a1 _ p)] at q
  exact ⟨_, ⟨φ', p, rfl⟩, lt_of_mul_lt_mul_left' q⟩
theorem cuspRep_iff_cuspRep_normOne (h : Cen V s) :
    CuspRep (Gam K n c) (AdelicUnipotentRadicals K n) μ D V ↔ CuspRep (Γ1 K _) (AutomorphicRepresentationsGL.𝒩 K _) μ1 D1 (V.map res1) := by
  refine ⟨fun a => ⟨(ci_iff S hc hD h1 hs h).1 a.1, fun e => a.2.1 (by rw [← map_ex h, e, Submodule.map_bot]),
    fun W le b => ?_⟩, fun a => ⟨(ci_iff S hc hD h1 hs h).2 a.1, fun e => a.2.1 (by rw [e, Submodule.map_bot]),
    fun W le b => ?_⟩⟩
  · have e : (W.map (ex s)).map res1 = W := by
      rw [← Submodule.map_comp, show res1 ∘ₗ ex s = LinearMap.id from LinearMap.ext res_ex, Submodule.map_id]
    have cw : Cen (W.map (ex s)) s := by rintro _ ⟨ψ, -, rfl⟩; exact ex_cs ψ
    rcases a.2.2 _ ((Submodule.map_mono le).trans (map_ex h).le) ((ci_iff S hc hD h1 hs cw).2 (e.symm ▸ b)) with z | z
    · exact .inl (by rw [← e, z, Submodule.map_bot])
    · exact .inr (by rw [← e, z])
  · have cw : Cen W s := fun φ d => h φ (le d)
    rcases a.2.2 _ (Submodule.map_mono le) ((ci_iff S hc hD h1 hs cw).1 b) with z | z
    · exact .inl (by rw [← map_ex cw, z, Submodule.map_bot])
    · exact .inr (by rw [← map_ex cw, z, map_ex h])
omit h1 hs
theorem of_triv {π : Cusp K (Fin n)} (h : Triv c π) : CuspRep (Gam K n c) (AdelicUnipotentRadicals K n) μ D π.1 := by
  obtain ⟨s, a, b⟩ := h
  obtain ⟨-, μ1, D1, _, h1, d⟩ := π.2
  exact (cuspRep_iff_cuspRep_normOne S hc hD h1 b a).2 d
theorem to_triv (h : CuspRep (Gam K n c) (AdelicUnipotentRadicals K n) μ D V) : ∃ π : Cusp K (Fin n), π.1 = V ∧ Triv c π := by
  choose f _ hf using fun t : ℝ => schur hD h (S.disc (NeZero.pos n) c hc) (AutomorphicRepresentationsGL.adelicScalar_comm (aI t))
  replace hf : ∀ φ ∈ V, ∀ t g, φ (scA (aI t) * g) = f t * φ g := fun φ a t g => by
    rw [AutomorphicRepresentationsGL.adelicScalar_comm]; exact congrFun (hf t φ a) g
  obtain ⟨φ, a, p0⟩ := (Submodule.ne_bot_iff _).1 h.2.1
  obtain ⟨g, g0⟩ := Function.ne_iff.1 p0
  replace g0 : φ g ≠ 0 := g0
  obtain ⟨s, hs⟩ := AutomorphicRepresentationsGL.exists_exp (f := f) (by
      rw [show f = fun t => φ (scA (aI t) * g) / φ g from funext fun t => by rw [hf φ a, mul_div_cancel_right₀ _ g0]]
      exact ((h.1.1 a).1.comp ((AutomorphicRepresentationsGL.continuous_adelicScalar.comp AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele).mul continuous_const)).div_const _)
    (mul_right_cancel₀ g0 (by rw [← hf φ a, AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one, one_mul, one_mul]))
    fun s t => mul_right_cancel₀ g0 (by rw [← hf φ a, AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.adelicScalar_mul, mul_assoc, hf φ a, hf φ a, mul_assoc])
  have ce : Cen V s := fun φ a t g => hs t ▸ hf φ a t g
  have e : Complex.exp (s * c) = 1 := mul_right_cancel₀ g0 (by
    rw [← ce φ a, one_mul]; exact (h.1.1 a).2.1 _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) g)
  obtain ⟨μ1, D1, _, -, -, h1⟩ := UnitaryConverseTheorem.Spec.exists_m1 K n
  exact ⟨⟨V, ⟨s, ce⟩, μ1, D1, inferInstance, h1 _, (cuspRep_iff_cuspRep_normOne S hc hD (h1 _) e ce).1 h⟩, rfl, s, ce, e⟩
end SimpleTraceFormula.CuspidalSpectrum
