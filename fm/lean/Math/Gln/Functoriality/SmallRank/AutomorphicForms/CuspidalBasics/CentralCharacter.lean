import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.GroupIsomorphismTransport
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.PeterWeyl
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ProductFormulaRings
import Mathlib.Algebra.Category.Grp.Injective
section
open MeasureTheory Filter Topology SymplecticTransfer
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H]
  {Γ : Subgroup H} {𝒩 : Set (Subgroup H)} {μ : Measure H} [μ.IsHaarMeasure] {D : Set H}
  {σ : Submodule ℂ (H → ℂ)}
theorem eLpNorm_two_sq_eq_lintegral {X : Type} [MeasurableSpace X] (f : X → ℂ) (m : Measure X) (hf : AEStronglyMeasurable f m) :
    eLpNorm f 2 m ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂m := by
  have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := m) (p := 2) two_ne_zero hf
  simpa using this
theorem avg_mem {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (ν : Measure Q) [IsProbabilityMeasure ν] (hσ : ClosedInv Γ 𝒩 μ D σ) {G : Q → H → ℂ}
    (hc : Continuous G.uncurry) (hG : ∀ q, G q ∈ σ) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hb : ∀ q, eLpNorm (G q) 2 (μ.restrict D) ≤ B) : (fun g => ∫ q, G q g ∂ν) ∈ σ := by
  have c1 : Continuous fun g => ∫ q, G q g ∂ν := by
    have := continuous_parametric_integral_of_continuous (μ := ν) (f := fun g q => G q g)
      (hc.comp continuous_swap) isCompact_univ
    simpa using this
  have me : Measurable fun p : Q × H => ‖G p.1 p.2‖ₑ ^ 2 := hc.enorm.measurable.pow_const _
  have l2 : ∫⁻ p, ‖G p.1 p.2‖ₑ ^ 2 ∂ν.prod (μ.restrict D) < ⊤ := by
    rw [lintegral_prod _ me.aemeasurable]
    refine (lintegral_mono (g := fun _ => B ^ 2) fun q => ?_).trans_lt (by simp [hB.lt_top, ENNReal.pow_lt_top])
    beta_reduce
    rw [← eLpNorm_two_sq_eq_lintegral _ _ (hσ.1 (hG q)).1.aestronglyMeasurable]; gcongr; exact hb q
  have fin : ∀ {X : Type} [MeasurableSpace X] {f : X → ℂ} {m : Measure X}, AEStronglyMeasurable f m →
      ∫⁻ x, ‖f x‖ₑ ^ 2 ∂m < ⊤ → eLpNorm f 2 m < ⊤ := fun hm h => by
    rw [← eLpNorm_two_sq_eq_lintegral _ _ hm] at h; exact (ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero
  have m2 : MemLp G.uncurry 2 (ν.prod (μ.restrict D)) := fin hc.aestronglyMeasurable l2
  have m1 : MemLp (fun g => ∫ q, G q g ∂ν) 2 (μ.restrict D) := fin c1.aestronglyMeasurable <| by
    rw [lintegral_prod_symm _ me.aemeasurable] at l2
    refine (lintegral_mono fun g => ?_).trans_lt l2
    beta_reduce
    rw [← eLpNorm_two_sq_eq_lintegral (fun q => G q g) _ (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable]; gcongr
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    exact lintegral_enorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  refine hσ.2.2 _ ⟨c1, fun γ hγ g => by simp only [(hσ.1 (hG _)).2.1 γ hγ], m1, fun U hU ν' E q g => ?_⟩
    fun ε hε => ?_
  · obtain ⟨C, hC, hE⟩ := q.2.2.2
    have : IsFiniteMeasure (ν'.restrict E) := ⟨by simp [q.2.2.1]⟩
    have c2 : Continuous fun p : Q × U => G p.1 (p.2.1 * g) := hc.comp (f := fun p : Q × U => (p.1, p.2.1 * g)) (by fun_prop)
    obtain ⟨M, hM⟩ := (isCompact_univ.prod hC).exists_bound_of_continuousOn c2.continuousOn
    have a : ∀ᵐ u ∂ν'.restrict E, u ∈ C := by
      rw [ae_iff, Measure.restrict_apply (show MeasurableSet {a | ¬ a ∈ C} from hC.measurableSet.compl)]
      exact measure_mono_null (fun x hx => hx.1 (hE hx.2)) measure_empty
    rw [← integral_integral_swap (f := fun q (u : U) => G q (u.1 * g)) (.of_bound c2.aestronglyMeasurable M
      ((Measure.quasiMeasurePreserving_snd.ae a).mono fun p hp => hM p ⟨trivial, hp⟩))]
    simp only [(hσ.1 (hG _)).2.2.2 U hU ν' E q g, integral_zero]
  let W : Submodule ℂ (Lp ℂ 2 (μ.restrict D)) :=
    { carrier := {x | ∃ φ ∈ σ, x =ᵐ[μ.restrict D] φ}
      add_mem' := by
        rintro x y ⟨φ, h, e⟩ ⟨φ', h', e'⟩
        exact ⟨_, σ.add_mem h h', (Lp.coeFn_add x y).trans (e.add e')⟩
      zero_mem' := ⟨0, σ.zero_mem, Lp.coeFn_zero _ _ _⟩
      smul_mem' := by
        rintro c x ⟨φ, h, e⟩
        exact ⟨_, σ.smul_mem c h, (Lp.coeFn_smul c x).trans (e.const_smul c)⟩ }
  have key : ∀ (x : Lp ℂ 2 (μ.restrict D)) f (hf : MemLp f 2 (μ.restrict D)),
      inner ℂ x (hf.toLp f) = ∫ g in D, star (x g) * f g ∂μ := fun x f hf => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with g h2
    simp [h2, mul_comm]
  have : m1.toLp _ ∈ W.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro x hx
    rw [key]
    simp only [← integral_const_mul]
    rw [← integral_integral_swap (f := fun q g => star (x g) * G q g)
      (((Lp.memLp x).star.comp_snd ν).integrable_mul m2)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun q => ?_)
    have h := (hσ.1 (hG q)).2.2.1
    beta_reduce
    rw [← key x _ h]
    exact (Submodule.mem_orthogonal' _ _).1 hx _ ⟨_, hG q, h.coeFn_toLp⟩
  obtain ⟨x, ⟨φ, h, e⟩, hx⟩ := EMetric.mem_closure_iff.1 this ε hε
  refine ⟨φ, h, lt_of_eq_of_lt ?_ hx⟩
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae (m1.coeFn_toLp.symm.sub e.symm)
variable [Countable Γ]
theorem eLp_central (hD : IsFundamentalDomain Γ D μ) {z : H} (hz : ∀ g, z * g = g * z) {f : H → ℂ}
    (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) : eLpNorm (rt z f) 2 (μ.restrict D) = eLpNorm f 2 (μ.restrict D) := by
  have mp := measurePreserving_mul_left μ z⁻¹
  have hD' : IsFundamentalDomain Γ ((z⁻¹ * ·) ⁻¹' D) μ :=
    hD.preimage_of_equiv (e := id) mp.quasiMeasurePreserving Function.bijective_id fun γ x => by
      show z⁻¹ * (γ.1 * x) = γ.1 * (z⁻¹ * x)
      rw [← mul_assoc, ← mul_assoc, (show Commute z γ.1 from hz _).inv_left.eq]
  have hm : AEStronglyMeasurable f (μ.restrict D) ↔ AEStronglyMeasurable (rt z f) (μ.restrict D) := by
    rw [hD.aestronglyMeasurable_on_iff hD' (f := f) fun γ x => hf _ γ.2 x,
      ← (mp.restrict_preimage_emb (measurableEmbedding_mulLeft z⁻¹) D).aestronglyMeasurable_comp_iff
        (measurableEmbedding_mulLeft z⁻¹) (g := rt z f),
      show rt z f ∘ (z⁻¹ * ·) = f from funext fun x => by simp [rt, ← hz]]
  by_cases h0 : AEStronglyMeasurable f (μ.restrict D); swap
  · rw [eLpNorm_of_not_aestronglyMeasurable h0, eLpNorm_of_not_aestronglyMeasurable (mt hm.2 h0)]
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  beta_reduce
  rw [eLpNorm_two_sq_eq_lintegral _ _ (hm.1 h0), eLpNorm_two_sq_eq_lintegral _ _ h0, hD.setLIntegral_eq hD' (fun g => ‖f g‖ₑ ^ 2) fun γ x => by rw [show γ • x = γ.1 * x from rfl, hf _ γ.2],
    ← mp.setLIntegral_comp_preimage_emb (Homeomorph.mulLeft z⁻¹).measurableEmbedding fun g => ‖rt z f g‖ₑ ^ 2]
  simp [rt, ← hz]
theorem central_eig (hD : IsFundamentalDomain Γ D μ) (h : CuspRep Γ 𝒩 μ D σ) {z : H} (hz : ∀ g, z * g = g * z)
    {c : ℂ} {ψ} (hψ : ψ ∈ σ) (h0 : ψ ≠ 0) (e : rt z ψ = c • ψ) : ∀ φ ∈ σ, rt z φ = c • φ := by
  let τ : Submodule ℂ (H → ℂ) :=
    { carrier := {φ | φ ∈ σ ∧ rt z φ = c • φ}
      add_mem' := fun {a b} ha hb => ⟨σ.add_mem ha.1 hb.1, by rw [smul_add, ← ha.2, ← hb.2]; rfl⟩
      zero_mem' := ⟨σ.zero_mem, by rw [smul_zero]; rfl⟩
      smul_mem' := fun a b hb => ⟨σ.smul_mem a hb.1, by rw [smul_comm, ← hb.2]; rfl⟩ }
  have hτ : ClosedInv Γ 𝒩 μ D τ := by
    refine ⟨fun φ a => h.1.1 a.1, fun g φ a => ⟨h.1.2.1 g φ a.1, funext fun x => ?_⟩, fun φ hφ ha => ?_⟩
    · have := congrFun a.2 (x * g)
      simpa [rt, mul_assoc, hz] using this
    have m : φ ∈ σ := h.1.2.2 φ hφ fun ε hε => (ha ε hε).imp fun _ a => ⟨a.1.1, a.2⟩
    have r := h.1.1 (h.1.2.1 z φ m)
    have s := h.1.1 (σ.smul_mem c m)
    refine ⟨m, eq_of_ae hD r.1 s.1 r.2.1 s.2.1 ?_⟩
    rw [← sub_ae_eq_zero, ← eLpNorm_eq_zero_iff two_ne_zero]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    have c0 : (1 + ‖c‖ₑ) ≠ ⊤ := by simp
    obtain ⟨φ', a, b⟩ := ha (ε / (1 + ‖c‖ₑ)) (ENNReal.div_pos (by simpa using hε.ne') c0)
    have d := h.1.1 (σ.sub_mem m a.1)
    have r' := h.1.1 (h.1.2.1 z _ (σ.sub_mem m a.1))
    have : rt z φ - c • φ = rt z (φ - φ') - c • (φ - φ') := by
      rw [show rt z (φ - φ') = rt z φ - rt z φ' from rfl, a.2, smul_sub]; abel
    rw [this, zero_add]
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [eLp_central hD hz d.2.1, eLpNorm_const_smul, ← one_add_mul, mul_comm]
    exact ENNReal.mul_le_of_le_div b.le
  rcases h.2.2 τ (fun φ a => a.1) hτ with a | a
  · exact absurd ((Submodule.eq_bot_iff _).1 a ψ ⟨hψ, e⟩) h0
  · exact fun φ hφ => (show φ ∈ τ from a ▸ hφ).2
theorem central_scalar (hD : IsFundamentalDomain Γ D μ) (h : CuspRep Γ 𝒩 μ D σ) {A : Type} [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] (s : A →* H) (hs : Continuous s) (hz : ∀ a g, s a * g = g * s a)
    (Λ : Subgroup A) [IsClosed (Λ : Set A)] [CompactSpace (A ⧸ Λ)] (hΛ : ∀ a ∈ Λ, s a ∈ Γ) (a : A) :
    ∃ c : ℂ, ∀ φ ∈ σ, rt (s a) φ = c • φ := by
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 h.2.1
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 h0
  have p := h.1.1 hφ
  let F : A ⧸ Λ → H → ℂ := Quotient.lift (fun a => rt (s a) φ) fun a b e => funext fun g => by
    have := p.2.1 _ (hΛ _ (QuotientGroup.leftRel_apply.1 e)) (g * s a)
    rw [rt, rt, ← this, hz, mul_assoc, ← map_mul, mul_inv_cancel_left]
  have Fc : Continuous F.uncurry :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap .id).isQuotientMap.continuous_iff.2
      (p.1.comp (continuous_snd.mul (hs.comp continuous_fst)))
  have Fm : ∀ q g, F q (g * s a) = F (a * q) g := fun q g => by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    change φ (g * s a * s b) = φ (g * s (a * b))
    rw [map_mul, mul_assoc]
  borelize (A ⧸ Λ)
  let ν : Measure (A ⧸ Λ) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  have F0 : ∀ g, Continuous (F · g) := fun g => Fc.comp (continuous_id.prodMk continuous_const)
  have int : ∀ {f : A ⧸ Λ → ℂ}, Continuous f → Integrable f ν := fun hf =>
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (F0 g0).continuousOn
  have h1 : F 1 g0 ≠ 0 := show φ (g0 * s 1) ≠ 0 by simpa using h0
  have M0 : 0 < M := (norm_pos_iff.2 h1).trans_le (hM 1 trivial)
  have I0 : 0 < ∫ q, ‖F q g0‖ ^ 2 ∂ν := ((F0 g0).norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (.of_compactSpace _) (fun _ => by positivity) (x := 1) (by simpa using h1)
  obtain ⟨f, fc, fa, fd⟩ := WhittakerFunctionals.peterWeylDensity_holds (A ⧸ Λ) (fun q => star (F q g0)) (F0 g0).star _ (half_pos (div_pos I0 M0))
  let L : (A ⧸ Λ → ℂ) → H → ℂ := fun f g => ∫ q, f q * F q g ∂ν
  have Lm : ∀ f, Continuous f → L f ∈ σ := fun f hf => by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    refine avg_mem ν h.1 (G := fun q g => f q * F q g) ((hf.comp continuous_fst).mul Fc) (fun q => ?_)
      (B := ENNReal.ofReal B * eLpNorm φ 2 (μ.restrict D)) (ENNReal.mul_ne_top (by simp) p.2.2.1.ne) fun q => ?_
    · obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      exact σ.smul_mem _ (h.1.2.1 _ _ hφ)
    · obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      change eLpNorm (f b • rt (s b) φ) _ _ ≤ _
      rw [eLpNorm_const_smul, eLp_central hD (hz b) p.2.1, ← ofReal_norm_eq_enorm]
      gcongr; exact hB _ trivial
  have L0 : L f g0 ≠ 0 := fun e => by
    have e1 : ((∫ q, ‖F q g0‖ ^ 2 ∂ν : ℝ) : ℂ) = ∫ q, (star (F q g0) - f q) * F q g0 ∂ν := by
      simp only [sub_mul]
      rw [integral_sub (int (f := fun q => star (F q g0) * F q g0) ((F0 g0).star.mul (F0 g0)))
        (int (f := fun q => f q * F q g0) (fc.mul (F0 g0))), ← integral_complex_ofReal]
      simp [show ∫ q, f q * F q g0 ∂ν = 0 from e, Complex.conj_mul']
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun q => (star (F q g0) - f q) * F q g0)
      (C := (∫ q, ‖F q g0‖ ^ 2 ∂ν) / M / 2 * M) (ae_of_all _ fun q => by
        rw [norm_mul]; exact mul_le_mul (fa q).le (hM q trivial) (norm_nonneg _) (by positivity))
    rw [← e1, Complex.norm_real, Real.norm_of_nonneg I0.le, probReal_univ, mul_one, div_right_comm,
      div_mul_cancel₀ _ M0.ne'] at this
    linarith
  set W := Submodule.span ℂ (Set.range fun p : (A ⧸ Λ) × (A ⧸ Λ) => fun k => f (p.1 * k * p.2))
  have Wc : ∀ w ∈ W, Continuous w := fun w hw => Submodule.span_induction (by
    rintro _ ⟨p, rfl⟩; fun_prop) continuous_const (fun _ _ _ _ => Continuous.add)
    (fun c _ _ h => h.const_smul c) hw
  have Wt : ∀ w ∈ W, (fun k => w ((a : A ⧸ Λ)⁻¹ * k)) ∈ W := fun w hw => Submodule.span_induction (by
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨(p.1 * (a : A ⧸ Λ)⁻¹, p.2), by simp [mul_assoc]⟩) W.zero_mem
    (fun _ _ _ _ => W.add_mem) (fun c _ _ h => W.smul_mem c h) hw
  let L' : W →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun w => L w.1
      map_add' := fun x y => funext fun g => by
        simp only [L, Submodule.coe_add, Pi.add_apply, add_mul]
        exact integral_add (int ((Wc _ x.2).mul (F0 g))) (int ((Wc _ y.2).mul (F0 g)))
      map_smul' := fun c x => funext fun g => by simp [L, mul_assoc, integral_const_mul] }
  let T : (H → ℂ) →ₗ[ℂ] (H → ℂ) := LinearMap.funLeft ℂ ℂ (· * s a)
  have hT : ∀ x ∈ L'.range, T x ∈ L'.range := by
    rintro _ ⟨w, rfl⟩
    refine ⟨⟨_, Wt _ w.2⟩, funext fun g => ?_⟩
    change ∫ q, w.1 ((a : A ⧸ Λ)⁻¹ * q) * F q g ∂ν = ∫ q, w.1 q * F q (g * s a) ∂ν
    rw [← integral_mul_left_eq_self _ (a : A ⧸ Λ)]
    simp only [Fm, inv_mul_cancel_left]
  have : Nontrivial L'.range := Submodule.nontrivial_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2
    ⟨_, ⟨⟨f, Submodule.subset_span ⟨(1, 1), by simp⟩⟩, rfl⟩, fun e => L0 (congrFun e g0)⟩)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict hT)
  obtain ⟨⟨_, w, rfl⟩, hv⟩ := hc.exists_hasEigenvector
  exact ⟨c, central_eig hD h (hz a) (Lm _ (Wc _ w.2)) (fun e => hv.2 (Subtype.ext e))
    (congrArg Subtype.val hv.apply_eq_smul)⟩
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K]
variable (K) in
def I1 : Subgroup (IdeleGroup₃ K) where
  carrier := {x | abI x = 1}
  mul_mem' {a b} ha hb := by change abI _ = 1; rw [ideleNorm_mul₃, ha, hb, mul_one]
  one_mem' := ideleNorm_one₂
  inv_mem' {a} ha := by change abI _ = 1; rw [ideleNorm_inv, ha, inv_one]
variable (K) in
def Λ1 : Subgroup (I1 K) := (principalIdele₂ K).range.subgroupOf _
theorem finite_principalIdele_mem_compact {C : Set (IdeleGroup₃ K)} (hC : IsCompact C) : {a : Kˣ | principalIdele₂ K a ∈ C}.Finite := by
  refine Set.Finite.of_finite_image (f := GeneralLinearGroup.scalar (Fin 1))
    ((rat_finite (hC.image (continuous_adelicScalar (ι := Fin 1)))).subset ?_) fun a _ b _ e => ?_
  · rintro _ ⟨a, h, rfl⟩; exact ⟨_, h, adelicScalar_principalIdele a⟩
  · simpa [det_scalar'] using congrArg GeneralLinearGroup.det e
instance locallyCompactSpace_normOne_ideles : LocallyCompactSpace (I1 K) := SymplecticTransfer.locallyCompactSpace_closed_subgroup (isClosed_eq continuous_ideleNorm₃ continuous_const)
instance Λ1disc : DiscreteTopology (Λ1 K) := SymplecticTransfer.disc_of_inter fun C hC =>
  Set.Finite.of_finite_image (f := Subtype.val)
    (((finite_principalIdele_mem_compact (hC.image continuous_subtype_val)).image (principalIdele₂ K)).subset (by
      rintro _ ⟨x, ⟨h, γ, e⟩, rfl⟩; exact ⟨γ, ⟨x, h, e.symm⟩, e⟩)) Subtype.val_injective.injOn
instance Λ1closed : IsClosed (Λ1 K : Set (I1 K)) := Subgroup.isClosed_of_discrete
instance C1cpt : CompactSpace (I1 K ⧸ Λ1 K) := by
  obtain ⟨C, hC, -, h⟩ := idele1_cpt (K := K)
  have hc : IsClosed (I1 K : Set (IdeleGroup₃ K)) := isClosed_eq continuous_ideleNorm₃ continuous_const
  refine ⟨((hc.isClosedEmbedding_subtypeVal.isCompact_preimage hC).image
    QuotientGroup.continuous_mk).of_isClosed_subset isClosed_univ fun q _ => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha⟩ := h x.1 x.2
  refine ⟨⟨principalIdele₂ K a, ideleNorm_principal_eq_one a⟩ * x, ha, QuotientGroup.eq.2 ⟨a⁻¹, ?_⟩⟩
  simp [mul_comm]
section cc
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
def sc1 : I1 K →* G1 K ι := (scH.comp (I1 K).subtype).codRestrict _ fun x => mem_normOneSubgroup.2 (by
  change abI (adelicDet (scA x.1)) = 1
  rw [adelicDet_adelicScalar, idelicNorm_pow, x.2, one_pow])
theorem Cusp.scalar (π : Cusp K ι) (z : IdeleGroup₃ K) : ∃ c : ℂ, ∀ φ ∈ π.1, ∀ g, φ (scA z * g) = c * φ g := by
  obtain ⟨⟨s, hs⟩, μ, D, hμ, hD, h⟩ := π.2
  have d : (dK K : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := K)).ne'
  set t := Real.log (abI z) / dK K
  obtain ⟨c, hc⟩ := central_scalar hD h sc1 ((continuous_adelicScalar.comp continuous_subtype_val).subtype_mk _)
    (fun a g => Subtype.ext (adelicScalar_comm a.1 g.1)) (Λ1 K) (by
      rintro x ⟨a, e⟩; exact ⟨_, (adelicScalar_principalIdele a).symm.trans (congrArg scA e)⟩) ⟨aI (-t) * z, by
    change abI _ = 1
    rw [ideleNorm_mul₃, ideleNorm_archimedeanScalar, mul_neg, mul_div_cancel₀ _ d, Real.exp_neg, Real.exp_log (ideleNorm_pos₂ _),
      inv_mul_cancel₀ (ideleNorm_pos₂ _).ne']⟩
  refine ⟨Complex.exp (s * t) * c, fun φ hφ g => ?_⟩
  have := congrFun (hc _ ⟨φ, hφ, rfl⟩) (pj g)
  change φ ((pj g).1 * scA (aI (-t) * z)) = c * φ (pj g).1 at this
  have e : scA z * g = scA (aI t) * (scA (aI (tG g)) * ((pj g).1 * scA (aI (-t) * z))) := by
    rw [← mul_assoc (scA _) (pj g).1, adelicScalar_mul_normOneProj, ← adelicScalar_comm, ← mul_assoc, ← adelicScalar_mul, aI_neg_eq_inv, mul_inv_cancel_left]
  rw [e, hs φ hφ, hs φ hφ, this, hs.eq hφ g]; ring
theorem Cusp.cc_unique (π : Cusp K ι) {ω ω'} (h : π.IsCC ω) (h' : π.IsCC ω') : ω = ω' := by
  obtain ⟨φ, hφ, g, h0⟩ := π.exists_ne
  exact Hecke.ext' fun z => mul_right_cancel₀ h0 ((h φ hφ z g).symm.trans (h' φ hφ z g))
theorem Cusp.exists_cc (π : Cusp K ι) : ∃ ω, π.IsCC ω := by
  obtain ⟨φ, hφ, g, h0⟩ := π.exists_ne
  choose c hc using π.scalar
  refine ⟨Hecke.mk' c ?_ (fun x y => mul_right_cancel₀ h0 ?_) (fun a => mul_right_cancel₀ h0 ?_),
    fun φ h z => hc z φ h⟩
  · rw [show c = fun z => φ (scA z * g) / φ g from funext fun z => by rw [hc z φ hφ, mul_div_cancel_right₀ _ h0]]
    exact ((π.cont hφ).comp (continuous_adelicScalar.mul continuous_const)).div_const _
  · rw [← hc _ φ hφ, adelicScalar_mul, mul_assoc, hc _ φ hφ, hc _ φ hφ, mul_assoc]
  · rw [← hc _ φ hφ, adelicScalar_principalIdele, π.rat hφ, one_mul]
end cc
theorem cc : T.CentralCharacterExistsUnique := fun _ _ _ _ π _ => π.exists_cc.imp fun _ h => ⟨h, fun _ h' => π.cc_unique h' h⟩
theorem scalar_det {A : Type} [CommRing A] (g : GL (Fin 1) A) :
    GeneralLinearGroup.scalar (Fin 1) (GeneralLinearGroup.det g) = g := Units.ext (by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [GeneralLinearGroup.scalar])
theorem adelicScalar_adelicDet (g : GA K (Fin 1)) : scA (adelicDet g) = g :=
  Prod.ext (Prod.ext (funext fun _ => scalar_det _) (funext fun _ => scalar_det _)) (scalar_det _)
theorem adelicDet_adelicScalar_fin_one (z : IdeleGroup₃ K) : adelicDet (scA z : GA K (Fin 1)) = z := by simp [adelicDet_adelicScalar]
theorem fd_le {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsMulLeftInvariant] {D C : Set H}
    (hD : IsFundamentalDomain Γ D μ) (h : ∀ x, ∃ γ ∈ Γ, γ * x ∈ C) : μ D ≤ μ C := by
  rw [hD.measure_eq_tsum C]
  refine (measure_mono fun x hx => ?_).trans (measure_iUnion_le _)
  obtain ⟨γ, a, b⟩ := h x
  exact Set.mem_iUnion.2 ⟨⟨γ, a⟩⁻¹, Set.mem_smul_set_iff_inv_smul_mem.2 (by rw [inv_inv]; exact b), hx⟩
theorem cusp_one {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] {D : Set H}
    (hD : IsFundamentalDomain Γ D μ) (h : μ D < ⊤) : SymplecticTransfer.CuspRep Γ ∅ μ D (Submodule.span ℂ {1}) := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using h⟩
  have n0 : (1 : H → ℂ) ≠ 0 := one_ne_zero
  refine ⟨⟨fun φ hφ => ?_, fun g φ hφ => ?_, fun φ hφ ha => ?_⟩, by simp, fun τ hτ _ => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hφ
    exact ⟨continuous_const (y := c • (1 : ℂ)), fun _ _ _ => rfl, memLp_const (c • (1 : ℂ)), fun _ h => h.elim⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hφ
    exact hφ
  · have m1 : MemLp (1 : H → ℂ) 2 (μ.restrict D) := memLp_const _
    have : hφ.2.2.1.toLp φ ∈ closure (Submodule.span ℂ {m1.toLp 1} : Set _) :=
      EMetric.mem_closure_iff.2 fun ε hε => by
        obtain ⟨ψ, a, b⟩ := ha ε hε
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
        refine ⟨c • m1.toLp 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), lt_of_eq_of_lt ?_ b⟩
        rw [← MemLp.toLp_const_smul, Lp.edist_toLp_toLp]
    rw [(Submodule.closed_of_finiteDimensional _).closure_eq] at this
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 this
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff] at e
    exact Submodule.mem_span_singleton.2 ⟨c, eq_of_ae hD (continuous_const (y := c • (1 : ℂ))) hφ.1 (fun _ _ _ => rfl) hφ.2.1 e⟩
  · exact ((nonzero_span_atom _ n0).le_iff.1 hτ)
theorem isCusp_one : IsCusp (Submodule.span ℂ {1} : Submodule ℂ (GA K (Fin 1) → ℂ)) := by
  obtain ⟨D, -, hD⟩ := LocalHarmonicAnalysis.exists_fd (Γ1 K (Fin 1))
  obtain ⟨C, hC, -, h⟩ := idele1_cpt (K := K)
  refine ⟨⟨0, fun φ hφ t g => ?_⟩, Measure.haar, D, inferInstance, hD _, ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hφ
    simp
  have e : 𝒩 K (Fin 1) = ∅ := Set.eq_empty_of_forall_notMem fun U ⟨c, ⟨b, hb⟩, _⟩ =>
    hb.ne (Subsingleton.elim _ _)
  rw [e, Submodule.map_span, Set.image_singleton]
  refine cusp_one (hD _) ((fd_le (hD _) fun x => ?_).trans_lt
    (isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage (hC.image continuous_adelicScalar)).measure_lt_top)
  obtain ⟨a, ha⟩ := h _ (mem_normOneSubgroup.1 x.2)
  exact ⟨⟨_, rat_mem (GeneralLinearGroup.scalar _ a)⟩, ⟨_, rfl⟩, _, ha, by
    rw [adelicScalar_mul, adelicScalar_principalIdele, adelicScalar_adelicDet]; rfl⟩
theorem charCusp : CharCusp := fun K _ _ χ => by
  have := Cusp.isCusp_tw ⟨_, isCusp_one⟩ χ
  rw [Submodule.map_span, Set.image_singleton] at this
  convert this using 1
  rw [chV]; congr 2; funext g; exact (mul_one _).symm
instance : Fact CharCusp := ⟨charCusp⟩
theorem Cusp.IsChar.isCentralCharacter_of_isChar {π : Cusp K (Fin 1)} {χ} (h : π.IsChar χ) : π.IsCC χ := fun φ hφ z g => by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h ▸ hφ)
  simp only [Pi.smul_apply, smul_eq_mul, adelicDet_mul, adelicDet_adelicScalar_fin_one, map_mul, Units.val_mul]; ring
theorem Cusp.IsCC.isChar {π : Cusp K (Fin 1)} {χ} (h : π.IsCC χ) : π.IsChar χ := by
  refine ((nonzero_span_atom (K := ℂ) (fun g : GA K (Fin 1) => (χ.χ (adelicDet g) : ℂ)) (fun e => (χ.χ (adelicDet 1)).ne_zero (congrFun e 1))).le_iff.1
    fun φ hφ => Submodule.mem_span_singleton.2 ⟨φ 1, funext fun g => ?_⟩).resolve_left π.ne
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← h φ hφ, adelicScalar_adelicDet, mul_one]
theorem gl1 : T.GL1CuspFormsAreHeckeCharacters := ⟨charCusp, fun _ _ _ π =>
  π.exists_cc.imp fun _ h => ⟨h.isChar, fun _ h' => π.cc_unique h'.isCentralCharacter_of_isChar h⟩⟩
end AutomorphicRepresentationsGL
end
end
section
open Filter Topology
noncomputable section
namespace AutomorphicRepresentationsGL
theorem ext_hom {A B : Type} [CommGroup A] [CommGroup B] (f : B →* A) (g : B →* ℂˣ) (h : f.ker ≤ g.ker) :
    ∃ χ : A →* ℂˣ, ∀ b, χ (f b) = g b := by
  let _ : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have : z ≠ 0 := by rintro rfl; exact a.toMul.ne_zero (by rw [← hz, zero_pow hn])
    exact ⟨Additive.ofMul (Units.mk0 z this), Additive.toMul.injective (Units.ext (by simpa using hz))⟩
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive ℂˣ)
  obtain ⟨χ, e⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (QuotientGroup.kerLift f).toAdditive (QuotientGroup.kerLift_injective f)
    (QuotientGroup.lift f.ker g h).toAdditive
  exact ⟨χ.toMultiplicativeRight.comp (MonoidHom.id _) , fun b => DFunLike.congr_fun e (Additive.ofMul (b : B ⧸ f.ker))⟩
theorem extend_char {A : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] (U Λ : Subgroup A)
    (hU : IsOpen (U : Set A)) (c : U →* ℂˣ) (hc : Continuous c) (h : ∀ u : U, u.1 ∈ Λ → c u = 1) :
    ∃ χ : A →* ℂˣ, Continuous χ ∧ (∀ a ∈ Λ, χ a = 1) ∧ ∀ u : U, χ u = c u := by
  obtain ⟨χ, e⟩ := ext_hom (U.subtype.coprod Λ.subtype) (c.comp (MonoidHom.fst _ _)) (by
    rintro ⟨u, l⟩ hu
    have : u.1 = l.1⁻¹ := eq_inv_of_mul_eq_one_left hu
    exact h u (this ▸ inv_mem l.2))
  have e1 : ∀ u : U, χ u = c u := fun u => by simpa using e (u, 1)
  refine ⟨χ, continuous_of_continuousAt_one χ ?_, fun a ha => by simpa using e (1, ⟨a, ha⟩), e1⟩
  refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) (hU.mem_nhds (one_mem _))
  exact hc.congr fun u => (e1 u).symm
theorem conj_mem_of_eq_ker {Γ A : Type} [Group Γ] [Group A] {H K : Subgroup Γ} (ξ : H →* A) (le : K ≤ H)
    (h : ∀ g : H, (g : Γ) ∈ K ↔ ξ g = 1) {s} (hs : s ∈ H) {g} (hg : g ∈ K) : s * g * s⁻¹ ∈ K :=
  (h (⟨s, hs⟩ * ⟨g, le hg⟩ * (⟨s, hs⟩ : H)⁻¹)).2 (by
    rw [map_mul, map_mul, (h ⟨g, le hg⟩).1 hg, mul_one, map_inv, mul_inv_cancel])
end AutomorphicRepresentationsGL
end
end
