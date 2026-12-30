import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Spectrum.HilbertSpaceLemmas
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Spectrum.GodementBound

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator InnerProductSpace

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Arcs (Bump zInf)
open GeneralLinearForms.ArchimedeanModels (cvC)
namespace Spec
variable {n : ℕ}

theorem isFlatAutomorphic_zero₂ : Fa (0 : Fn n) := ⟨⟨⟨continuous_const, 0, fun _ => by simp⟩, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
theorem cuspidal_zero₂ : IsCuspidalFunction₂ (0 : Fn n) := ⟨fun _ _ _ => rfl, fun _ _ _ _ => by simp [avg]⟩
theorem cuspidal_smul_add (c : ℂ) {f f' : Fn n} (h : Continuous f) (h' : Continuous f') (u : IsCuspidalFunction₂ f) (u' : IsCuspidalFunction₂ f') : IsCuspidalFunction₂ (c • f + f') := by
  refine ⟨fun γ g q => by simp [u.1 γ g q, u'.1 γ g q], fun i a b g => ?_⟩
  have V := adelicAnalysis_average_holds ℚ (Blk n i)
  have e := u.2 i a b g
  have e' := u'.2 i a b g
  have k : Continuous fun x : Blk n i → Ad ℚ => (uni x * g : G ℚ n) := GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace.cont_uni.mul continuous_const
  unfold avg at e e' ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add ((V.int _ (h.comp' k)).const_mul c) (V.int _ (h'.comp' k)), integral_const_mul, e, e', mul_zero, add_zero]
theorem Bz_conj_of_Fa {f : Fn n} (h : Fa f) : GodementJacquet.IsBoundedAutomorphicScalarFixed fun g => conj (f g) :=
  ⟨continuous_conj.comp h.cont, h.bdd.imp fun _ b g => by simpa using b g, fun γ g q => congrArg conj (h.inv γ g q), fun x g => congrArg conj (h.flat x g)⟩
theorem avg_conj {ι : Type} [Fintype ι] (F : (ι → Ad ℚ) → ℂ) : avg (fun x => conj (F x)) = conj (avg F) := by
  unfold avg
  exact _root_.integral_conj
theorem Cu_conj_of_Cu {f : Fn n} (u : IsCuspidalFunction₂ f) : IsCuspidalFunction₂ fun g => conj (f g) :=
  ⟨fun γ g q => congrArg conj (u.1 γ g q), fun i a b g =>
    (avg_conj fun x : Blk n i → Ad ℚ => f (uni x * g)).trans (by rw [u.2 i a b g, map_zero])⟩

variable (H : HilbertSpaceProperties n)
def cusps : Submodule ℂ (Fn n) where
  carrier := {f | Fa f ∧ IsCuspidalFunction₂ f}
  zero_mem' := ⟨isFlatAutomorphic_zero₂, cuspidal_zero₂⟩
  add_mem' {f f'} h h' := by
    simpa using And.intro (H.emb.choose_spec 1 f f' h.1 h'.1).1 (cuspidal_smul_add 1 h.1.cont h'.1.cont h.2 h'.2)
  smul_mem' c f h := by
    have := And.intro (H.emb.choose_spec c f 0 h.1 isFlatAutomorphic_zero₂).1 (cuspidal_smul_add c h.1.cont isFlatAutomorphic_zero₂.cont h.2 cuspidal_zero₂)
    rwa [add_zero] at this

theorem exists_emb : ∃ E : cusps H →ₗ[ℂ] Lp ℂ 2 (slabMeasure n), ∀ f, nrm f.1 = ‖E f‖ ∧ ∀ f', ip f.1 f'.1 = ⟪E f', E f⟫_ℂ := by
  obtain ⟨e, he⟩ := H.emb
  have z : e 0 = 0 := by simpa using (he 1 0 0 isFlatAutomorphic_zero₂ isFlatAutomorphic_zero₂).2.1
  exact ⟨⟨⟨fun f => e f.1, fun f f' => by simpa using (he 1 f.1 f'.1 f.2.1 f'.2.1).2.1⟩, fun c f => by simpa [z] using (he c f.1 0 f.2.1 isFlatAutomorphic_zero₂).2.1⟩,
    fun f => ⟨(he 1 f.1 f.1 f.2.1 f.2.1).2.2.2, fun f' => (he 1 f.1 f'.1 f.2.1 f'.2.1).2.2.1⟩⟩

include H in
theorem sq_eq {f : Fn n} (h : Fa f) : ∫⁻ g, ‖f g‖ₑ ^ 2 ∂slabMeasure n = ENNReal.ofReal (nrm f) ^ 2 := by
  have := H.fin
  obtain ⟨C, hC⟩ := h.bdd
  have i : Integrable (fun g => ‖f g‖ ^ 2) (slabMeasure n) :=
    (MemLp.of_bound h.cont.aestronglyMeasurable C (.of_forall hC) : MemLp f 2 _).norm.integrable_sq
  rw [nrm, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => sq_nonneg _)]
  exact lintegral_congr fun g => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

include H in
theorem one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fn n, Fa f → ∫⁻ g, ‖f g‖ₑ ∂slabMeasure n ≤ ENNReal.ofReal (C * nrm f) := by
  have := H.fin
  refine ⟨√((slabMeasure n).real Set.univ), Real.sqrt_nonneg _, fun f h => ?_⟩
  obtain ⟨C, hC⟩ := h.bdd
  have hp (p : ℝ≥0∞) : MemLp f p (slabMeasure n) := .of_bound h.cont.aestronglyMeasurable C (.of_forall hC)
  rw [← ofReal_integral_norm_eq_lintegral_enorm (memLp_one_iff_integrable.1 (hp 1))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := slabMeasure n) Real.HolderConjugate.two_two (f := fun _ => 1) (g := fun y => ‖f y‖)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _) (memLp_const _) (hp _).norm
  simpa [nrm, Real.sqrt_eq_rpow] using this

theorem exists_parts (A : ∀ σ : Class n, CuspidalClassProperties σ) : ∃ V : Class n → Submodule ℂ (cusps H), ∀ σ f, f ∈ V σ ↔ σ.Has f.1 := by
  choose V hV using fun σ => (A σ).sub
  exact ⟨fun σ => (V σ).comap (cusps H).subtype, fun σ f => hV σ f.1⟩

theorem total (hn : 1 ≤ n) (K : St_class) {E : cusps H →ₗ[ℂ] Lp ℂ 2 (slabMeasure n)} (hE : ∀ f, nrm f.1 = ‖E f‖ ∧ ∀ f', ip f.1 f'.1 = ⟪E f', E f⟫_ℂ)
    {V : Class n → Submodule ℂ (cusps H)} (hV : ∀ σ f, f ∈ V σ ↔ σ.Has f.1) (f : cusps H) : E f ∈ (⨆ σ, (V σ).map E).topologicalClosure := by
  obtain ⟨e, he, hp⟩ := s_PoincareParseval_St_par ℚ n hn
  have m (a i) : ∃ y : cusps H, y.1 = e a i ∧ E y ∈ ⨆ σ, (V σ).map E := by
    rcases he a i with h | ⟨h, ⟨h', s, l⟩, z⟩
    · exact ⟨0, h.symm, by simp⟩
    · have u := (adelicAnalysis_cusp_holds ℚ n _).1 h
      have a' : Fa (e a i) := ⟨⟨⟨h.cont, h.bdd⟩, u.1⟩, z⟩
      have s' : ∀ᶠ v in cofinite, ∃ b, Sat v (e a i) b ∧ Sat v (e a i) b := s
      obtain ⟨σ, hσ, -⟩ := (K n hn).2 (fun v => Classical.epsilon (Sat v (e a i))) _ h.ne
        ⟨a', u, l, s'.mono fun v c => Classical.epsilon_spec (p := Sat v (e a i)) (c.imp fun _ d => d.1)⟩
      exact ⟨⟨_, a', u⟩, rfl, Submodule.mem_iSup_of_mem σ ⟨_, (hV σ _).2 hσ, rfl⟩⟩
  choose y hy hy' using m
  have e1 (f : cusps H) (a i) : ∫ g, conj (f.1 g) * e a i g ∂ConverseTheoremPreliminaries.mu0 ℚ n = ⟪E f, E (y a i)⟫_ℂ := by
    rw [← (hE _).2, hy]
    exact integral_congr_ae (.of_forall fun g => mul_comm _ _)
  have e2 (f : cusps H) : ∫⁻ g, ‖conj (f.1 g)‖ₑ ^ 2 ∂ConverseTheoremPreliminaries.mu0 ℚ n = ‖E f‖ₑ ^ 2 := by
    rw [← ofReal_norm (E f), ← (hE f).1, ← sq_eq H f.2.1]
    exact lintegral_congr fun g => by rw [← ofReal_norm, ← ofReal_norm, norm_conj]
  refine mem_closure_of_parseval _ (fun a i => E (y a i)) hy' (fun x hx a => ?_) ?_
  · obtain ⟨x, rfl⟩ : x ∈ LinearMap.range E := (iSup_le fun σ => LinearMap.map_le_range : _ ≤ LinearMap.range E) hx
    simpa only [e1, e2] using (hp _ (Bz_conj_of_Fa x.2.1)).1 a
  · simpa only [e1, e2] using (hp _ (Bz_conj_of_Fa f.2.1)).2 (Cu_conj_of_Cu f.2.2)

theorem unit_ae {M : (Ad ℚ)ˣ} (hM : IsModulus₂ Set.univ M) : ∀ᶠ v in cofinite, ‖pv v M.val‖ = 1 := by
  have h1 : {u : Pl ℚ | ¬ ‖pv u (M⁻¹).val‖ ≤ 1}.Finite := (adelic_analysis_basis_statement ℚ).ae (M⁻¹).val
  refine Filter.Eventually.mono (p := fun u => ‖pv u (M⁻¹).val‖ ≤ 1) h1 fun u m2 => ?_
  have m1 : ‖pv u M.val‖ ≤ 1 := hM.2.1 u
  have m3 : ‖pv u M.val‖ * ‖pv u (M⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
  have p1 := norm_nonneg (pv u M.val)
  have p2 := norm_nonneg (pv u (M⁻¹).val)
  nlinarith

theorem sph_of_lev {M : (Ad ℚ)ˣ} {f : Fn n} (h : Lev Set.univ M f) {v : Pl ℚ} (hv : ‖pv v M.val‖ = 1) : Sph v f := fun x hx g => by
  have J := (adelicAnalysis_aux_three_holds ℚ n).jF v x
  have N : Near Set.univ 0 1 (finitePlaceEmbedding v x : G ℚ n) := Steinberg.Base.near_one.2 ⟨by simp [J.1], fun w => by
    by_cases d : w = v
    · subst d; rw [J.2.1]; exact hx
    · rw [J.2.2 w d]; exact one_mem _⟩
  refine h _ g ⟨N.1, N.2.1, fun w => ⟨(N.2.2 w).1, fun a b => ?_⟩⟩
  by_cases d : w = v
  · subst d; simpa [hv] using (N.2.2 w).2 a b
  · rw [J.2.2 w d]; simp

theorem closed {σ : Class n} (A : CuspidalClassProperties σ) {M : (Ad ℚ)ˣ} (hM : IsModulus₂ Set.univ M) : IsClosed {w : AdelicBoundedContinuous ℚ n | σ.Has w ∧ Lev Set.univ M w} := by
  obtain ⟨η, hη⟩ := A.cen
  obtain ⟨ψ, ψ0, hψ⟩ := σ.ex
  have ae : ∀ᶠ v in cofinite, (σ.sat v).card = n ∧ ‖pv v M.val‖ = 1 := (hψ.sat.mono fun _ c => c.1).and (unit_ae hM)
  obtain ⟨⟨W, hc, hW⟩, -⟩ := smooth_vectors_aux_two ℚ n η {v | ¬((σ.sat v).card = n ∧ ‖pv v M.val‖ = 1)} Set.univ σ.sat M fun v hv => (not_not.1 hv).1
  have z (x) : η (zr ℚ x) = 1 := by
    obtain ⟨g, hg⟩ := Function.ne_iff.1 ψ0
    exact mul_right_cancel₀ hg ((((hη ψ hψ).2 _ g).symm.trans (hψ.flat x g)).trans (one_mul _).symm)
  convert hc using 1
  refine Set.ext fun w => ⟨fun ⟨h, l⟩ => ?_, fun h => ?_⟩
  · by_cases e : (w : Fn n) = 0
    · rw [show w = 0 from DFunLike.coe_injective e]; exact W.zero_mem
    · exact (hW w).2 ⟨⟨h.cu, (hη _ h).2, fun v hv => σ.sph v _ e h (sph_of_lev l (not_not.1 hv).2)⟩, l⟩
  · obtain ⟨⟨u, c, s⟩, l⟩ := (hW w).1 h
    exact ⟨⟨⟨⟨⟨w.continuous, _, w.norm_coe_le_norm⟩, u.1⟩, fun x g => by rw [c, z, one_mul]⟩, u, ⟨M, hM, l⟩, ae.mono fun v hv => s v (not_not.2 hv)⟩, l⟩

end Spec
open Spec

theorem s_dense (H : HilbertPeterssonConvolutionStatement) (K : St_class) : St_dense := by
  intro n hn f a u ε ε0
  obtain ⟨E, hE⟩ := exists_emb (H n hn)
  obtain ⟨V, hV⟩ := exists_parts (H n hn) (K n hn).1
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.1 (total _ hn K hE hV ⟨f, a, u⟩) ε ε0
  rw [← Submodule.map_iSup] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨φ, hφ, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp V y).1 hy
  refine ⟨φ.support, fun σ => (φ σ).1, fun σ => (hV σ _).1 (hφ σ), ?_⟩
  rw [dist_eq_norm, ← map_sub, ← (hE _).1] at d
  simpa [Finsupp.sum] using d.le

theorem s_proj (H : HilbertPeterssonConvolutionStatement) (K : St_class) : St_proj := by
  rintro n hn Φ β a u ⟨M, hM, l⟩ hβ
  have A := (K n hn).1
  obtain ⟨E, hE⟩ := exists_emb (H n hn)
  obtain ⟨V, hV⟩ := exists_parts (H n hn) A
  obtain ⟨Kc, α, cK, ker, hα⟩ := exists_kern M hβ
  obtain ⟨C, C0, hC⟩ := godement hn cK ker
  obtain ⟨C', C0', hC'⟩ := one_le (H n hn)
  have sa := GeneralLinearForms.Proofs₂.GodementComplexKernels.cpt cK ker.sup
  have b (f : cusps (H n hn)) (g) : ‖cvC α f.1 g‖ ≤ C * C' * ‖E f‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm, mul_assoc, ENNReal.ofReal_mul C0, ← (hE f).1]
    exact (hC _ f.2.1.cont f.2.2 f.2.1.flat g).trans (mul_le_mul_right (hC' _ f.2.1) _)
  have i (f : cusps (H n hn)) (g) : Integrable (fun y => α y * f.1 (g * y)) Measure.haar := by
    simpa using GeneralLinearForms.Proofs₂.GodementComplexKernels.int_term ker.cont sa f.2.1.cont g 1
  let T : cusps (H n hn) →ₗ[ℂ] AdelicBoundedContinuous ℚ n :=
    { toFun f := .ofNormedAddCommGroup (cvC α f.1) (GeneralLinearForms.Proofs₂.GodementComplexKernels.continuous_complexConvolution ker.cont sa f.2.1.cont) _ (b f)
      map_add' f f' := BoundedContinuousFunction.ext fun g =>
        (integral_congr_ae (.of_forall fun y => mul_add _ _ _)).trans (integral_add (i f g) (i f' g))
      map_smul' c f := BoundedContinuousFunction.ext fun g =>
        (integral_congr_ae (.of_forall fun y => mul_left_comm _ _ _)).trans (integral_const_mul c fun y => α y * f.1 (g * y)) }
  obtain ⟨φ, hφ, s⟩ := split E T (C := C * C') (fun f => (BoundedContinuousFunction.norm_le (by positivity)).2 (b f)) V
    (fun σ σ' d f hf f' hf' => ((hE f').2 f).symm.trans ((A σ').orth σ _ _ d.symm ((hV _ _).1 hf') ((hV _ _).1 hf)))
    (fun σ => {w | σ.Has w ∧ Lev Set.univ M w}) (fun σ => closed (A σ) hM)
    (fun σ f hf => ⟨((A σ).arcs _).1.2 (ker.inClass cK (((A σ).arcs _).1.1 ((hV _ _).1 hf))), ker.level _⟩) (total _ hn K hE hV ⟨Φ, a, u⟩)
  refine ⟨fun σ => φ σ, fun σ => (hφ σ).1, ?_⟩
  rw [show sm β Φ = T ⟨Φ, a, u⟩ from hα Φ a.cont l]
  have s' : Tendsto (fun F : Finset (Class n) => ∑ σ ∈ F, φ σ) atTop (𝓝 (T ⟨Φ, a, u⟩)) := s
  have t := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 s'
  simp only [BoundedContinuousFunction.coe_sum] at t
  exact t

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
