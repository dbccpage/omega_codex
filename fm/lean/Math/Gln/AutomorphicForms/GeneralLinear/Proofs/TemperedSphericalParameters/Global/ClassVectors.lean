import Gln.AutomorphicForms.GeneralLinear.TemperedSphericalParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.ConjugateClass
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.InnerProductTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalSphericalParametersProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.PoincareParseval GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜]

def IsCuspFormOfClass (f : Form k) (φ : G k f.n → ℂ) : Prop := ∃ h : IsCuspForm φ, Same f ⟨f.n, f.pos, φ, h⟩

omit [AdeleTopologyProperties k] in
theorem IsCuspFormOfClass.of {f : Form k} {φ} (h : InCuspidalClass f φ) : IsCuspFormOfClass f φ := ⟨h.1, h.2.1⟩

omit [AdeleTopologyProperties k] in
theorem exists_common_satake_of_wc {f : Form k} {φ} (h : IsCuspFormOfClass f φ) : ∃ (S : Finset (Pl k)) (a : Sys k), ∀ v ∉ S, Sat v f.φ (a v) ∧ Sat v φ (a v) := by
  obtain ⟨hc, hs⟩ := h
  have : ∀ v, ∃ a, (∃ a, Sat v f.φ a ∧ Sat v φ a) → Sat v f.φ a ∧ Sat v φ a := fun v => by
    by_cases e : ∃ a, Sat v f.φ a ∧ Sat v φ a
    · exact e.imp fun a ha _ => ha
    · exact ⟨0, fun e' => absurd e' e⟩
  choose a ha using this
  have fin : {v : Pl k | ¬ ∃ a, Sat v f.φ a ∧ Sat v φ a}.Finite := hs
  exact ⟨fin.toFinset, a, fun v hv => ha v (by_contra fun e => hv (fin.mem_toFinset.2 e))⟩

theorem exists_in_and_forall_wc (b : ConverseTheoremPreliminaries.St_base) {f : Form k} {w : AdelicBoundedContinuous k f.n} (h : IsCuspFormOfClass f w) : ∃ η, ∃ S : Set (Pl k), ∃ a, In η S a w ∧ ∀ w' : AdelicBoundedContinuous k f.n, In η S a w' → ⇑w' ≠ 0 → IsCuspFormOfClass f w' := by
  obtain ⟨S, a, ha⟩ := exists_common_satake_of_wc h
  obtain ⟨η, -, h2, -⟩ := (b.chr k).1 ⟨f.n, f.pos, w, h.1⟩
  refine ⟨η, S, a, ⟨(b.cusp k f.n w).1 h.1, h2, fun v hv => (ha v hv).2⟩, fun w' h1 h4 =>
    ⟨(b.cusp k f.n w').2 w'.continuous h1.1 (fun z => ⟨_, h1.2.1 z⟩) ⟨_, w'.norm_coe_le_norm⟩ h4, ?_⟩⟩
  exact S.eventually_cofinite_notMem.mono fun v hv => ⟨a v, (ha v hv).1, h1.2.2 v hv⟩

theorem Wc_cb_of_ne_zero (b : ConverseTheoremPreliminaries.St_base) (hsp : SmoothVectors₃.LevelEigenspaceClosed) {P : AdelicFactorPlace k 𝕜} {f : Form k} (A : PlaceFactorProperties P f.n) (hP : P.Inf) {X : Type} [MeasurableSpace X] {m : Measure X} [SFinite m] {β : X → ℂ}
    (hβ : Integrable β m) {r : X → GL (Fin f.n) 𝕜} (hj : Measurable fun x => P.j (r x)) {w : AdelicBoundedContinuous k f.n} (h : IsCuspFormOfClass f w) (hne : ⇑(cb hβ hj w) ≠ 0) : IsCuspFormOfClass f (cb hβ hj w) := by
  obtain ⟨η, S, a, h1, h2⟩ := exists_in_and_forall_wc b h
  exact h2 _ (in_cb_of_in_translate b _ hj w η S a (fun v hv => (h1.2.2 v hv).1) fun x _ =>
      ((hsp k f.n η S ∅ a 1 fun v hv => (h1.2.2 v hv).1).2 w).1 _ (fun u _ => (A.ap u (hP.fin u)).1 _) h1) hne

theorem ip_right_translate_eq_of_Wc (b : ConverseTheoremPreliminaries.St_base) (wa : AdelicAnalysis.CharacterWeakApproximation) (sl : ReductionTheory.St_sl) {f : Form k} {φ ψ} (hφ : IsCuspFormOfClass f φ) (hψ : IsCuspFormOfClass f ψ) (y : G k f.n) : ip (fun g => φ (g * y)) ψ = ip φ fun g => ψ (g * y⁻¹) := by
  obtain ⟨B, hsl⟩ := sl k f.n f.pos
  obtain ⟨ηf, f1, -, f3⟩ := (b.chr k).1 f
  have same : ∀ χ : G k f.n → ℂ, IsCuspFormOfClass f χ → ∀ z g, χ (blockScalarDiagonal f.n z * g) = ηf z * χ g := fun χ hχ => by
    obtain ⟨hc, hs⟩ := hχ
    obtain ⟨η, h1, h2, h3⟩ := (b.chr k).1 ⟨f.n, f.pos, χ, hc⟩
    have : η = ηf := InnerProductTranslation.char_eq wa h1 f1 (by
      filter_upwards [hs] with v ⟨a, a1, a2⟩
      exact ⟨a.prod, (h3 v a a2).2, (h3 v a a2).1, (f3 v a a1).1⟩)
    rw [← this]; exact h2
  have n1 : ∀ z, ηf z * conj (ηf z) = 1 := fun z => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, f1.abs]; simp
  have pip : ∀ F F' : G k f.n → ℂ, per 0 (fun g => F g * conj (F' g)) = ip F F' := fun F F' => by
    unfold per ip mu0; simp
  obtain ⟨Ca, hCa⟩ := hφ.1.bdd
  obtain ⟨Cb, hCb⟩ := hψ.1.bdd
  have := (hsl 0 (Ca * Cb) (fun g => φ g * conj (ψ (g * y⁻¹))) (hφ.1.cont.mul (Complex.continuous_conj.comp (hψ.1.cont.comp (continuous_mul_const _)))).measurable
    (fun γ g _ => by
      beta_reduce
      rw [mul_assoc, show φ (rat γ * g) = φ g from hφ.1.inv γ g, show ψ (rat γ * (g * y⁻¹)) = _ from hψ.1.inv γ _])
    (fun g => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hCa _) (hCb _) (norm_nonneg _) ((norm_nonneg _).trans (hCa 1)))
    (fun x g => by
      rw [mul_assoc, same φ hφ, same ψ hψ, map_mul]
      have := n1 (zr k x)
      simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
      linear_combination (φ g * conj (ψ (g * y⁻¹))) * this)).2.2.1 y
  simp only [mul_inv_cancel_right, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at this
  rw [← pip, ← pip]
  exact this

theorem exists_inner_translate_ne_zero (b : ConverseTheoremPreliminaries.St_base) (wa : AdelicAnalysis.CharacterWeakApproximation) (sl : ReductionTheory.St_sl) (slz : ConverseTheoremPreliminaries.SliceMeasureIntegration) (no : ClassAdmissibility.St_no) (lvM : DeterminantOperators.TranslateIntegralHasLevel) (clX : ClassAdmissibility.ClassRightTranslate) {f : Form k} {θ u} (hθ : IsCuspFormOfClass f θ) (hu : InCuspidalClass f u) :
    ∃ w, ip θ (fun g => u (g * w)) ≠ 0 := by
  obtain ⟨S, a, ha⟩ := exists_common_satake_of_wc hθ
  obtain ⟨m, M, _, -, ⟨c1, -, c2⟩, -, c3⟩ := lvM k ⟨f.n, f.pos, θ, hθ.1⟩ S a fun v hv => (ha v hv).2
  have hC : InCuspidalClass f fun g => ∫ y, θ (g * y) ∂m := ⟨c1, S.eventually_cofinite_notMem.mono fun v hv => ⟨a v, (ha v hv).1, c3 v hv⟩, c2⟩
  obtain ⟨x, hx⟩ := no k f _ u hC hu
  rw [ip_right_translate_eq_of_Wc b wa sl (.of hC) (.of hu)] at hx
  have hx' := clX k f u x⁻¹ hu
  obtain ⟨t, rfl⟩ := exists_boundedContinuous_of_cuspForm hθ.1
  obtain ⟨u', hu'⟩ := exists_boundedContinuous_of_cuspForm hx'.1
  have := (slz k f.n f.pos).1
  have e := ip_cb_left_eq_integral (m := m) (β := fun _ => 1) (integrable_const _) measurable_id t u'
  by_contra hn
  push Not at hn
  apply hx
  rw [← hu']
  refine Eq.trans ?_ (e.trans ((integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _)))
  · congr 1
    funext g
    simp [cb_apply_eq_integral]
  · beta_reduce
    rw [hu', ip_right_translate_eq_of_Wc b wa sl hθ (.of hx')]
    simp only [mul_assoc, hn, mul_zero]

theorem weakInduction_of_wc (b : ConverseTheoremPreliminaries.St_base) (wa : AdelicAnalysis.CharacterWeakApproximation) (sl : ReductionTheory.St_sl) (slz : ConverseTheoremPreliminaries.SliceMeasureIntegration) (no : ClassAdmissibility.St_no) (lvM : DeterminantOperators.TranslateIntegralHasLevel) (clX : ClassAdmissibility.ClassRightTranslate) (hsp : SmoothVectors₃.LevelEigenspaceClosed) (ipT : ClassAdmissibility.ClassInnerProductProperties) (cjC : GlobalArchimedeanVectors.ArchimedeanConvolutionPreservesLevel)
    {P : AdelicFactorPlace k 𝕜} {f : Form k} (A : PlaceFactorProperties P f.n) (hP : P.Inf) {ν : Measure (GL (Fin f.n) 𝕜)} (hν : IsBiInvariantHaarMeasure ν) {l} {v₀} (h₀ : InCuspidalClass f v₀) (hl : ∀ v, InCuspidalClass f v → WkI ν P.j l v) {θ} (hθ : IsCuspFormOfClass f θ) :
    WkI ν P.j l θ := by
  refine ⟨(hl _ h₀).1, fun F hF g => ?_⟩
  by_contra hne
  have := sf hν
  have hj : Measurable (P.j : GL (Fin f.n) 𝕜 → G k f.n) := A.cont.1.measurable
  obtain ⟨t, rfl⟩ := exists_boundedContinuous_of_cuspForm hθ.1
  have θC : IsCuspFormOfClass f (cb (cci hν hF.1) hj t) := Wc_cb_of_ne_zero b hsp A hP _ hj hθ fun e => hne (congrFun e g)
  obtain ⟨x, hx⟩ := exists_inner_translate_ne_zero b wa sl slz no lvM clX θC h₀
  have φC := clX k f v₀ x h₀
  obtain ⟨w', hw'⟩ := exists_boundedContinuous_of_cuspForm φC.1
  rw [← hw'] at hx φC
  have c2 := (cjC k 𝕜 P f.n ν _ hP hν (cc_star hF.1)).2 f.pos f.φ f.cusp
  simp only [inv_inv, Complex.conj_conj] at c2
  have := (slz k f.n f.pos).1
  have := hν.1
  have := hν.2.2
  have ad : ip (cb (cci hν hF.1) hj t) w' = ip t (cb (cci hν (cc_star hF.1)) hj w') := by
    refine (ip_cb_left_eq_integral (cci hν hF.1) hj t w').trans (Eq.trans ?_ (innerProduct_convolution_right (cci hν (cc_star hF.1)) hj t w').symm)
    rw [← integral_inv_eq_self]
    congr 1
    funext x
    rw [Complex.conj_conj, ip_right_translate_eq_of_Wc b wa sl hθ (.of φC), map_inv, inv_inv]
  rw [ad] at hx
  have ψC : InCuspidalClass f _ := (c2 _ φC).1 fun e => hx (by rw [show ⇑(cb (cci hν (cc_star hF.1)) hj w') = 0 from e]; simp [ip])
  refine (ipT k f _ _ ψC ψC).2.2 ?_
  rw [(c2 _ φC).2 _ ψC, show AdaptedFunctions.cj ν P.j F _ = 0 from funext ((hl _ ψC).2 F hF)]
  simp [ip]

end GeneralLinearForms.Proofs₂.GlobalSphericalParametersProof
