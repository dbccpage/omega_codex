import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.CompactMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorisationAtPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.EulerProductOnePlace GeneralLinearForms.GodementJacquet.AdelicHeight

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k] {u : Pl k} {f : GL (Fin m) (u.adicCompletion k) → ℂ}

theorem unipotent_local_component₂ (hm : St_mat) {y : G k m} (hy : IsUnipotentTrivialColumns₂ 0 y) : Uni (gv u y) := ((((hm (Ad k) m).map _ (pv u)).2.2.2 y).2.2.2 0 hy).1

theorem compactAverage_unipotent_mul (hf : SmN u f) {y : GL (Fin m) (u.adicCompletion k)} (hy : Uni y) (g) : fb u f (y * g) = fb u f g := by
  unfold fb; simp only [mul_assoc, hf.1 y _ hy]

theorem fb_mul_right_of_mem_KO (hc : St_cmp) {x : GL (Fin m) (u.adicCompletion k)} (hx : x ∈ KO u m) (g) : fb u f (g * x) = fb u f g := by
  unfold fb; simp only [mul_assoc]; exact compactMean_mul_left hc u hx fun κ => f (g * κ)

theorem smN_fb_of_smN (hc : St_cmp) (hf : SmN u f) : SmN u (fb u f) :=
  ⟨fun y g hy => compactAverage_unipotent_mul hf hy g, 1, one_ne_zero, fun κ hκ _ g => fb_mul_right_of_mem_KO hc hκ g⟩

theorem fb_localComponent_eq_fb_diagonal (hc : St_cmp) (hf : SmN u f) (ϖ : (u.adicCompletion k)ˣ) {l : Fin m → ℤ} {h : G k m} (hh : h ∈ P u ϖ l) : fb u f (gv u h) = fb u f (dg (wt u ϖ l)) := by
  obtain ⟨y, x, hy, hx, e⟩ := hh
  rw [e, fb_mul_right_of_mem_KO hc hx, compactAverage_unipotent_mul hf hy]

theorem left_u (hc : AdelicGLComponentProperties k m) {F₁ : G k m → ℂ} (r1 : ∀ x h, F₁ (h * finitePlaceEmbedding u x) = F₁ h) (a : GL (Fin m) (u.adicCompletion k)) (g : G k m) : F₁ (finitePlaceEmbedding u a * g) = F₁ g := by
  rw [← r1 ((gv u g)⁻¹ * a * gv u g) g]
  congr 1
  refine hc.ext _ _ (by simp [(hc.jF u _).1]) fun w => ?_
  by_cases e : w = u
  · subst e; simp only [map_mul, (hc.jF w _).2.1]; group
  · simp [(hc.jF u _).2.2 w e]

theorem q_pos (v : Pl k) : 0 < q v := by
  have : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact Nat.cast_pos.2 (Nat.pos_of_ne_zero this)

theorem integrableOn_unipotent_mul_compact (hi : LocalIwasawaDecomposition₃) (hm : St_mat) (hmod : ReductionTheory.St_mod) (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (hcm : St_cmp) (hf : SmN u f) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ)
    {F₁ : G k m → ℂ} (m1 : Measurable F₁) (z1 : IsInvariantUnipotentTrivialColumns 0 F₁) (r1 : ∀ x h, F₁ (h * finitePlaceEmbedding u x) = F₁ h)
    (hH : Integrable (fun h => fb u f (gv u h) * F₁ h) (qm k m 0)) {l : Fin m → ℤ} (hl0 : fb u f (dg (wt u ϖ l)) ≠ 0) :
    IntegrableOn F₁ {g | NK u g} (qm k m 0) := by
  have hc := hcm k m
  have cφ := lc hb hc u (smN_fb_of_smN hcm hf)
  have mN : MeasurableSet {g : G k m | NK u g} := by rw [← P_zero hm u ϖ]; exact (P_clopen hi hb hc u ϖ hϖ 0).2.measurableSet
  have pc := pieceL hi hm hmod hb hl hc u (q_pos u) ϖ hϖ l (fun h => ‖fb u f (gv u h) * F₁ h‖ₑ) (cφ.measurable.mul m1).enorm (fun y g hy => by
    show ‖fb u f (gv u (y * g)) * F₁ (y * g)‖ₑ = _
    rw [map_mul, compactAverage_unipotent_mul hf (unipotent_local_component₂ hm hy), z1 y g hy])
  have e : ∫⁻ g in {g | NK u g}, ‖fb u f (gv u (finitePlaceEmbedding u (dg (wt u ϖ l)) * g)) * F₁ (finitePlaceEmbedding u (dg (wt u ϖ l)) * g)‖ₑ ∂qm k m 0 =
      ‖fb u f (dg (wt u ϖ l))‖ₑ * ∫⁻ g in {g | NK u g}, ‖F₁ g‖ₑ ∂qm k m 0 := by
    rw [← lintegral_const_mul _ m1.enorm]
    refine setLIntegral_congr_fun mN fun g hg => ?_
    show ‖fb u f (gv u (finitePlaceEmbedding u (dg (wt u ϖ l)) * g)) * F₁ (finitePlaceEmbedding u (dg (wt u ϖ l)) * g)‖ₑ = _
    rw [fb_localComponent_eq_fb_diagonal hcm hf ϖ ((P_shift hm hc u ϖ l g).2 hg), left_u hc r1, enorm_mul]
  rw [e] at pc
  have fin : ENNReal.ofReal (q u ^ twoRhoPairing l) * (‖fb u f (dg (wt u ϖ l))‖ₑ * ∫⁻ g in {g | NK u g}, ‖F₁ g‖ₑ ∂qm k m 0) ≠ ⊤ :=
    pc ▸ ((setLIntegral_le_lintegral _ _).trans_lt hH.2).ne
  have f2 := ENNReal.lt_top_of_mul_ne_top_right fin (by simpa using zpow_pos (q_pos u) _)
  exact ⟨m1.aestronglyMeasurable, ENNReal.lt_top_of_mul_ne_top_right f2.ne (by simpa using hl0)⟩

end GeneralLinearForms.Proofs₂.FactorisationAtPlaces
