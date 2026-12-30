import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorisationAtPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.EulerProductOnePlace GeneralLinearForms.GodementJacquet.AdelicHeight

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k] {u : Pl k} {f : GL (Fin m) (u.adicCompletion k) → ℂ}

theorem localZeta_eq_tsum_torus (ϖ : (u.adicCompletion k)ˣ) : LocalTorusSeries u ϖ f = ∑' l : Fin m → ℤ, (q u : ℂ) ^ twoRhoPairing l * fb u f (dg (wt u ϖ l)) := rfl

theorem unipotentCompact_diagonal_mul_iff (hi : LocalIwasawaDecomposition₃) (hm : St_mat) (hc : AdelicGLComponentProperties k m) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {g : G k m} (hg : NK u g) (l : Fin m → ℤ) :
    NK u (finitePlaceEmbedding u (dg (wt u ϖ l)) * g) ↔ l = 0 := by
  have h1 := (P_shift hm hc u ϖ l g).2 hg
  have e : ∀ x : G k m, NK u x ↔ x ∈ P u ϖ 0 := fun x => by rw [P_zero hm u ϖ]; rfl
  rw [e]
  exact ⟨fun h0 => (P_uniq hi u ϖ hϖ _).unique h1 h0, fun h0 => h0 ▸ h1⟩

theorem one (hi : LocalIwasawaDecomposition₃) (hm : St_mat) (hmod : ReductionTheory.St_mod) (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (hcm : St_cmp) (heu : St_eu1) (hf : SmN u f) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ)
    {F₁ : G k m → ℂ} (m1 : Measurable F₁) (z1 : IsInvariantUnipotentTrivialColumns 0 F₁) (r1 : ∀ x h, F₁ (h * finitePlaceEmbedding u x) = F₁ h)
    (hH : Integrable (fun h => fb u f (gv u h) * F₁ h) (qm k m 0)) :
    ∫ h, fb u f (gv u h) * F₁ h ∂qm k m 0 = LocalTorusSeries u ϖ f * ∫ h in {g | NK u g}, F₁ h ∂qm k m 0 ∧ (LocalTorusSeries u ϖ f = 0 ∨ IntegrableOn F₁ {g | NK u g} (qm k m 0)) := by
  have hc := hcm k m
  by_cases all : ∀ l, fb u f (dg (wt u ϖ l)) = 0
  · have z : LocalTorusSeries u ϖ f = 0 := by rw [localZeta_eq_tsum_torus]; simp [all]
    refine ⟨?_, Or.inl z⟩
    rw [z, zero_mul]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun h => ?_)
    obtain ⟨l, hl', -⟩ := P_uniq hi u ϖ hϖ h
    show fb u f (gv u h) * F₁ h = 0
    rw [fb_localComponent_eq_fb_diagonal hcm hf ϖ hl', all, zero_mul]
  push Not at all
  obtain ⟨l₀, hl₀⟩ := all
  have iN := integrableOn_unipotent_mul_compact hi hm hmod hb hl hcm hf hϖ m1 z1 r1 hH hl₀
  refine ⟨?_, Or.inr iN⟩
  have cφ := lc hb hc u (smN_fb_of_smN hcm hf)
  have mN : MeasurableSet {g : G k m | NK u g} := by rw [← P_zero hm u ϖ]; exact (P_clopen hi hb hc u ϖ hϖ 0).2.measurableSet
  set c : (Fin m → ℤ) → ℂ := fun l => fb u f (dg (wt u ϖ l)) with hcdef
  set J : ℂ := ∫ h in {g | NK u g}, F₁ h ∂qm k m 0 with hJ
  have onN : ∀ g : G k m, NK u g → fb u f (gv u g) = c 0 := fun g hg => fb_localComponent_eq_fb_diagonal hcm hf ϖ (by rw [P_zero hm u ϖ]; exact hg)
  have spl : ∀ h : G k m, (fb u f (gv u h) + (1 - c 0) * (if NK u h then 1 else 0)) * F₁ h =
      fb u f (gv u h) * F₁ h + (1 - c 0) * Set.indicator {g | NK u g} F₁ h := fun h => by
    by_cases e : NK u h
    · rw [if_pos e, Set.indicator_of_mem (show h ∈ {g | NK u g} from e)]; ring
    · rw [if_neg e, Set.indicator_of_notMem (show h ∉ {g | NK u g} from e)]; ring
  have iI : Integrable (Set.indicator {g | NK u g} F₁) (qm k m 0) := (integrable_indicator_iff mN).2 iN
  have E := (heu k m u ϖ (fun h => (fb u f (gv u h) + (1 - c 0) * (if NK u h then 1 else 0)) * F₁ h) (fun l => c l + (1 - c 0) * (if l = 0 then 1 else 0)) hϖ
    ((cφ.measurable.add (measurable_const.mul (Measurable.ite mN measurable_const measurable_const))).mul m1)
    (fun y g hy => by
      have e : NK u (y * g) ↔ NK u g := by
        have := P_left hm u ϖ 0 y g hy
        rwa [P_zero hm u ϖ] at this
      show (fb u f (gv u (y * g)) + (1 - c 0) * (if NK u (y * g) then 1 else 0)) * F₁ (y * g) = _
      simp only [e, map_mul, compactAverage_unipotent_mul hf (unipotent_local_component₂ hm hy), z1 y g hy])
    (fun g l hg => by
      show (fb u f (gv u (finitePlaceEmbedding u (dg (wt u ϖ l)) * g)) + (1 - c 0) * (if NK u (finitePlaceEmbedding u (dg (wt u ϖ l)) * g) then 1 else 0)) * F₁ (finitePlaceEmbedding u (dg (wt u ϖ l)) * g) =
        (c l + (1 - c 0) * (if l = 0 then 1 else 0)) * ((fb u f (gv u g) + (1 - c 0) * (if NK u g then 1 else 0)) * F₁ g)
      rw [fb_localComponent_eq_fb_diagonal hcm hf ϖ ((P_shift hm hc u ϖ l g).2 hg), left_u hc r1, onN g hg, if_pos hg]
      simp only [unipotentCompact_diagonal_mul_iff hi hm hc hϖ hg l]
      ring)).2.2 (by simp only [spl]; exact hH.add (iI.const_mul _))
  have J1 : ∫ g in {g | NK u g}, (fb u f (gv u g) + (1 - c 0) * (if NK u g then 1 else 0)) * F₁ g ∂qm k m 0 = J :=
    setIntegral_congr_fun mN fun g hg => by
      show (fb u f (gv u g) + (1 - c 0) * (if NK u g then 1 else 0)) * F₁ g = F₁ g
      rw [onN g hg, if_pos (show NK u g from hg)]; ring
  have T : ∫ h, (fb u f (gv u h) + (1 - c 0) * (if NK u h then 1 else 0)) * F₁ h ∂qm k m 0 = ∫ h, fb u f (gv u h) * F₁ h ∂qm k m 0 + (1 - c 0) * J := by
    simp only [spl]
    rw [integral_add hH (iI.const_mul _), integral_const_mul, integral_indicator mN]
  rw [J1, T] at E
  by_cases J0 : J = 0
  · rw [J0] at E ⊢
    simp only [mul_zero, add_zero] at E ⊢
    exact E.unique hasSum_zero
  · set I : ℂ := ∫ h, fb u f (gv u h) * F₁ h ∂qm k m 0 with hI
    have E2 : HasSum (fun l => (c l + (1 - c 0) * (if l = 0 then 1 else 0)) * (q u : ℂ) ^ twoRhoPairing l) ((I + (1 - c 0) * J) / J) :=
      (hasSum_mul_right_iff J0).1 (by rwa [div_mul_cancel₀ _ J0])
    have E3 : HasSum (fun l : Fin m → ℤ => (1 - c 0) * (if l = 0 then 1 else 0) * (q u : ℂ) ^ twoRhoPairing l) (1 - c 0) := by
      have := hasSum_single (f := fun l : Fin m → ℤ => (1 - c 0) * (if l = 0 then 1 else 0) * (q u : ℂ) ^ twoRhoPairing l) 0 (fun l hl' => by simp [hl'])
      simpa [twoRhoPairing] using this
    have E4 := E2.sub E3
    rw [localZeta_eq_tsum_torus, show (fun l : Fin m → ℤ => (q u : ℂ) ^ twoRhoPairing l * fb u f (dg (wt u ϖ l))) =
      fun l => (c l + (1 - c 0) * (if l = 0 then 1 else 0)) * (q u : ℂ) ^ twoRhoPairing l - (1 - c 0) * (if l = 0 then 1 else 0) * (q u : ℂ) ^ twoRhoPairing l from funext fun l => by
        simp only [hcdef]; ring, E4.tsum_eq]
    field_simp
    ring

end GeneralLinearForms.Proofs₂.FactorisationAtPlaces
