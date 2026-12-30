import Gln.Functoriality.Statements.RealGroups.Casselman.QuotientModule
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.CasselmanWordLemma
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F InducedModule
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ χ' : Fin n → 𝕜 → ℂ} {N Q : Submodule ℂ (GLFunction n 𝕜)}
theorem pairing_coefficient_add_right {v a b : GL (Fin n) 𝕜 → ℂ} (hv : Continuous v) (ha : Continuous a) (hb : Continuous b) (g) :
    pr v (a + b) g = pr v a g + pr v b g := by
  simp only [LocalHarmonicAnalysis.Lr.pr, Pi.add_apply, mul_add]
  exact integral_add (integrable_of_continuous_of_finiteMeasure _ (by fun_prop)) (integrable_of_continuous_of_finiteMeasure _ (by fun_prop))
theorem pairing_coefficient_add_left {v a b : GL (Fin n) 𝕜 → ℂ} (hv : Continuous v) (ha : Continuous a) (hb : Continuous b) (g) :
    pr (a + b) v g = pr a v g + pr b v g := by
  simp only [LocalHarmonicAnalysis.Lr.pr, Pi.add_apply, map_add, add_mul]
  exact integral_add (integrable_of_continuous_of_finiteMeasure _ (by fun_prop)) (integrable_of_continuous_of_finiteMeasure _ (by fun_prop))
theorem pr_smul_right (v a : GLFunction n 𝕜) (c : ℂ) (g) : pr v (c • a) g = c * pr v a g := by
  simp only [LocalHarmonicAnalysis.Lr.pr, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]
theorem pr_smul_left₂ (v a : GLFunction n 𝕜) (c : ℂ) (g) : pr (c • a) v g = conj c * pr a v g := by
  simp only [LocalHarmonicAnalysis.Lr.pr, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, integral_const_mul]
theorem pairing_coefficient_rightTranslate (v y : GLFunction n 𝕜) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (g) : pr (rt k v) y g = pr v y (k⁻¹ * g) := by
  have := pr_rt_one_eq_pr_inv v (rt g y) hk
  simpa only [LocalHarmonicAnalysis.Lr.pr, rt, mul_one, mul_assoc] using this
abbrev PairingAnnihilator₂ (χ' : Fin n → 𝕜 → ℂ) (N : Submodule ℂ (GLFunction n 𝕜)) := {v : GLFunction n 𝕜 // v ∈ PrincipalSeriesSubmodule₂ χ' ∧ ∀ y ∈ N, ∀ g, pr v y g = 0}
def cq (I : IsIrreducibleArchimedeanSubquotient N Q) (v : PairingAnnihilator₂ χ' N) (g : GL (Fin n) 𝕜) : SubquotientModule₃ N Q →ₗ[ℂ] ℂ := (RelativeSubmodule₂ N Q).liftQ
  { toFun := fun y => pr v.1 y.1 g
    map_add' := fun a b => pairing_coefficient_add_right (continuous_of_smooth_on_generalLinear v.2.1.1) (continuous_of_smooth_on_generalLinear (I.2.1 _ a.2).1) (continuous_of_smooth_on_generalLinear (I.2.1 _ b.2).1) g
    map_smul' := fun c a => pr_smul_right _ _ c g } fun y hy => v.2.2 _ hy g
theorem quotientCoefficient_mkQ_eq_pairing (I : IsIrreducibleArchimedeanSubquotient N Q) (v : PairingAnnihilator₂ χ' N) (g y) : cq I v g ((RelativeSubmodule₂ N Q).mkQ y) = pr v.1 y.1 g := rfl
theorem ne_top (q : ∀ a, IsQuasiCharacter₂ (χ a) ∧ IsQuasiCharacter₂ (χ' a) ∧ ∀ x, x ≠ 0 → conj (χ' a x) * χ a x = 1) (le : Q ≤ PrincipalSeriesSubmodule₂ χ) (I : IsIrreducibleArchimedeanSubquotient N Q)
    (f : Q) (hf : f.1 ∉ N) : nilpotentActionSpan (quotientAbstractModule I f hf) ≠ ⊤ := by
  have lN : N ≤ PrincipalSeriesSubmodule₂ χ := I.2.2.1.le.trans le
  obtain ⟨f₀, m₀, o₀, n₀⟩ := (InducedModule.sepa_holds 𝕜 n χ Q le fun k hk f hf => (I.2.1 f hf).2.2.1 k hk).1 N I.2.2.1.le
    (fun k hk f hf => (I.1 f hf).2.2.1 k hk) _ f.2 hf
  obtain ⟨v₀, hv, e₀⟩ := ex_dual q (le m₀)
  have o₁ : ∀ y ∈ N, ∀ g, pr v₀ y g = 0 := e₀ ▸ matrixCoeff_eq_zero_of_eq_zero_at_point (fun a => (q a).1) lN I.1 (le m₀) 1 o₀
  have a : ∀ (g : GL (Fin n) 𝕜) (X : Mx 𝕜 n), Ad g (Ad g⁻¹ X) = X := fun g X => by simp [Ad, mul_assoc]
  let D' : Mx 𝕜 n → PairingAnnihilator₂ χ' N → PairingAnnihilator₂ χ' N := fun X v => ⟨lD X v.1, lie_lD_mem_prin v.2.1 X, fun y hy g => by
    rw [← a g X, pr_conj q v.2.1 (lN hy), v.2.2 (lD (Ad g⁻¹ X) y) ((I.1 _ hy).2.2.2 _), neg_zero]⟩
  have sO : ∀ w ∈ spK v₀, w ∈ PrincipalSeriesSubmodule₂ χ' ∧ ∀ y ∈ N, ∀ g, pr w y g = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem x h => obtain ⟨k, hk, rfl⟩ := h; exact ⟨rightTranslate_mem_principalSeriesKFinite hv hk, fun y hy g => by rw [pairing_coefficient_rightTranslate _ _ hk, o₁ y hy]⟩
    | zero => exact ⟨zero_mem _, fun y hy g => by simp [LocalHarmonicAnalysis.Lr.pr]⟩
    | add x x' _ _ a b => exact ⟨add_mem a.1 b.1, fun y hy g => by
        rw [pairing_coefficient_add_left (continuous_of_smooth_on_generalLinear (lN hy).1) (continuous_of_smooth_on_generalLinear a.1.1) (continuous_of_smooth_on_generalLinear b.1.1), a.2 y hy, b.2 y hy, add_zero]⟩
    | smul c x _ a => exact ⟨Submodule.smul_mem _ c a.1, fun y hy g => by rw [pr_smul_left₂, a.2 y hy, mul_zero]⟩
  have fd : FiniteDimensional ℂ (spK v₀) := hv.2.1
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 fd)
  have ms : ∀ i, s i ∈ spK v₀ := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
  refine nilpotentActionSpan_ne_top _ (quotientAbstractModule_tracePower_scalar I le f hf) (cq I) D' {v | v.1 ∈ spK v₀} (fun i => ⟨s i, sO _ (ms i)⟩) ms
    (fun Y hY w hw => lieDeriv_skew_mem_compactTranslateSpan hv.2.1 hY hw w.2.1.1) (fun v hv => ?_) (fun g X v y => ?_) (fun r X v g y => ?_)
    (fun v X y t => ?_) ?_ ⟨⟨v₀, hv, o₁⟩, self_mem_compactTranslateSpan _, ?_⟩
  · have : ∀ w ∈ Submodule.span ℂ (range s), ∃ C, 0 ≤ C ∧ ∀ g (y : Q), ‖pr w y.1 g‖ ≤ C * ‖fun i => pr (s i) y.1 g‖ :=
      fun w hw => by
      induction hw using Submodule.span_induction with
      | mem x h => obtain ⟨i, rfl⟩ := h; exact ⟨1, zero_le_one, fun g y => by
          rw [one_mul]; exact norm_le_pi_norm (fun i => pr (s i) y.1 g) i⟩
      | zero => exact ⟨0, le_rfl, fun g y => by simp [LocalHarmonicAnalysis.Lr.pr]⟩
      | add x x' hx hx' a b =>
        obtain ⟨C, C0, a⟩ := a; obtain ⟨C', C0', b⟩ := b
        refine ⟨_, add_nonneg C0 C0', fun g y => ?_⟩
        rw [pairing_coefficient_add_left (continuous_of_smooth_on_generalLinear (le y.2).1) (continuous_of_smooth_on_generalLinear (sO _ (hs ▸ hx)).1.1) (continuous_of_smooth_on_generalLinear (sO _ (hs ▸ hx')).1.1), add_mul]
        exact (norm_add_le _ _).trans (add_le_add (a g y) (b g y))
      | smul c x _ a =>
        obtain ⟨C, C0, a⟩ := a
        refine ⟨‖c‖ * C, by positivity, fun g y => ?_⟩
        rw [pr_smul_left₂, norm_mul, RCLike.norm_conj, mul_assoc]
        exact mul_le_mul_of_nonneg_left (a g y) (norm_nonneg _)
    obtain ⟨C, C0, h⟩ := this v.1 (hs.ge hv)
    refine ⟨C, C0, fun g y => ?_⟩
    obtain ⟨y, rfl⟩ := (RelativeSubmodule₂ N Q).mkQ_surjective y
    exact h g y
  · obtain ⟨y, rfl⟩ := (RelativeSubmodule₂ N Q).mkQ_surjective y
    exact pr_conj q v.2.1 (le y.2) g X
  · obtain ⟨y, rfl⟩ := (RelativeSubmodule₂ N Q).mkQ_surjective y
    show pr (lD (r • X) v.1) y.1 g = r * pr (lD X v.1) y.1 g
    rw [show lD (r • X) v.1 = (r : ℂ) • lD X v.1 from (lX v.2.1.1).map_smul r X, pr_smul_left₂, Complex.conj_ofReal]
  · obtain ⟨y, rfl⟩ := (RelativeSubmodule₂ N Q).mkQ_surjective y
    have := hasDerivAt_pr_mul_expG (continuous_of_smooth_on_generalLinear v.2.1.1) (le y.2).1 X 1 t
    simp only [one_mul] at this
    exact this
  · obtain ⟨m, hm'⟩ := grow (fun a => (q a).1) (RegularDiagonalElement 𝕜 n)
    refine ⟨m, fun v y => ?_⟩
    obtain ⟨y, rfl⟩ := (RelativeSubmodule₂ N Q).mkQ_surjective y
    exact hm' v.1 y.1 (continuous_of_smooth_on_generalLinear v.2.1.1) (le y.2)
  · by_contra! z
    refine n₀ (matrixCoeff_eq_zero_of_eq_zero_at_point (fun a => (q a).1) le I.2.1 (le m₀) (matrixExpGL (RegularDiagonalElement 𝕜 n) 1) (fun y hy => ?_) _ f.2 1)
    rw [← e₀]; exact z ((RelativeSubmodule₂ N Q).mkQ ⟨y, hy⟩)
end AutomorphicRepComparison.CasselmanWordLemma
namespace AutomorphicRepComparison
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F InducedModule AutomorphicRepComparison.CasselmanWordLemma
theorem casselmanJacquetNonvanishing_holds : CasselmanJacquetNonvanishing := fun 𝕜 _ n χ χ' q N Q le I => by
  obtain ⟨f, hQ, hf⟩ := SetLike.exists_of_lt I.2.2.1
  have sl : Submodule.span ℂ {f | ∃ (i j : Fin n) (c : 𝕜), ∃ g ∈ Q, i < j ∧ f = lieDerivativeAlong (.id _) (single i j c) g} ≤ Q :=
    Submodule.span_le.2 (by rintro _ ⟨i, j, c, g, hg, -, rfl⟩; exact (I.2.1 g hg).2.2.2 _)
  refine ⟨fun e => ne_top q le I ⟨f, hQ⟩ hf (eq_top_iff.2 fun v _ => ?_), ?_⟩
  · obtain ⟨v, rfl⟩ := (RelativeSubmodule₂ N Q).mkQ_surjective v
    have : Q ≤ ((nilpotentActionSpan (quotientAbstractModule I ⟨f, hQ⟩ hf)).comap (RelativeSubmodule₂ N Q).mkQ).map Q.subtype := e.ge.trans (sup_le
      (fun y hy => ⟨⟨y, I.2.2.1.le hy⟩, show (RelativeSubmodule₂ N Q).mkQ _ ∈ nilpotentActionSpan _ from
        (show (RelativeSubmodule₂ N Q).mkQ ⟨y, I.2.2.1.le hy⟩ = 0 from (Submodule.Quotient.mk_eq_zero (RelativeSubmodule₂ N Q)).2 hy) ▸ zero_mem _, rfl⟩)
      (Submodule.span_le.2 (by
        rintro _ ⟨i, j, c, g, hg, ij, rfl⟩
        exact ⟨SubmoduleLieAction I.2.1 (single i j c) ⟨g, hg⟩, Submodule.subset_span ⟨i, j, c, (RelativeSubmodule₂ N Q).mkQ ⟨g, hg⟩, ij, rfl⟩, rfl⟩)))
    obtain ⟨w, hw, e⟩ := this v.2
    obtain rfl : w = v := Subtype.ext e
    exact hw
  · obtain ⟨U, fd, hU⟩ := exists_finiteDimensional_sup_nilpotentActionSpan _ (quotientAbstractModule_tracePower_scalar I le ⟨f, hQ⟩ hf)
    obtain ⟨s, hs⟩ := (RelativeSubmodule₂ N Q).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
    refine ⟨(U.map s).map Q.subtype, Submodule.map_subtype_le _ _, inferInstance,
      le_antisymm (sup_le (sup_le (Submodule.map_subtype_le _ _) I.2.2.1.le) sl) fun y hy => ?_⟩
    let P := ((U.map s).map Q.subtype ⊔ N ⊔ Submodule.span ℂ
      {f | ∃ (i j : Fin n) (c : 𝕜), ∃ g ∈ Q, i < j ∧ f = lieDerivativeAlong (.id _) (single i j c) g}).comap Q.subtype
    have h1 : ⊤ ≤ P.map (RelativeSubmodule₂ N Q).mkQ := hU.ge.trans (sup_le
      (fun u hu => ⟨s u, Submodule.mem_sup_left (Submodule.mem_sup_left ⟨_, ⟨u, hu, rfl⟩, rfl⟩), DFunLike.congr_fun hs u⟩)
      (Submodule.span_le.2 (by
        rintro _ ⟨i, j, c, v, ij, rfl⟩
        obtain ⟨v, rfl⟩ := (RelativeSubmodule₂ N Q).mkQ_surjective v
        exact ⟨SubmoduleLieAction I.2.1 (single i j c) v, Submodule.mem_sup_right (Submodule.subset_span ⟨i, j, c, v.1, v.2, ij, rfl⟩), rfl⟩)))
    have h2 := Submodule.comap_mono (f := (RelativeSubmodule₂ N Q).mkQ) h1
    rw [Submodule.comap_map_mkQ, sup_eq_right.2 (show RelativeSubmodule₂ N Q ≤ P from
      fun y hy => Submodule.mem_sup_left (Submodule.mem_sup_right hy))] at h2
    exact h2 (show (⟨y, hy⟩ : Q) ∈ _ from trivial)
end AutomorphicRepComparison
end
