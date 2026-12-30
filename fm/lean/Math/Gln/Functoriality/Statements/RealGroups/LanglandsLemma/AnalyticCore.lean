import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.InfinitePlaces
import Gln.Functoriality.Statements.RealGroups.StandardModules.SubmoduleValues
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.StandardModuleCoefficients
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.Statements.RealGroups.LanglandsLemma.Defs
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.AnalyticComparison
import Gln.Functoriality.Statements.RealGroups.LanglandsLemma.ReductionDefs
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LanglandsLemma
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ} {χ : Fin n → 𝕜 → ℂ}
theorem exists_finite_kernel_integral_eq (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] {f : G 𝕜 n → ℂ} (hf : Continuous f)
    (fd : IsRightTranslationFinite (MaximalCompactGL 𝕜 n : Set _) f) : ∃ J : G 𝕜 n → ℂ, Continuous J ∧ IsRightTranslationFinite (MaximalCompactGL 𝕜 n : Set _) J ∧
      ∀ v, Continuous v → Integrable (fun X => inn f v X 1) μ →
        ∫ X, inn f v X 1 ∂μ = ∫ k : MaximalCompactInterLevi 𝕜 n j, J k * v k ∂hm _ := by
  have fd' := fd
  let VV := {v : G 𝕜 n → ℂ // Continuous v ∧ Integrable (fun X => inn f v X 1) μ}
  classical
  unfold IsRightTranslationFinite at fd
  obtain ⟨s, s1, s2⟩ := interp (Submodule.span ℂ ((fun k => rt k f) '' (MaximalCompactGL 𝕜 n : Set _)))
  have nc := continuous_nb (𝕜 := 𝕜) (n := n) (j := j)
  have sc : ∀ t ∈ s, Continuous t.2 := fun t ht => by
    refine Submodule.span_induction (p := fun w _ => Continuous w) ?_ continuous_const (fun _ _ _ _ a b => a.add b)
      (fun c _ _ a => a.const_smul c) (s1 t ht)
    rintro _ ⟨k, -, rfl⟩
    exact hf.comp (continuous_id.mul continuous_const)
  have ex : ∀ k ∈ MaximalCompactGL 𝕜 n, ∀ g, f (g * k) = ∑ t ∈ s, f (t.1 * k) * t.2 g := fun k hk g => by
    have := congrFun (s2 _ (rightTranslate_mem_span_translates f hk)) g
    rw [Finset.sum_apply] at this
    exact this
  let Θ : s → VV → ℂ := fun t m => ∫ k : MaximalCompactInterLevi 𝕜 n j, f (t.1.1 * k) * m.1 (k * 1) ∂hm _
  have th : ∀ (c : s → ℂ) m, (∑ t, c t • Θ t) m = ∫ k : MaximalCompactInterLevi 𝕜 n j, (∑ t : s, c t * f (t.1.1 * k)) * m.1 (k * 1) ∂hm _ :=
    fun c m => by
      have := m.2.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Θ, ← integral_const_mul, sum_mul, mul_assoc]
      exact (integral_finsetSum _ fun t _ => integrable_of_continuous_compactSpace _ (by fun_prop)).symm
  let V := Submodule.span ℂ (Set.range Θ)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  let B : ℕ → Set (LowerLeftBlockIndex n j → 𝕜) := fun R => {X | fr X ≤ R}
  have Bm : ∀ R, MeasurableSet (B R) := fun R => (fr_cpt R).measurableSet
  have mem : ∀ R, (fun m : VV => ∫ X in B R, inn f m.1 X 1 ∂μ) ∈ V := fun R => by
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun t => ∫ X in B R, t.1.2 (nb j X) ∂μ, funext fun m => ?_⟩
    have := m.2.1
    have : IsFiniteMeasure (μ.restrict (B R)) := ⟨by simpa using (fr_cpt R).measure_lt_top⟩
    rw [th]
    unfold inn
    rw [integral_integral_swap]
    · congr 1; funext k
      rw [integral_mul_const]
      congr 1
      have mp : MeasurePreserving (cj k.1) (μ.restrict (B R)) (μ.restrict (B R)) := by
        have := (MeasurePreserving.mk (cj (j := j) k.1).continuous_of_finiteDimensional.measurable
          (map_cj_eq_self μ k.2)).restrict_preimage (Bm R)
        rwa [show cj k.1 ⁻¹' B R = B R by ext X; simp [B, fr_cj_eq k.2]] at this
      simp only [mul_nb_eq_nb_cj_mul k.2]
      rw [← integral_map (f := fun X => f (nb j X * k)) mp.measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)), mp.map_eq]
      simp only [ex k k.2.1 (nb j _)]
      rw [integral_finsetSum (f := fun (t : G 𝕜 n × (G 𝕜 n → ℂ)) y => f (t.1 * k) * t.2 (nb j y)) _ fun t ht =>
        ((continuous_const.mul ((sc t ht).comp nc)).continuousOn.integrableOn_compact (fr_cpt R)), ← Finset.sum_coe_sort s]
      exact sum_congr rfl fun t _ => by rw [integral_const_mul, mul_comm]
    · generalize m.1 = v at *
      rw [← Measure.restrict_univ (μ := hm _), Measure.prod_restrict]
      exact ContinuousOn.integrableOn_compact ((fr_cpt R).prod isCompact_univ)
        (Continuous.continuousOn (by unfold Function.uncurry; fun_prop))
  have lim : Tendsto (fun R (m : VV) => ∫ X in B R, inn f m.1 X 1 ∂μ) atTop (𝓝 fun m : VV => ∫ X, inn f m.1 X 1 ∂μ) :=
    tendsto_pi_nhds.2 fun m => by
      have u : ⋃ R, B R = Set.univ := Set.eq_univ_of_forall fun X => Set.mem_iUnion.2 (exists_nat_ge (fr X))
      have := tendsto_setIntegral_of_monotone (μ := μ) (f := fun X => inn f m.1 X 1) Bm
        (fun a b h X (hX : fr X ≤ a) => show fr X ≤ b from hX.trans (by exact_mod_cast h)) m.2.2.integrableOn
      rwa [u, Measure.restrict_univ] at this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (V.closed_of_finiteDimensional.mem_of_tendsto lim (.of_forall mem))
  refine ⟨fun k => ∑ t : s, c t * f (t.1.1 * k), by fun_prop, ?_, fun v a b => by
    simpa only [mul_one] using (congrFun hc ⟨v, a, b⟩).symm.trans (th c ⟨v, a, b⟩)⟩
  let A : (G 𝕜 n → ℂ) →ₗ[ℂ] (G 𝕜 n → ℂ) := ∑ t : s, c t • LinearMap.funLeft ℂ ℂ (t.1.1 * ·)
  refine BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem ((Submodule.span ℂ ((fun k => rt k f) '' (MaximalCompactGL 𝕜 n : Set _))).map A) fun k hk =>
    ⟨_, rightTranslate_mem_span_translates f hk, funext fun g => ?_⟩
  simp [A, rt, LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft, mul_assoc]
abbrev dualCharacterTuple (χ : Fin n → 𝕜 → ℂ) : Fin n → 𝕜 → ℂ := fun a x => (χ a x)⁻¹
theorem cx (q : ∀ a, IsQuasiCharacter₂ (χ a)) {f₀} (h : f₀ ∈ PrincipalSeriesSubmodule₂ χ) : ∃ v ∈ PrincipalSeriesSubmodule₂ (dualCharacterTuple χ), ExtendsConj χ f₀ v := by
  obtain ⟨v, a, b, c, d⟩ := (LocalHarmonicAnalysis.Lr.ext n).2.2 (fun a x => (χ a x)⁻¹) (fun g => conj (f₀ g)) (fun a => L.qc_inv (q a))
    fun t ht tt k hk => by
      rw [(show Eqv χ f₀ from h.2.2) t k tt, map_mul, cB, map_prod]
      congr 1
      refine prod_congr rfl fun a _ => ?_
      rw [tri_K ht tt, Complex.inv_def, Complex.normSq_eq_norm_sq, (q a).un _ (tri_K ht tt a)]; simp
  refine ⟨v, d (smoothG_star h.1) ?_, c (Complex.continuous_conj.comp (L.continuous_of_smoothG₄ h.1)), a, b⟩
  have : FiniteDimensional ℂ _ := h.2.1
  obtain ⟨r, e, he⟩ := InducedModule.CoefficientsDeterminedByJets₂.fd_sum this
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i (x : MaximalCompactGL 𝕜 n) => conj (e i x))
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun i (x : MaximalCompactGL 𝕜 n) => conj (e i x)))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  obtain ⟨z, hz⟩ := he _ ⟨k.1, k.2, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => conj (z i), funext fun x => ?_⟩
  have := congrArg conj (congrFun hz x)
  simpa [rt, Finset.sum_apply] using this.symm
theorem dS (S : Subgroup (G 𝕜 n)) [CompactSpace S] {v f : G 𝕜 n → ℂ} (hv : Continuous v) (h : SmoothG f) (X) (g : G 𝕜 n) :
    HasDerivAt (fun t => ∫ k : S, v k * f (k.1 * (g * matrixExpGL X t)) ∂hm _) (∫ k : S, v k * lD X f (k * g) ∂hm _) 0 := by
  have c3 := continuous_expG X
  have ct : ∀ {f : G 𝕜 n → ℂ}, SmoothG f → Continuous fun p : ℝ × S => v p.2 * f (p.2 * (g * matrixExpGL X p.1)) :=
    fun s => by have := L.continuous_of_smoothG₄ s; fun_prop
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_univ).exists_bound_of_continuousOn
    (ct (smoothG_lieDerivative h X)).continuousOn
  simpa only [expG_zero, mul_one] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := hm S) (bound := fun _ => B)
    (F := fun t k => v k * f (k * (g * matrixExpGL X t))) (F' := fun t k => v k * lD X f (k * (g * matrixExpGL X t)))
    (Metric.closedBall_mem_nhds (0 : ℝ) one_pos) (.of_forall fun t => (integrable_of_continuous_compactSpace _ ((ct h).comp (.prodMk_right t))).1)
    (integrable_of_continuous_compactSpace _ ((ct h).comp (.prodMk_right 0))) (integrable_of_continuous_compactSpace _ ((ct (smoothG_lieDerivative h X)).comp (.prodMk_right 0))).1
    (.of_forall fun k s hs => hB (s, k) ⟨hs, trivial⟩) (integrable_const _)
    (.of_forall fun k s _ => by simpa only [mul_assoc] using (F.hasDerivAt_mul_expG h X (k * g) s).const_mul _)).2
def bK (φ ψ : G 𝕜 n → ℂ) : ℂ := ∫ k : MaximalCompactGL 𝕜 n, φ k * ψ k ∂hm _
theorem bK_rt_left (φ ψ : G 𝕜 n → ℂ) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) : bK (rt k φ) ψ = bK φ (rt k⁻¹ ψ) := by
  rw [bK, bK, ← integral_mul_right_eq_self _ (⟨k, hk⟩ : MaximalCompactGL 𝕜 n)⁻¹]
  simp [rt]
theorem lie_bK_lD_left (q : ∀ a, IsQuasiCharacter₂ (χ a)) {φ ψ} (a : φ ∈ PrincipalSeriesSubmodule₂ χ) (b : ψ ∈ PrincipalSeriesSubmodule₂ (dualCharacterTuple χ)) (X) : bK (lD X φ) ψ = bK φ (-lD X ψ) := by
  have := C.inv_lie LocalHarmonicAnalysis.Lr.inv (smoothG_mul a.1 b.1) (by
    have := inDualPrincipalSeries_of_eqv_inv q (show Eqv χ φ from a.2.2) (show Eqv _ ψ from b.2.2) 1 1
    simp only [mul_one] at this; exact this) X
  have e : ∀ g, lD X (φ * ψ) g = lD X φ g * ψ g + φ g * lD X ψ g := fun g => by
    simpa only [expG_zero, mul_one] using lD_eq_of_hasDerivAt (f := φ * ψ) ((hasDerivAt_lD_of_smoothG a.1 X g).mul (hasDerivAt_lD_of_smoothG b.1 X g))
  have c1 := L.continuous_of_smoothG₄ a.1; have c2 := L.continuous_of_smoothG₄ b.1; have c3 := L.continuous_of_smoothG₄ (smoothG_lieDerivative a.1 X); have c4 := L.continuous_of_smoothG₄ (smoothG_lieDerivative b.1 X)
  simp only [e] at this
  rw [integral_add (integrable_of_continuous_compactSpace _ (by fun_prop)) (integrable_of_continuous_compactSpace _ (by fun_prop))] at this
  simp only [bK, Pi.neg_apply, mul_neg, integral_neg]
  exact eq_neg_of_add_eq_zero_left this
theorem bK_rt_eq_zero_of_forall_eq_zero (q : ∀ a, IsQuasiCharacter₂ (χ a)) {M} (le : M ≤ PrincipalSeriesSubmodule₂ χ) (gk : IsGK M) {ψ} (b : ψ ∈ PrincipalSeriesSubmodule₂ (dualCharacterTuple χ))
    (h : ∀ φ ∈ M, bK φ ψ = 0) : ∀ φ ∈ M, ∀ x, bK (rt x φ) ψ = 0 := fun φ hφ x => by
  obtain ⟨u, hu, e⟩ := cx (fun a => qc_inv (q a)) b
  have hu : u ∈ PrincipalSeriesSubmodule₂ χ := by rwa [show (dualCharacterTuple fun a x => (χ a x)⁻¹) = χ from funext fun a => funext fun x => inv_inv _] at hu
  have p : ∀ φ x, LocalHarmonicAnalysis.Lr.pr u φ x = bK (rt x φ) ψ := fun φ x => by
    rw [LocalHarmonicAnalysis.Lr.pr, bK]; congr 1; funext k; rw [e.k k k.2, mul_comm]; simp [rt]
  have := coefficientsDeterminedByJets 𝕜 n χ χ (M.prod ⊥) (fun a => ⟨q a, q a⟩) (by
      rintro ⟨a, b⟩ ⟨h1, h2⟩
      obtain rfl : b = 0 := h2
      exact ⟨le h1, zero_mem _, fun k hk => ⟨(gk a h1).2.2.1 k hk, rfl⟩, fun X => ⟨(gk a h1).2.2.2 X,
        funext fun g => lD_eq_of_hasDerivAt (hasDerivAt_const _ _)⟩⟩) u hu 0 (zero_mem _) (fun r hr => by
      rw [p, show rt 1 r.1 = r.1 from funext fun g => congrArg _ (mul_one g), h _ hr.1]; simp [LocalHarmonicAnalysis.Lr.pr]) (φ, 0) ⟨hφ, rfl⟩
  rw [← p, this]; simp [LocalHarmonicAnalysis.Lr.pr]
end InducedModule.LanglandsLemma
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LanglandsLemma
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L InducedModule.ArchimedeanSimplicity
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E tn_induction prod_mem_tn Id_E rt_mem_inducedFromLevi)
open LocalHarmonicAnalysis.Lr.F (pm iL LeviMaximalCompact₂ SL int_S continuous_iL₂ modulus_leviMaximalCompact_eq_one)
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ} {χ : Fin n → 𝕜 → ℂ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ}
  {o : ∀ i, Fin (m i) ≃o β.B i} {M M' : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)}
def bL (F F' : LeviProductGL 𝕜 m → ℂ) : ℂ := ∫ s, F (iL s) * F' (iL s) ∂pm 𝕜 m
theorem leviPairing_comm (F F' : LeviProductGL 𝕜 m → ℂ) : bL F F' = bL F' F := by simp only [bL, mul_comm]
theorem bL_prod_eq_prod_bK (φ ψ : ∀ i, GLFunction (m i) 𝕜) :
    bL (fun l : LeviProductGL 𝕜 m => ∏ i, φ i (l i)) (fun l => ∏ i, ψ i (l i)) = ∏ i, bK (φ i) (ψ i) := by
  simp only [bL, ← Finset.prod_mul_distrib, bK]
  exact integral_fintype_prod_eq_prod (fun i (k : MaximalCompactGL 𝕜 (m i)) => φ i k * ψ i k)
theorem leviPairing_add_left {F G' F' : LeviProductGL 𝕜 m → ℂ} (a : Continuous F) (b : Continuous G') (c : Continuous F') :
    bL (F + G') F' = bL F F' + bL G' F' := by
  have := continuous_iL₂ (𝕜 := 𝕜) (m := m)
  simp only [bL, Pi.add_apply, add_mul]
  exact integral_add (integrable_of_continuous_compactSpace _ (by fun_prop)) (integrable_of_continuous_compactSpace _ (by fun_prop))
theorem bL_smul_left (c : ℂ) (F F' : LeviProductGL 𝕜 m → ℂ) : bL (c • F) F' = c * bL F F' := by
  simp only [bL, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem bL_zero_left (F' : LeviProductGL 𝕜 m → ℂ) : bL 0 F' = 0 := by simp [bL]
theorem prod_c {φ : ∀ i, GLFunction (m i) 𝕜} (h : ∀ i, Continuous (φ i)) : Continuous fun l : LeviProductGL 𝕜 m => ∏ i, φ i (l i) :=
  continuous_finsetProd _ fun i _ => (h i).comp (continuous_apply i)
theorem continuous_of_mem_tensor (h : ∀ i, IsGK (M i)) : ∀ F ∈ tn (β := β) M, Continuous F :=
  tn_induction (fun φ a => prod_c fun i => L.continuous_of_smoothG₄ (h i _ (a i)).1) continuous_const (fun _ _ => .add) fun c _ a => a.const_smul c
theorem upd {p : ∀ i, GLFunction (m i) 𝕜 → Prop} {φ : ∀ i, GLFunction (m i) 𝕜} (h : ∀ i, p i (φ i)) {i ψ} (a : p i ψ) (c) :
    p c (Function.update φ i ψ c) := by
  by_cases e : c = i
  · subst e; rwa [Function.update_self]
  · rw [Function.update_of_ne e]; exact h c
theorem inVar_mem {i} {a : GLFunction (m i) 𝕜 →ₗ[ℂ] GLFunction (m i) 𝕜} (h : ∀ φ ∈ M i, a φ ∈ M i) :
    ∀ F ∈ tn (β := β) M, inVar i a F ∈ tn (β := β) M :=
  tn_induction (fun φ b => by rw [inVar_prod]; exact prod_mem_tn (upd (p := fun i φ => φ ∈ M i) b (h _ (b i)))) (by simp)
    (fun _ _ x y => by rw [map_add]; exact add_mem x y) fun c _ x => by rw [map_smul]; exact Submodule.smul_mem _ c x
theorem ind1 {A B : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ)} {u w : LeviProductGL 𝕜 m → ℂ} (cu : Continuous u) (cw : Continuous w)
    (c : ∀ F ∈ tn (β := β) M, Continuous (A F) ∧ Continuous (B F))
    (h : ∀ φ : ∀ i, GLFunction (m i) 𝕜, (∀ i, φ i ∈ M i) → bL (A fun l => ∏ i, φ i (l i)) u = bL (B fun l => ∏ i, φ i (l i)) w) :
    ∀ F ∈ tn (β := β) M, bL (A F) u = bL (B F) w := fun F hF =>
  (tn_induction (p := fun F => F ∈ tn (β := β) M ∧ bL (A F) u = bL (B F) w) (fun φ a => ⟨prod_mem_tn a, h φ a⟩)
    ⟨zero_mem _, by simp only [map_zero, bL_zero_left]⟩
    (fun x y a b => ⟨add_mem a.1 b.1, by
      rw [map_add, map_add, leviPairing_add_left (c _ a.1).1 (c _ b.1).1 cu, leviPairing_add_left (c _ a.1).2 (c _ b.1).2 cw, a.2, b.2]⟩)
    (fun z x a => ⟨Submodule.smul_mem _ z a.1, by rw [map_smul, map_smul, bL_smul_left, bL_smul_left, a.2]⟩) F hF).2
theorem prod_compactPairing_update (φ ψ : ∀ i, GLFunction (m i) 𝕜) (i) (φ') :
    ∏ c, bK (Function.update φ i φ' c) (ψ c) = bK φ' (ψ i) * ∏ c ∈ univ.erase i, bK (φ c) (ψ c) := by
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)]
theorem bK_symm (φ ψ : GLFunction n 𝕜) : bK φ ψ = bK ψ φ := by simp only [bK, mul_comm]
theorem adj (g : ∀ i, IsGK (M i)) (g' : ∀ i, IsGK (M' i)) {i} {a a' : GLFunction (m i) 𝕜 →ₗ[ℂ] GLFunction (m i) 𝕜}
    (h : ∀ φ ∈ M i, a φ ∈ M i) (h' : ∀ φ ∈ M' i, a' φ ∈ M' i) (e : ∀ φ ∈ M i, ∀ ψ ∈ M' i, bK (a φ) ψ = bK φ (a' ψ))
    {F F'} (hF : F ∈ tn (β := β) M) (hF' : F' ∈ tn (β := β) M') : bL (inVar i a F) F' = bL F (inVar i a' F') := by
  refine ind1 (A := inVar i a) (B := LinearMap.id) (continuous_of_mem_tensor g' _ hF') (continuous_of_mem_tensor g' _ (inVar_mem h' _ hF'))
    (fun F x => ⟨continuous_of_mem_tensor g _ (inVar_mem h _ x), continuous_of_mem_tensor g _ x⟩) (fun φ x => ?_) F hF
  rw [LinearMap.id_apply, leviPairing_comm, leviPairing_comm (fun l => ∏ i, φ i (l i))]
  refine ind1 (A := LinearMap.id) (B := inVar i a') (continuous_of_mem_tensor g _ (inVar_mem h _ (prod_mem_tn x))) (continuous_of_mem_tensor g _ (prod_mem_tn x))
    (fun F x => ⟨continuous_of_mem_tensor g' _ x, continuous_of_mem_tensor g' _ (inVar_mem h' _ x)⟩) (fun ψ y => ?_) F' hF'
  rw [inVar_prod, inVar_prod, LinearMap.id_apply, leviPairing_comm, bL_prod_eq_prod_bK, bL_prod_eq_prod_bK, prod_compactPairing_update, prod_compactPairing_update,
    e _ (x i) _ (y i), bK_symm]
  simp only [bK_symm (φ _)]
theorem slc (g' : ∀ i, IsGK (M' i)) {φ : ∀ i, GLFunction (m i) 𝕜} (c : ∀ i, Continuous (φ i)) (i) : ∀ F' ∈ tn (β := β) M',
    Continuous F' ∧ ∃ ψ ∈ M' i, ∀ φ', Continuous φ' → bL F' (fun l => ∏ c, Function.update φ i φ' c (l c)) = bK φ' ψ :=
  tn_induction (fun ψ a => ⟨continuous_of_mem_tensor g' _ (prod_mem_tn a), (∏ c ∈ univ.erase i, bK (φ c) (ψ c)) • ψ i, Submodule.smul_mem _ _ (a i),
      fun φ' _ => by
        rw [leviPairing_comm, bL_prod_eq_prod_bK, prod_compactPairing_update, mul_comm]
        simp only [bK, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, mul_left_comm]⟩)
    ⟨continuous_const, 0, zero_mem _, fun _ _ => by simp [bL, bK]⟩
    (fun x y ⟨a, ψ, b, d⟩ ⟨a', ψ', b', d'⟩ => ⟨a.add a', ψ + ψ', add_mem b b', fun φ' z => by
      have u := L.continuous_of_smoothG₄ (g' i _ b).1; have u' := L.continuous_of_smoothG₄ (g' i _ b').1
      rw [leviPairing_add_left a a' (prod_c (upd (p := fun _ φ => Continuous φ) c z)), d _ z, d' _ z]
      simp only [bK, Pi.add_apply, mul_add]
      clear d d' c
      exact (integral_add (integrable_of_continuous_compactSpace _ ((z.mul u).comp continuous_subtype_val))
        (integrable_of_continuous_compactSpace _ ((z.mul u').comp continuous_subtype_val))).symm⟩)
    fun t x ⟨a, ψ, b, d⟩ => ⟨a.const_smul t, t • ψ, Submodule.smul_mem _ _ b, fun φ' z => by
      rw [bL_smul_left, d _ z]
      simp only [bK, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, mul_left_comm]⟩
theorem isGK_principalSeries (χ : Fin n → 𝕜 → ℂ) : IsGK (PrincipalSeriesSubmodule₂ χ) := (InducedModule.CoefficientsDeterminedByJets₂.gdP χ).gk
theorem bL_translate_of_mem_tn (q : ∀ a, IsQuasiCharacter₂ (χ a)) (g : ∀ i, IsGK (M i)) (le : ∀ i, M i ≤ PrincipalSeriesSubmodule₂ fun a => χ (o i a).1) {F'}
    (hF' : F' ∈ tn (β := β) fun i => PrincipalSeriesSubmodule₂ fun a => dualCharacterTuple χ (o i a).1) (z : ∀ F ∈ tn (β := β) M, bL F F' = 0) (l : LeviProductGL 𝕜 m) :
    ∀ F ∈ tn (β := β) M, bL (rt l F) F' = 0 := by
  have c' := continuous_of_mem_tensor (fun i => isGK_principalSeries _) _ hF'
  have k (S : Finset (Fin β.r)) : ∀ φ : ∀ i, GLFunction (m i) 𝕜, (∀ i, φ i ∈ M i) →
      bL (fun y => ∏ i, (if i ∈ S then rt (l i) (φ i) else φ i) (y i)) F' = 0 := by
    induction S using Finset.induction_on with
    | empty => exact fun φ a => by simpa using z _ (prod_mem_tn a)
    | insert i S hi ih =>
      intro φ a
      have ct : ∀ i, ∀ φ ∈ M i, ∀ x, Continuous (rt x φ) := fun i φ a x =>
        (L.continuous_of_smoothG₄ (g i _ a).1).comp (continuous_id.mul continuous_const)
      obtain ⟨-, ψ, b, d⟩ := slc (fun i => isGK_principalSeries _) (φ := fun i => if i ∈ S then rt (l i) (φ i) else φ i)
        (fun c => by split_ifs; exacts [ct _ _ (a c) _, L.continuous_of_smoothG₄ (g c _ (a c)).1]) i _ hF'
      have := bK_rt_eq_zero_of_forall_eq_zero (χ := fun a => χ (o i a).1) (fun _ => q _) (le i) (g i) b (fun φ' x => by
        rw [← d _ (L.continuous_of_smoothG₄ (g i _ x).1), leviPairing_comm, ← ih _ (upd (p := fun i φ => φ ∈ M i) a x)]
        congr 1; funext y
        refine prod_congr rfl fun c _ => ?_
        by_cases e : c = i
        · subst e; simp [hi]
        · simp [e]) _ (a i) (l i)
      rw [← d _ (ct _ _ (a i) _), leviPairing_comm] at this
      rw [← this]
      congr 1; funext y
      refine prod_congr rfl fun c _ => ?_
      by_cases e : c = i
      · subst e; simp
      · simp [e]
  intro F hF
  refine (ind1 (A := Loc.rtL l) (B := 0) c' c' (fun F x => ⟨(continuous_of_mem_tensor g _ x).comp (continuous_id.mul continuous_const),
    continuous_const⟩) (fun φ a => ?_) F hF).trans (bL_zero_left _)
  refine Eq.trans ?_ (bL_zero_left _).symm
  have := k univ φ a
  simp only [mem_univ, if_true] at this
  exact this
variable (hβ : ∀ a b : Fin n, β.blk b < β.blk a ↔ b.val < j ∧ j ≤ a.val)
include hβ
theorem inP_j {l p} (h : InP (𝕜 := 𝕜) β o l p) : MemMaximalParabolic j p := fun a b x y => h.1 a b ((hβ a b).2 ⟨x, y⟩)
theorem SL_eq : SL 𝕜 o = MaximalCompactInterLevi 𝕜 n j := by
  ext k
  refine ⟨by rintro ⟨s, rfl⟩; exact ⟨F.lev_iL_mem_KK o s, inP_j hβ (lev_P o _)⟩, fun hk => ?_⟩
  obtain ⟨l, h⟩ := ex_P' o (p := k) fun a b e => hk.2 a b ((hβ a b).1 e).1 ((hβ a b).1 e).2
  refine ⟨fun i => ⟨l i, P.mem_KU_of_inP h hk.1 i⟩, Units.ext (Matrix.ext fun a b => ?_)⟩
  show (lev o l).val a b = _
  rcases lt_trichotomy (β.blk a) (β.blk b) with e | e | e
  · rw [lev_ne o _ e.ne, upperRight_eq_zero_of_mem_compactInterLevi hk _ _ ((hβ b a).1 e).1 ((hβ b a).1 e).2]
  · obtain ⟨i, a, rfl⟩ := ex_o o a
    obtain ⟨i', b, rfl⟩ := ex_o o b
    obtain rfl : i = i' := by rwa [blk_o, blk_o] at e
    rw [lev_same, h.2]
  · rw [lev_ne o _ e.ne', h.1 _ _ e]
variable (j) in
omit hβ in
def bM (w v : GLFunction n 𝕜) : ℂ := ∫ k : MaximalCompactInterLevi 𝕜 n j, w k * v k ∂hm _
theorem blockPairing_eq_leviPairing {w v : GLFunction n 𝕜} (a : Continuous w) (b : Continuous v) : bM j w v = bL (E o w) (E o v) := by
  have := int_S o (Φ := fun g => w g * v g) (a.mul b)
  rw [SL_eq hβ] at this
  rw [bM, this, bL]
  simp only [P.E_ap, modulus_leviMaximalCompact_eq_one, inv_one, one_mul]
theorem slice (q : ∀ a, IsQuasiCharacter₂ (χ a)) (g : ∀ i, IsGK (M i)) (le : ∀ i, M i ≤ PrincipalSeriesSubmodule₂ fun a => χ (o i a).1)
    (gP : IsGK (InducedFromLeviSubmodule o (tn M))) (on : ∀ u ∈ tn M, ∃ F ∈ InducedFromLeviSubmodule o (tn M), E o F = u) {v} (hv : v ∈ PrincipalSeriesSubmodule₂ (dualCharacterTuple χ))
    (z : ∀ w ∈ InducedFromLeviSubmodule o (tn M), bM j w v = 0) {f} (hf : f ∈ InducedFromLeviSubmodule o (tn M)) (x) : bM j (rt x f) v = 0 := by
  have cv := L.continuous_of_smoothG₄ hv.1
  rw [← induction_in_stages.1 𝕜 n β m o (dualCharacterTuple χ) fun a => by simp [(q a).one]] at hv
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ x
  obtain ⟨l, pl, -⟩ := ex_P o hb
  have := bL_translate_of_mem_tn q g le (Id_E hv) (fun F a => by
    obtain ⟨w, b, rfl⟩ := on F a
    rw [← blockPairing_eq_leviPairing hβ (L.continuous_of_smoothG₄ b.1) cv, z w b]) l _ (hf.2.2.2 k hk)
  rw [blockPairing_eq_leviPairing (o := o) hβ (L.continuous_of_smoothG₄ (smoothG_rightTranslate hf.1 _)) cv, ← mul_zero (dl β l), ← this, ← bL_smul_left, bL, bL]
  congr 1; funext s
  congr 1
  have := hf.2.2.1.ev ((lev_P o (iL s)).mul pl) k
  rw [leviModulus_mul, modulus_leviMaximalCompact_eq_one, one_mul, mul_assoc] at this
  rw [P.E_ap, modulus_leviMaximalCompact_eq_one, inv_one, one_mul]
  exact this
end InducedModule.LanglandsLemma
end
end
section
open Set Function Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LanglandsLemmaProjection
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]
def rc (k : H) (c : C(H, ℂ)) : C(H, ℂ) := c.comp ⟨(· * k), continuous_mul_const k⟩
theorem rc_apply (k x : H) (c : C(H, ℂ)) : rc k c x = c (x * k) := rfl
def HasFiniteTranslates (c : C(H, ℂ)) : Prop := FiniteDimensional ℂ (Submodule.span ℂ (range fun k : H => rc k c))
theorem hasFiniteTranslates_of_mem_span {c d : C(H, ℂ)} (h : HasFiniteTranslates d) (le : ∀ k : H, rc k c ∈ Submodule.span ℂ (range fun k : H => rc k d)) : HasFiniteTranslates c := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (range fun k : H => rc k d)) := h
  exact Submodule.finiteDimensional_of_le (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact le k))
theorem hasFiniteTranslates_translate {c : C(H, ℂ)} (h : HasFiniteTranslates c) (k : H) : HasFiniteTranslates (rc k c) :=
  hasFiniteTranslates_of_mem_span h fun j => Submodule.subset_span ⟨j * k, by ext x; simp [rc_apply, mul_assoc]⟩
variable (H) in
def FiniteVectors : Submodule ℂ C(H, ℂ) where
  carrier := {c | HasFiniteTranslates c}
  add_mem' {a b} ha hb := by
    have h1 : FiniteDimensional ℂ (Submodule.span ℂ (range fun k : H => rc k a)) := ha
    have h2 : FiniteDimensional ℂ (Submodule.span ℂ (range fun k : H => rc k b)) := hb
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (range fun k : H => rc k a) ⊔
      Submodule.span ℂ (range fun k : H => rc k b)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    have : rc k (a + b) = rc k a + rc k b := by ext x; simp [rc_apply]
    simp only [this]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)
  zero_mem' := by
    refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    have : rc k (0 : C(H, ℂ)) = 0 := by ext x; simp [rc_apply]
    simp [this]
  smul_mem' t a ha := hasFiniteTranslates_of_mem_span ha fun k => by
    have : rc k (t • a) = t • rc k a := by ext x; simp [rc_apply]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
def FiniteVectorsL2 (μ : Measure H) : Type := FiniteVectors H
variable (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant]
instance : AddCommGroup (FiniteVectorsL2 μ) := inferInstanceAs (AddCommGroup (FiniteVectors H))
instance : Module ℂ (FiniteVectorsL2 μ) := inferInstanceAs (Module ℂ (FiniteVectors H))
def vl : FiniteVectorsL2 μ →ₗ[ℂ] C(H, ℂ) := (FiniteVectors H).subtype
abbrev continuousToLpTwo : C(H, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
def emb : FiniteVectorsL2 μ →ₗ[ℂ] Lp ℂ 2 μ := (continuousToLpTwo μ).toLinearMap ∘ₗ vl μ
theorem emb_inj : Injective (emb μ) := (ContinuousMap.toLp_injective (𝕜 := ℂ) μ).comp Subtype.val_injective
instance : NormedAddCommGroup (FiniteVectorsL2 μ) := NormedAddCommGroup.induced _ _ (emb μ) (emb_inj μ)
instance : InnerProductSpace ℂ (FiniteVectorsL2 μ) := InnerProductSpace.induced (emb μ)
theorem in_int (a b : FiniteVectorsL2 μ) : ⟪a, b⟫_ℂ = ∫ x, conj (vl μ a x) * vl μ b x ∂μ :=
  (ContinuousMap.inner_toLp _ (vl μ a) (vl μ b)).trans (by simp only [mul_comm (conj _)])
def rK : H →* Module.End ℂ (FiniteVectorsL2 μ) where
  toFun k := { toFun := fun f => ⟨rc k f.1, hasFiniteTranslates_translate f.2 k⟩
               map_add' := fun _ _ => Subtype.ext (by ext x; rfl)
               map_smul' := fun _ _ => Subtype.ext (by ext x; rfl) }
  map_one' := LinearMap.ext fun f => Subtype.ext (ContinuousMap.ext fun x => congrArg (fun y => f.1 y) (mul_one x))
  map_mul' a b := LinearMap.ext fun f => Subtype.ext (ContinuousMap.ext fun x => congrArg (fun y => f.1 y) (mul_assoc x a b).symm)
theorem vl_rK_eq_vl_mul (k : H) (f : FiniteVectorsL2 μ) (x : H) : vl μ (rK μ k f) x = vl μ f (x * k) := rfl
theorem rK_u (k a b) : ⟪rK μ k a, b⟫_ℂ = ⟪a, rK μ k⁻¹ b⟫_ℂ := by
  rw [in_int, in_int, ← integral_mul_right_eq_self _ k⁻¹]
  simp [vl_rK_eq_vl_mul]
theorem rK_fin (v : FiniteVectorsL2 μ) : FiniteDimensional ℂ (Submodule.span ℂ (range fun k => rK μ k v)) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (range fun k : H => rc k (vl μ v))) := v.2
  have le : Submodule.span ℂ (range fun k => rK μ k v) ≤
      (Submodule.span ℂ (range fun k : H => rc k (vl μ v))).comap (vl μ) :=
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩)
  exact Module.Finite.of_injective ((vl μ).restrict (q := Submodule.span ℂ (range fun k : H => rc k (vl μ v))) le) fun a b e => by
    have e' := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext e')
def ev : FiniteVectorsL2 μ →ₗ[ℂ] ℂ where
  toFun f := vl μ f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem ev_sep (v : FiniteVectorsL2 μ) (h : ∀ k, ev μ (rK μ k v) = 0) : v = 0 :=
  Subtype.ext (ContinuousMap.ext fun x => (congrArg (fun y => v.1 y) (one_mul x).symm).trans (h x))
def lJ (J : FiniteVectorsL2 μ) : FiniteVectorsL2 μ →ₗ[ℂ] ℂ where
  toFun f := ⟪J, f⟫_ℂ
  map_add' _ _ := inner_add_right _ _ _
  map_smul' _ _ := inner_smul_right _ _ _
theorem proj_abs (P : Submodule ℂ C(H, ℂ)) (hA : ∀ c ∈ P, HasFiniteTranslates c) (hP : ∀ k, ∀ c ∈ P, rc k c ∈ P)
    (J : C(H, ℂ)) (hJ : HasFiniteTranslates J) : ∃ w ∈ P, ∀ u ∈ P, ∫ x, conj (J x - w x) * u x ∂μ = 0 := by
  let J' : FiniteVectorsL2 μ := ⟨J, hJ⟩
  obtain ⟨m, a, b, e⟩ := InducedModule.CoefficientsDeterminedByJets₂.inner_sum' (rK μ) (rK_u μ) J' (rK_fin μ J')
  obtain ⟨f₀, h₀, h⟩ := InducedModule.CoefficientsDeterminedByJets₂.riesz2 (rK μ) (rK_u μ) (rK_fin μ) (ev μ) (ev_sep μ) (P.comap (vl μ))
    (fun k x hx => hP k _ hx) (lJ μ J') a (fun i f _ => ⟪b i, f⟫_ℂ) (fun k f _ => e k f)
  refine ⟨vl μ f₀, h₀, fun u hu => ?_⟩
  have z := (inner_sub_left (𝕜 := ℂ) J' f₀ (⟨u, hA u hu⟩ : FiniteVectorsL2 μ)).trans (sub_eq_zero.2 (h ⟨u, hA u hu⟩ hu))
  exact (in_int μ _ _).symm.trans z
end abs
section res
open LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (S : Subgroup (GLn n 𝕜))
def rs (f : GLFunction n 𝕜) (h : Continuous f) : C(S, ℂ) := ⟨fun k => f k, h.comp continuous_subtype_val⟩
theorem hasFiniteTranslates_restrict (c : C(S, ℂ)) (f : GLFunction n 𝕜) (e : ∀ k : S, c k = f k) (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (S : Set (GLn n 𝕜)) f) : HasFiniteTranslates c := by
  have h0 : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (S : Set (GLn n 𝕜)))) := hf
  let R : (GLn n 𝕜 → ℂ) →ₗ[ℂ] (S → ℂ) := LinearMap.funLeft ℂ ℂ Subtype.val
  let φ : C(S, ℂ) →ₗ[ℂ] (S → ℂ) := ContinuousMap.coeFnLinearMap ℂ
  let m := (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (S : Set (GLn n 𝕜)))).map R
  have h1 : FiniteDimensional ℂ m := inferInstance
  have le : Submodule.span ℂ (range fun k : S => rc k c) ≤ m.comap φ := Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    exact ⟨SymplecticTransfer.rt k.1 f, Submodule.subset_span ⟨k.1, k.2, rfl⟩, funext fun x => (e (x * k)).symm⟩)
  exact Module.Finite.of_injective (φ.restrict (q := m) le) fun a b h =>
    Subtype.ext (DFunLike.coe_injective (congrArg Subtype.val h))
def rW (W : Submodule ℂ (GLFunction n 𝕜)) : Submodule ℂ C(S, ℂ) where
  carrier := {c | ∃ f ∈ W, ∀ k : S, c k = f k}
  add_mem' := by
    rintro a b ⟨f, hf, e⟩ ⟨g, hg, d⟩
    exact ⟨f + g, W.add_mem hf hg, fun k => by simp [e k, d k]⟩
  zero_mem' := ⟨0, W.zero_mem, fun k => rfl⟩
  smul_mem' t a := by
    rintro ⟨f, hf, e⟩
    exact ⟨t • f, W.smul_mem t hf, fun k => by simp [e k]⟩
end res
end InducedModule.LanglandsLemmaProjection
namespace InducedModule.LanglandsLemma
open LocalHarmonicAnalysis.Lr InducedModule.LanglandsLemmaProjection
theorem proj : Proj := by
  intro 𝕜 _ n S _ W hW J hJ hJf
  have := hm_isHaarMeasure S
  have := isProbabilityMeasure_hm S
  obtain ⟨w, ⟨f, hf, e⟩, h⟩ := proj_abs (hm S) (rW S W)
    (fun c ⟨f, hf, e⟩ => hasFiniteTranslates_restrict S c f e (hW f hf).2.1)
    (fun k c ⟨f, hf, e⟩ => ⟨SymplecticTransfer.rt k.1 f, (hW f hf).2.2 k.1 k.2, fun x => e (x * k)⟩)
    (rs S J hJ) (hasFiniteTranslates_restrict S _ J (fun _ => rfl) hJf)
  refine ⟨f, hf, fun u hu => ?_⟩
  have := h (rs S u (hW u hu).1) ⟨u, hu, fun _ => rfl⟩
  simp only [e] at this
  exact this
end InducedModule.LanglandsLemma
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LanglandsLemma
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L InducedModule.ArchimedeanSimplicity
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E tn_induction prod_mem_tn Id_E rt_mem_inducedFromLevi)
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ} {χ : Fin n → 𝕜 → ℂ} {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ}
  {o : ∀ i, Fin (m i) ≃o β.B i} {M : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)} {ν S}
theorem blockPairing_add_right {w u v : G 𝕜 n → ℂ} (a : Continuous w) (b : Continuous u) (c : Continuous v) :
    bM j w (u + v) = bM j w u + bM j w v := by
  simp only [bM, Pi.add_apply, mul_add]
  exact integral_add (integrable_of_continuous_compactSpace _ (by fun_prop)) (integrable_of_continuous_compactSpace _ (by fun_prop))
theorem bM_sub_right {w u v : G 𝕜 n → ℂ} (a : Continuous w) (b : Continuous u) (c : Continuous v) :
    bM j w (u - v) = bM j w u - bM j w v := by
  simp only [bM, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_of_continuous_compactSpace _ (by fun_prop)) (integrable_of_continuous_compactSpace _ (by fun_prop))
theorem bM_symm (w v : GLFunction n 𝕜) : bM j w v = bM j v w := by simp only [bM, mul_comm]
theorem blockPairing_smul_right (c : ℂ) (w v : GLFunction n 𝕜) : bM j w (c • v) = c * bM j w v := by
  simp only [bM, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, mul_left_comm]
theorem bM_rt_left (φ ψ : G 𝕜 n → ℂ) {k} (hk : k ∈ MaximalCompactInterLevi 𝕜 n j) : bM j (rt k φ) ψ = bM j φ (rt k⁻¹ ψ) := by
  rw [bM, bM, ← integral_mul_right_eq_self _ (⟨k, hk⟩ : MaximalCompactInterLevi 𝕜 n j)⁻¹]
  simp [rt]
theorem bM_ne_zero_of_apply_ne_zero {f₀ v : G 𝕜 n → ℂ} (c : Continuous f₀) (x : ExtendsConj χ f₀ v) {k} (hk : k ∈ MaximalCompactInterLevi 𝕜 n j) (h : f₀ k ≠ 0) :
    bM j f₀ v ≠ 0 := by
  have : bM j f₀ v = ((∫ k : MaximalCompactInterLevi 𝕜 n j, ‖f₀ k‖ ^ 2 ∂hm _ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, bM]
    congr 1; funext k
    rw [x.k k k.2.1, Complex.mul_conj']; simp
  rw [this, Complex.ofReal_ne_zero]
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := ⟨k, hk⟩) (by fun_prop) (.of_compactSpace _)
    (fun _ => by positivity) (by simpa using h)).ne'
theorem finiteTranslates_leviCompact {f : GLFunction n 𝕜} (h : IsRightTranslationFinite (MaximalCompactGL 𝕜 n : Set _) f) : IsRightTranslationFinite (MaximalCompactInterLevi 𝕜 n j : Set _) f :=
  have : FiniteDimensional ℂ _ := h
  BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem _ fun k hk => rightTranslate_mem_span_translates (S := (MaximalCompactGL 𝕜 n : Set _)) f hk.1
theorem pjM {W : Submodule ℂ (GLFunction n 𝕜)} (le : W ≤ PrincipalSeriesSubmodule₂ χ) (st : ∀ f ∈ W, ∀ k ∈ MaximalCompactInterLevi 𝕜 n j, rt k f ∈ W) {J} (c : Continuous J)
    (fd : IsRightTranslationFinite (MaximalCompactGL 𝕜 n : Set _) J) : ∃ w ∈ W, ∀ u ∈ W, ∀ v : GLFunction n 𝕜, (∀ k ∈ MaximalCompactGL 𝕜 n, v k = conj (J k - w k)) →
      bM j u v = 0 ∧ ∀ v', ExtendsConj χ u v' → bM j J v' = bM j w v' := by
  obtain ⟨w, a, b⟩ := proj 𝕜 n (MaximalCompactInterLevi 𝕜 n j) W (fun f hf => ⟨L.continuous_of_smoothG₄ (le hf).1, finiteTranslates_leviCompact (le hf).2.1, st f hf⟩) J c (finiteTranslates_leviCompact fd)
  refine ⟨w, a, fun u hu v e => ⟨?_, fun v' x => ?_⟩⟩
  · rw [← b u hu, bM]; congr 1; funext k; rw [e k k.2.1, mul_comm]
  · rw [← sub_eq_zero, bM_symm, bM_symm w, ← bM_sub_right x.c c (L.continuous_of_smoothG₄ (le a).1), ← map_zero conj, ← b u hu, ← integral_conj, bM]
    congr 1; funext k; rw [x.k k k.2.1, mul_comm]; simp
theorem inn_eq_bM_rt (f v : GLFunction n 𝕜) (X : LocalHarmonicAnalysis.Lr.LowerLeftBlockIndex n j → 𝕜) (y) : inn f v X y = bM j (rt (nb j X) f) (rt y v) := rfl
theorem rt1 (f : GLFunction n 𝕜) : rt 1 f = f := funext fun g => congrArg f (mul_one g)
theorem exists_orthogonal_vector {P N : Submodule ℂ (GLFunction n 𝕜)} (A : Adm χ ν P S) (b : Brk ν j) (μ : Measure (LocalHarmonicAnalysis.Lr.LowerLeftBlockIndex n j → 𝕜))
    [μ.IsAddHaarMeasure] (lt : N < P) (gN : IsGK N) : ∃ f₀ ∈ P, f₀ 1 ≠ 0 ∧ ∃ v ∈ PrincipalSeriesSubmodule₂ (dualCharacterTuple χ), ExtendsConj χ f₀ v ∧
      ∀ f ∈ N, ∀ y, ∫ X, inn f v X y ∂μ = 0 := by
  obtain ⟨f₁, h₁, h₂⟩ := SetLike.exists_of_lt lt
  obtain ⟨u, hu, u1, u2⟩ := (sepa_holds 𝕜 n χ P A.le fun k hk f hf => (A.gk f hf).2.2.1 k hk).1 N lt.le
    (fun k hk f hf => (gN f hf).2.2.1 k hk) _ h₁ h₂
  obtain ⟨k, hk, nz⟩ : ∃ k ∈ MaximalCompactGL 𝕜 n, u k ≠ 0 := by
    by_contra! z
    exact u2 (by simp [LocalHarmonicAnalysis.Lr.pr, fun k : MaximalCompactGL 𝕜 n => z k k.2])
  have h0 := (A.gk u hu).2.2.1 k hk
  obtain ⟨v, hv, x⟩ := cx A.qc (A.le h0)
  have p : ∀ φ y, LocalHarmonicAnalysis.Lr.pr (rt k u) φ y = bK (rt y φ) v := fun φ y => by
    rw [LocalHarmonicAnalysis.Lr.pr, bK]; congr 1; funext k; rw [x.k k k.2, mul_comm]; rfl
  have z := bK_rt_eq_zero_of_forall_eq_zero A.qc (lt.le.trans A.le) gN hv fun φ a => by
    rw [← rt1 φ, ← p, F.pr_rt_one_eq_pr_inv _ _ hk, ← u1 _ ((gN φ a).2.2.1 _ (inv_mem hk))]
    simp [LocalHarmonicAnalysis.Lr.pr, rt]
  refine ⟨_, h0, by simpa [rt] using nz, v, hv, x, fun f hf y => ?_⟩
  have hP := lt.le hf
  obtain ⟨C, db⟩ := exists_dominating_bound LocalHarmonicAnalysis.Lr.ext A b h0 x hP
  obtain ⟨c1, c0, hc⟩ := big (𝕜 := 𝕜) _ j μ inferInstance
  exact tendsto_nhds_unique_of_eventuallyEq (lim LocalHarmonicAnalysis.Lr.ext mon LocalHarmonicAnalysis.Lr.gk μ A.anti b (fc A hP) x.c db y).2 tendsto_const_nhds (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have := form (fun F a b => (hc F a b).2) (fc A hP) x.c (inDualPrincipalSeries_of_eqv_inv A.qc (fe A hP) x.e) ht (fun y => x.e _ y (at_tri ht)) y
    rw [← coefficient_inv_eq_integral_compact LocalHarmonicAnalysis.Lr.inv A x hP, p, z f hf] at this
    refine (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero (by simpa using c0.ne') (norm_pos_iff.1 ?_))
    rw [nrm A b ht]; exact Real.rpow_pos_of_pos ht _)
variable (χ j) in
def PairingAnnihilator {ι : Type} (J : ι → GLFunction n 𝕜) (c : ∀ i, Continuous (J i)) : Submodule ℂ (GLFunction n 𝕜) where
  carrier := {v | v ∈ PrincipalSeriesSubmodule₂ (dualCharacterTuple χ) ∧ ∀ i y, bM j (J i) (rt y v) = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ => by simp [bM, rt]⟩
  add_mem' := fun {u v} a b => ⟨add_mem a.1 b.1, fun i y => by
    rw [show rt y (u + v) = rt y u + rt y v from rfl, blockPairing_add_right (c i) (L.continuous_of_smoothG₄ (smoothG_rightTranslate a.1.1 y)) (L.continuous_of_smoothG₄ (smoothG_rightTranslate b.1.1 y)), a.2, b.2,
      add_zero]⟩
  smul_mem' := fun t u a => ⟨Submodule.smul_mem _ t a.1, fun i y => by
    rw [show rt y (t • u) = t • rt y u from rfl, blockPairing_smul_right, a.2, mul_zero]⟩
theorem isGK_VV {ι : Type} (J : ι → GLFunction n 𝕜) (c : ∀ i, Continuous (J i)) : IsGK (PairingAnnihilator j χ J c) := fun v a =>
  ⟨a.1.1, a.1.2.1, fun k hk => ⟨(isGK_principalSeries _ v a.1).2.2.1 k hk, fun i y => by rw [← Loc.rightTranslate_mul_eq]; exact a.2 i _⟩,
    fun X => ⟨(isGK_principalSeries _ v a.1).2.2.2 X, fun i y => by
      have := dS (MaximalCompactInterLevi 𝕜 n j) (c i) a.1.1 X y
      have e : ∀ t, ∫ k : MaximalCompactInterLevi 𝕜 n j, J i k * v (k * (y * matrixExpGL X t)) ∂hm _ = 0 := fun t => a.2 i _
      simp only [e] at this
      exact this.unique (hasDerivAt_const _ _)⟩⟩
variable (o M) in
def LeviOrthogonalSubmodule (g : ∀ i, IsGK (M i)) (V : Submodule ℂ (GLFunction n 𝕜)) (c : ∀ v ∈ V, Continuous (E o v)) : Submodule ℂ (LeviProductGL 𝕜 m → ℂ) where
  carrier := {F | F ∈ tn M ∧ ∀ v ∈ V, bL F (E o v) = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ => bL_zero_left _⟩
  add_mem' := fun a b => ⟨add_mem a.1 b.1, fun v hv => by
    rw [leviPairing_add_left (continuous_of_mem_tensor g _ a.1) (continuous_of_mem_tensor g _ b.1) (c v hv), a.2 v hv, b.2 v hv, add_zero]⟩
  smul_mem' := fun t u a => ⟨Submodule.smul_mem _ t a.1, fun v hv => by rw [bL_smul_left, a.2 v hv, mul_zero]⟩
theorem inVar_apply_mem_Om (q : ∀ a, IsQuasiCharacter₂ (χ a)) (g : ∀ i, IsGK (M i)) (le : ∀ i, M i ≤ PrincipalSeriesSubmodule₂ fun a => χ (o i a).1) {V : Submodule ℂ (GLFunction n 𝕜)}
    (gV : IsGK V) (lV : V ≤ InducedFromLeviSubmodule o (tn fun i => PrincipalSeriesSubmodule₂ fun a => dualCharacterTuple χ (o i a).1)) (c) :
    ∀ a ∈ {b | ∃ i, ∃ a ∈ gkOperators (M i), b = inVar i a}, ∀ x ∈ LeviOrthogonalSubmodule o M g V c, a x ∈ LeviOrthogonalSubmodule o M g V c := by
  rintro _ ⟨i, a, (⟨k, hk, e⟩ | ⟨X, e⟩), rfl⟩ F hF
  · have h : ∀ φ ∈ M i, a φ ∈ M i := fun φ x => e φ ▸ (g i φ x).2.2.1 k hk
    refine ⟨inVar_mem h _ hF.1, fun v hv => ?_⟩
    rw [adj g (fun i => isGK_principalSeries _) (a' := Loc.rtL k⁻¹) h (fun φ x => (isGK_principalSeries _ φ x).2.2.1 _ (inv_mem hk))
      (fun φ _ ψ _ => by rw [e]; exact bK_rt_left _ _ hk) hF.1 (Id_E (lV hv)), (lev_mulSingle_mem_KU_and_inVar_E i (inv_mem hk) v).2]
    exact hF.2 _ ((gV v hv).2.2.1 _ (lev_mulSingle_mem_KU_and_inVar_E (o := o) i (inv_mem hk) v).1)
  · have h : ∀ φ ∈ M i, a φ ∈ M i := fun φ x => e φ x ▸ (g i φ x).2.2.2 X
    refine ⟨inVar_mem h _ hF.1, fun v hv => ?_⟩
    choose d hd using fun s t => exists_linearMap_eq_leftDeriv (V := PrincipalSeriesSubmodule₂ fun a => dualCharacterTuple χ (o i a).1) (fun f hf => hf.1) (single s t (X s t))
    have e' : ∀ ψ ∈ PrincipalSeriesSubmodule₂ fun a => dualCharacterTuple χ (o i a).1, (-∑ s, ∑ t, d s t) ψ = -lD X ψ := fun ψ x => by
      rw [lD_eq_sum_single x.1]; simp only [LinearMap.neg_apply, LinearMap.sum_apply, fun s t => hd s t ψ x]
    rw [adj g (fun i => isGK_principalSeries _) (a' := -∑ s, ∑ t, d s t) h (fun φ x => e' φ x ▸ neg_mem ((isGK_principalSeries _ φ x).2.2.2 X))
      (fun φ y ψ x => by rw [e φ y, e' ψ x]; exact lie_bK_lD_left (χ := fun a => χ (o i a).1) (fun _ => q _) (le i y) x X)
      hF.1 (Id_E (lV hv))]
    obtain ⟨v', a, b⟩ : inVar i (-∑ s, ∑ t, d s t) (E o v) ∈ V.map (E o) := by
      rw [show inVar i (-∑ s, ∑ t, d s t) (E o v) = -∑ s, ∑ t, inVar i (d s t) (E o v) from funext fun l => by
        simp [inVar, Finset.sum_apply]]
      exact neg_mem (sum_mem fun s _ => sum_mem fun t _ => E_stab (fun i => isGK_principalSeries _) lV gV _
        ⟨i, _, .inr ⟨s, t, _, hd s t⟩, rfl⟩ _ ⟨v, hv, rfl⟩)
    rw [← b]; exact hF.2 _ a
theorem key (hβ : ∀ a b : Fin n, β.blk b < β.blk a ↔ b.val < j ∧ j ≤ a.val) (A : Adm χ ν (InducedFromLeviSubmodule o (tn M)) S) (b : Brk ν j)
    (g : ∀ i, IsGK (M i)) (le : ∀ i, M i ≤ PrincipalSeriesSubmodule₂ fun a => χ (o i a).1) (on : ∀ u ∈ tn M, ∃ F ∈ InducedFromLeviSubmodule o (tn M), E o F = u)
    (μ : Measure (LocalHarmonicAnalysis.Lr.LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] {N} (lt : N < InducedFromLeviSubmodule o (tn M)) (gN : IsGK N) :
    ∃ Ω < tn M, (∀ a ∈ {b | ∃ i, ∃ a ∈ gkOperators (M i), b = inVar i a}, ∀ x ∈ Ω, a x ∈ Ω) ∧ ∀ f ∈ N, ∃ w ∈ InducedFromLeviSubmodule o (tn M),
      (∀ k ∈ MaximalCompactInterLevi 𝕜 n j, E o (rt k w) ∈ Ω) ∧ ∀ f₀ ∈ InducedFromLeviSubmodule o (tn M), ∀ v, ExtendsConj χ f₀ v → ∫ X, inn f v X 1 ∂μ = bM j w v := by
  obtain ⟨f₀, h0, n0, v₀, hv, x0, z0⟩ := exists_orthogonal_vector A b μ lt gN
  choose J cJ fJ hJ using fun f : N => exists_finite_kernel_integral_eq μ (fc A (lt.le f.2)) (A.le (lt.le f.2)).2.1
  have I : ∀ f : N, ∀ u ∈ InducedFromLeviSubmodule o (tn M), ∀ v, ExtendsConj χ u v → ∀ y, Integrable (fun X => inn f.1 v X y) μ := fun f u hu v x y =>
    let ⟨C, db⟩ := exists_dominating_bound LocalHarmonicAnalysis.Lr.ext A b hu x (lt.le f.2)
    (lim LocalHarmonicAnalysis.Lr.ext mon LocalHarmonicAnalysis.Lr.gk μ A.anti b (fc A (lt.le f.2)) x.c db y).1
  have gV := isGK_VV (χ := χ) (j := j) J cJ
  have lV : PairingAnnihilator j χ J cJ ≤ InducedFromLeviSubmodule o (tn fun i => PrincipalSeriesSubmodule₂ fun a => dualCharacterTuple χ (o i a).1) := by
    rw [induction_in_stages.1 𝕜 n β m o (dualCharacterTuple χ) fun a => by simp [(A.qc a).one]]; exact fun v a => a.1
  have c : ∀ v ∈ PairingAnnihilator j χ J cJ, Continuous (E o v) := fun v a => continuous_of_mem_tensor (fun i => isGK_principalSeries _) _ (Id_E (lV a))
  have m0 : v₀ ∈ PairingAnnihilator j χ J cJ := ⟨hv, fun f y => by
    have e : ∀ X : LocalHarmonicAnalysis.Lr.LowerLeftBlockIndex n j → 𝕜, inn f.1 (rt y v₀) X 1 = inn f.1 v₀ X y := fun X => by rw [inn_eq_bM_rt, inn_eq_bM_rt, rt1]
    have := hJ f (rt y v₀) (L.continuous_of_smoothG₄ (smoothG_rightTranslate hv.1 y)) (by simp only [e]; exact I f _ h0 _ x0 y)
    simp only [e, z0 _ f.2] at this
    exact this.symm⟩
  have st : ∀ f ∈ InducedFromLeviSubmodule o (tn M), ∀ k ∈ MaximalCompactInterLevi 𝕜 n j, rt k f ∈ InducedFromLeviSubmodule o (tn M) := fun f a k hk => rt_mem_inducedFromLevi a hk.1
  refine ⟨LeviOrthogonalSubmodule o M g _ c, lt_of_le_of_ne (fun F a => a.1) fun e => ?_, inVar_apply_mem_Om A.qc g le gV lV c, fun f hf => ?_⟩
  · have : E o f₀ ∈ LeviOrthogonalSubmodule o M g _ c := e ▸ Id_E h0
    exact bM_ne_zero_of_apply_ne_zero (fc A h0) x0 (one_mem _) n0 ((blockPairing_eq_leviPairing hβ (fc A h0) x0.c).trans (this.2 _ m0))
  obtain ⟨w, hw, pw⟩ := pjM (j := j) A.le st (cJ ⟨f, hf⟩) (fJ ⟨f, hf⟩)
  have k1 : ∀ f₀ ∈ InducedFromLeviSubmodule o (tn M), ∀ v, ExtendsConj χ f₀ v → ∫ X, inn f v X 1 ∂μ = bM j w v := fun u hu v x =>
    (hJ ⟨f, hf⟩ v x.c (I _ u hu v x 1)).trans ((pw u hu _ fun _ _ => rfl).2 v x)
  have k2 : ∀ v ∈ PairingAnnihilator j χ J cJ, bM j w v = 0 := fun v a => by
    obtain ⟨u₀, hu₀, e⟩ := cx (fun a => qc_inv (A.qc a)) a.1
    obtain ⟨u, hu, pu⟩ := pjM (j := j) A.le st (L.continuous_of_smoothG₄ hu₀.1) hu₀.2.1
    obtain ⟨v₁, h₁, x₁⟩ := cx A.qc (A.le hu)
    have cv := L.continuous_of_smoothG₄ a.1.1
    have z : ∀ w ∈ InducedFromLeviSubmodule o (tn M), bM j w (v - v₁) = 0 := fun w hw => (pu w hw _ fun k hk => by
      rw [Pi.sub_apply, x₁.k k hk, e.k k hk]; simp).1
    have e2 : ∀ X : LocalHarmonicAnalysis.Lr.LowerLeftBlockIndex n j → 𝕜, inn f v X 1 = inn f v₁ X 1 := fun X => by
      have := slice hβ A.qc g le A.gk on (sub_mem a.1 h₁) z (lt.le hf) (nb j X)
      rw [bM_sub_right (L.continuous_of_smoothG₄ (smoothG_rightTranslate (A.le (lt.le hf)).1 _)) cv x₁.c] at this
      rw [inn_eq_bM_rt, inn_eq_bM_rt, rt1, rt1, sub_eq_zero.1 this]
    have := z w hw
    rw [bM_sub_right (fc A hw) cv x₁.c, sub_eq_zero] at this
    rw [this, ← k1 u hu v₁ x₁]
    simp only [← e2]
    have y := a.2 ⟨f, hf⟩ 1
    rw [rt1] at y
    exact (hJ ⟨f, hf⟩ v cv (by simp only [e2]; exact I ⟨f, hf⟩ u hu v₁ x₁ 1)).trans y
  refine ⟨w, hw, fun k hk => ⟨Id_E (st w hw k hk), fun v a => ?_⟩, k1⟩
  rw [← blockPairing_eq_leviPairing hβ (fc A (st w hw k hk)) (L.continuous_of_smoothG₄ a.1.1), bM_rt_left _ _ hk]
  exact k2 _ ((gV v a).2.2.1 _ (inv_mem hk.1))
end InducedModule.LanglandsLemma
end
end
