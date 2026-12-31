import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GaugeEstimates.TranslationClosedClass
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.IwasawaFlatSections

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeEstimatesMain
open GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem gr_one [IsTotallyReal k] (τ : k →+* ℂ) (y : G k n) (hy : glInfiniteComponent y = 1) : gr τ y = 1 := by
  apply Units.ext
  ext i j
  have e : (gr τ y).val i j = ((Pi.evalRingHom _ ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩).comp (RingHom.fst _ _)) ((glInfiniteComponent y).val i j) := rfl
  rw [e, hy]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem sh_lev (C1 : AdelicGLComponentProperties k n) {T : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (hs : IsSphericalWhittakerOff 1 T a sh) : Lev Set.univ 1 sh := by
  refine C1.lev Set.univ 1 sh hs.cont fun v _ z g hz => ?_
  obtain ⟨-, hA, hK⟩ := hz
  by_cases hv : v ∈ T
  · refine hs.dep _ _ fun v' hv' => ?_
    rw [map_mul, hA v' (fun h => hv' (by rw [Set.mem_singleton_iff.1 h]; exact hv)), mul_one]
  · rw [← (hs.sat v hv).1.2.1 _ (hK v).1 g]
    refine hs.dep _ _ fun v' _ => ?_
    rw [map_mul, map_mul]
    by_cases h : v' = v
    · subst h; rw [(C1.jF _ _).2.1]
    · rw [(C1.jF _ _).2.2 v' h, hA v' h]

theorem wd_lev [IsTotallyReal k] (C1 : AdelicGLComponentProperties k n) {T : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (hs : IsSphericalWhittakerOff 1 T a sh) (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ)
    (y : G k n) (hy : glInfiniteComponent y = 1) : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M fun g => WhittakerProduct₂ w sh (g * y) := by
  have hV : {x : G k n | Near Set.univ 1 1 x} ∈ 𝓝 (1 : G k n) := C1.opn 1 1 one_pos
  have hc : Continuous fun u : G k n => y⁻¹ * u * y := (continuous_const.mul continuous_id).mul continuous_const
  have hU : {u : G k n | Near Set.univ 1 1 (y⁻¹ * u * y)} ∈ 𝓝 (1 : G k n) :=
    (hc.continuousAt (x := 1)).preimage_mem_nhds (t := {x : G k n | Near Set.univ 1 1 x}) (by simpa using hV)
  obtain ⟨ε, M, hε, hM, hN⟩ := C1.nhd' _ hU
  refine ⟨M, hM, fun z g hz => ?_⟩
  have hx : Near Set.univ 1 1 (y⁻¹ * z * y) := hN z ⟨hz.1.trans hε.le, hz.2⟩
  have hz1 : glInfiniteComponent z = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hz.1))
  have hg : glInfiniteComponent (y⁻¹ * z * y) = 1 := by rw [map_mul, map_mul, map_inv, hy, hz1]; simp
  have hx0 : Near Set.univ 0 1 (y⁻¹ * z * y) := ⟨by rw [hg]; simp, hx.2⟩
  have e : g * z * y = g * y * (y⁻¹ * z * y) := by group
  show WhittakerProduct₂ w sh (g * z * y) = WhittakerProduct₂ w sh (g * y)
  rw [e]
  unfold ArchimedeanConverse.WhittakerProduct₂
  rw [sh_lev C1 hs _ _ hx0]
  simp only [map_mul (gr _) (g * y), gr_one _ _ hg, mul_one]

theorem closed [IsTotallyReal k] (C1 : AdelicGLComponentProperties k (m + 1)) (hk : JacquetFunctionals.InducedSpaceStability) {T : Finset (Pl k)} {a : Sys k} {sh : G k (m + 1) → ℂ} (hs : IsSphericalWhittakerOff 1 T a sh)
    (R : (k →+* ℂ) → List (ℤ × ℂ)) (W : G k (m + 1) → ℂ) (hW : W ∈ FaT R sh) (y' : G k (m + 1)) : (fun g => W (g * y')) ∈ FaT R sh := by
  obtain ⟨f₀, y, hf, hy, e⟩ := hW
  obtain ⟨y'', h1, h2⟩ := C1.ex 1 (fun v => gv v (y' * y)) (C1.ae _)
  refine ⟨fun τ x => f₀ τ (x * gr τ y'), y'', fun τ => (hk ℝ (m + 1) _ _ _ (hf τ) (hf τ)).2.2.2.2 _, h1, fun g => ?_⟩
  show W (g * y') = _
  rw [e]
  unfold ArchimedeanConverse.WhittakerProduct₂
  congr 1
  · refine Finset.prod_congr rfl fun τ _ => ?_
    simp only [map_mul, gr_one τ y hy, gr_one τ y'' h1, mul_one, Wf, mul_assoc]
  · refine hs.dep _ _ fun v _ => ?_
    rw [map_mul, map_mul, map_mul, h2, map_mul, mul_assoc]

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_fam → ConverseTheoremPreliminaries.RankinSelbergUniformGauge → ConverseTheoremPreliminaries.ArchimedeanIwasawaBounds → ConverseTheoremPreliminaries.UnipotentCosetSumMajorant → JacquetFunctionals.InducedSpaceStability → InducedWhittakerFunctionGrowth → FiniteAdelicTranslateGauge → AutomorphicFamilyModerateGrowth := by
  intro hb hfam hgw hiw hmaj hk hwfC hgwY k _ _ _ m T a shT af R hUn hs _ hwt ha1 haut
  have C1 := hb.cmp k (m + 1)
  have key : ∀ W ∈ FaT R shT, ∃ (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) (y : G k (m + 1)), (∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) ∧ glInfiniteComponent y = 1 ∧ W = fun g => WhittakerProduct₂ w shT (g * y) := by
    rintro W ⟨f₀, y, hf, hy, e⟩
    exact ⟨_, y, fun τ => hwfC (m + 1) 1 _ one_ne_zero _ (hf τ), hy, funext e⟩
  have hP : Good T (· ∈ FaT R shT) := by
    intro W hW
    obtain ⟨w, y, hw, hy, rfl⟩ := key W hW
    obtain ⟨g1, g2, g3⟩ := hgwY k (m + 1) T a shT w y hUn hs hw hy
    exact ⟨g1, g2, g3, closed C1 hk hs R _ hW⟩
  refine ⟨⟨hwt, ha1⟩, haut, fun W hW => ?_⟩
  obtain ⟨u1, u2⟩ := uwG hb hfam hgw hiw hmaj hP hW hwt
  obtain ⟨g1, g2, -, g4⟩ := hP W hW
  refine ⟨g2, g1.1, g4, ?_, u1, u2⟩
  obtain ⟨w, y, -, hy, rfl⟩ := key W hW
  exact wd_lev C1 hs w y hy

end GeneralLinearForms.Proofs₂.GaugeEstimatesMain
