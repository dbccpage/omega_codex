import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelFunctionalEquation.CentralCharacterSpace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ModelOfLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LocalLevelBound GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation
open GeneralLinearForms.Proofs₂.ContinuousOrbitVectors (right_translate_apply right_translate_right_translate closed_co)
open GeneralLinearForms.Proofs₂.RightTranslateSmoothLevel (mul_arch_embedding_comm infinite_part_eq_one_of_norm_sub_one_le)

theorem main : ConverseTheoremPreliminaries.St_base → RankinSelbergIntegrals.St_ok0 → SmoothVectors₃.LevelEigenspaceClosed → ArchimedeanParameters.St_cs → ArchimedeanModels.PrincipalSeriesModelExists → ArchimedeanModels.InvariantSpaceUnitaryCentralCharacter → ProductsFromTransfers.LebesgueMeasureSelfDual → ArchimedeanParameters.St_nz → EisensteinSums.St_sh → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.LevelIffLocalLevel → ControlledLevelTwist → ControlledLevelModelExists := by
  intro hb hok hsp hcs hmod descentField1 hsd hnz hsh hcoL hclsp _ hjS k _ _ _ _ A S M hgA hDq hU g b hPar hLz
  have C := hb.cmp k g.n
  obtain ⟨M₀, 𝒰₀, hMd0, hCS0, hne0, hSat0⟩ := hcs k g S b hPar
  obtain ⟨L, hL, κ₀, ⟨y, hy1, hyκ⟩, hmd⟩ := hmod k ℝ volume (k →+* ℂ) A (-1) g M₀ 𝒰₀ hsd (Or.inr rfl) hCS0 hne0
  obtain ⟨om, -, hom⟩ := descentField1 k g M₀ 𝒰₀ hCS0
  choose F₀ hF₀ hW₀ using fun τ : k →+* ℂ => hnz ℝ volume hsd g.n (((-1 : ℤ) : ℝ)) (L τ) (by norm_num) (hL.1 τ)
  obtain ⟨v₀, hv₀, -, -, hco₀⟩ := hmd F₀ hF₀
  have hP₀ : (∏ τ, Wf volume (((-1 : ℤ) : ℝ)) (L τ) (F₀ τ) 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => hW₀ τ
  have hval : ∀ y : G k g.n, glInfiniteComponent y = 1 → co (((-1 : ℤ) : k)) 0 v₀ y = κ₀ y * ∏ τ, Wf volume (((-1 : ℤ) : ℝ)) (L τ) (F₀ τ) 1 := by
    intro y hy
    have := hco₀ y 1 hy
    simpa only [map_one, mul_one] using this
  have hb' : ∀ u ∉ S, (b u).card = g.n ∧ (0 : ℂ) ∉ b u := fun u hu => ⟨(hPar u hu).1, fun h0 => ((hok.api k).nrm S b ⟨g, hPar⟩ u hu).2 0 h0 rfl⟩
  obtain ⟨y₀, hy₀, hy₀ne⟩ := base_pt C hsh S b _ (unramified_neg_one_of_one hU) hb' v₀ v₀.continuous (hom v₀ hv₀).2.1 (hSat0 v₀ hv₀) y hy1
    (by rw [hval y hy1]; exact mul_ne_zero hyκ hP₀)
  have hv₀ne : v₀ ≠ 0 := by
    intro h
    apply hy₀ne
    have e := hcoL k g.n (((-1 : ℤ) : k)) 0 0 v₀ v₀.continuous
    have e0 : ∀ φ : G k g.n → ℂ, act 0 φ = 0 := fun φ => by funext x; simp [act]
    rw [e0, e0] at e
    rw [h, BoundedContinuousFunction.coe_zero, e]
    rfl
  obtain ⟨η, hη⟩ := eta om v₀ (fun h => hv₀ne (DFunLike.coe_injective h)) (hom v₀ hv₀).2.2
  have hIn : ∀ v ∈ 𝒰₀, v ≠ 0 → In η (S : Set (Pl k)) b v := fun v hv h0 => by
    obtain ⟨hc, -⟩ := (hCS0.2 v hv).1.resolve_left h0
    exact ⟨(hb.cusp k g.n v).1 hc, fun z g' => by rw [hη]; exact (hom v hv).2.2 z g', fun u hu => hSat0 v hv u (by simpa using hu)⟩
  obtain ⟨M₁, hMd1, hlev1⟩ := lev_rt' C S y₀ hy₀.1 hy₀.2 M₀
  obtain ⟨ν, hν, H⟩ := hjS k A S M hgA hDq hU g (-1) M₁ (Or.inr rfl) hLz hMd1
  obtain ⟨𝒰, hCS, hSat, hmem⟩ := space hb.cusp hsp g C S b hPar η (M ^ (2 * g.n)) (modulus_pow_isModulus hDq.2.1 _)
  let Lop : AdelicBoundedContinuous k g.n →L[ℂ] AdelicBoundedContinuous k g.n := (TT ν).comp (RankinSelbergDefinitions.RightTranslationOperator₂ y₀)
  have hν1 : ∀ y ∈ ν.support, glInfiniteComponent y = 1 := fun y hy => (hν y hy).1
  have hLc : ∀ x w, Lop (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w) = RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) (Lop w) := by
    intro x w
    show TT ν (RankinSelbergDefinitions.RightTranslationOperator₂ y₀ (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w)) = RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) (TT ν (RankinSelbergDefinitions.RightTranslationOperator₂ y₀ w))
    rw [← TT_comm C ν hν1, right_translate_right_translate, right_translate_right_translate, mul_arch_embedding_comm C y₀ hy₀.1]
  have hfun : ∀ w : AdelicBoundedContinuous k g.n, (Lop w : G k g.n → ℂ) = act ν (RankinSelbergDefinitions.RightTranslationOperator₂ y₀ w) := fun w => TT_apply ν _
  have hrne : ∀ v : AdelicBoundedContinuous k g.n, v ≠ 0 → (RankinSelbergDefinitions.RightTranslationOperator₂ y₀ v : G k g.n → ℂ) ≠ 0 := by
    intro v h0 h
    apply h0
    ext g'
    have := congrFun h (g' * y₀⁻¹)
    simpa [right_translate_apply] using this
  have hClT : ∀ v ∈ 𝒰₀, v ≠ 0 → InCuspidalClass g (RankinSelbergDefinitions.RightTranslationOperator₂ y₀ v) := fun v hv h0 =>
    hclsp k g v _ S ((hCS0.2 v hv).1.resolve_left h0) (Submodule.subset_span ⟨y₀, hy₀, rfl⟩) (hrne v h0)
  have hcard : ∀ u ∉ (S : Set (Pl k)), (b u).card = g.n := fun u hu => (hPar u (by simpa using hu)).1
  have hU' : ∀ v ∈ 𝒰₀, Lop v ∈ 𝒰 := by
    intro v hv
    by_cases h0 : v = 0
    · rw [h0, map_zero]; exact 𝒰.zero_mem
    · refine hmem _ ?_ ?_ (co_L Lop hLc v (hCS0.2 v hv).2.2.1)
      · exact in_T C hsp η S b hcard ν (fun y hy => (hν y hy).2) _ (((hsp k g.n η (S : Set (Pl k)) ∅ b 1 hcard).2 v).1 y₀ hy₀.2 (hIn v hv h0))
      · rw [hfun]; exact (H _ (hClT v hv h0) (hlev1 v b (hCS0.2 v hv).2.1 (hSat0 v hv))).1
  have e1 : ∀ v : AdelicBoundedContinuous k g.n, co (((-1 : ℤ) : k)) 0 (RankinSelbergDefinitions.RightTranslationOperator₂ y₀ v : G k g.n → ℂ) = fun g' => co (((-1 : ℤ) : k)) 0 v (g' * y₀) := by
    intro v
    have := hcoL k g.n (((-1 : ℤ) : k)) 0 (Finsupp.single y₀ 1) v v.continuous
    rw [act_single, act_single] at this
    exact this
  have hform : ∀ (v : AdelicBoundedContinuous k g.n) (P : GL (Fin g.n) (EE k) → ℂ), (∀ y x, glInfiniteComponent y = 1 → co (((-1 : ℤ) : k)) 0 v (y * jE x) = κ₀ y * P x) →
      ∀ y x, glInfiniteComponent y = 1 → co (((-1 : ℤ) : k)) 0 (Lop v) (y * jE x) = act ν (fun z => κ₀ (z * y₀)) y * P x := by
    intro v P h y x hy
    rw [hfun, hcoL k g.n _ 0 ν _ (RankinSelbergDefinitions.RightTranslationOperator₂ y₀ v).continuous, e1]
    exact fct C _ κ₀ P h ν hν1 y₀ hy₀.1 y x hy
  have hκ1 : act ν (fun z => κ₀ (z * y₀)) 1 ≠ 0 := by
    intro hκ
    have h1 := hform v₀ _ hco₀ 1 1 (map_one _)
    have h2 := (H _ (hClT v₀ hv₀ hv₀ne) (hlev1 v₀ b (hCS0.2 v₀ hv₀).2.1 (hSat0 v₀ hv₀))).2 1 (fun u _ => map_one _)
    rw [map_one, mul_one, hfun, h2, e1, hκ, zero_mul] at h1
    exact hy₀ne (by simpa only [one_mul] using h1)
  refine ⟨L, act ν (fun z => κ₀ (z * y₀)), ⟨hPar, hL.1, hκ1, 𝒰, hCS, hSat, fun F hF => ?_⟩, hL⟩
  obtain ⟨v, hv, hs, hsA, hco⟩ := hmd F hF
  refine ⟨Lop v, hU' v hv, smooth_map_of_commute_rightTranslate Lop hLc v hs, ?_, hF, ⟨1, map_one _, hκ1⟩, ?_⟩
  · rw [hfun]; exact SmA_act_of_ginf_eq_one A C (SmA_comp_mul_right A C y₀ hy₀.1 hsA) ν hν1
  · have e : (((-1 : ℤ) : ℝ)) = -1 := by norm_num
    intro y x hy
    have := hform v _ hco y x hy
    rw [e] at this
    exact this

end GeneralLinearForms.Proofs₂.ModelOfLevel
