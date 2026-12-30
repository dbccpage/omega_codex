import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.PreparedVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.FormOperations.ContinuousOrbitVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightTranslateSmoothLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.ContinuousOrbitVectors (right_translate_apply right_translate_right_translate)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem mul_arch_embedding_comm (hc : AdelicGLComponentProperties k n) (g₁ : G k n) (h1 : glInfiniteComponent g₁ = 1) (x : GL (Fin n) (EE k)) : g₁ * jE x = jE x * g₁ := by
  refine hc.ext _ _ ?_ fun v => ?_
  · rw [map_mul, map_mul, h1, one_mul, mul_one]
  · rw [map_mul, map_mul, (hc.jE x).2 v, one_mul, mul_one]

theorem smooth_right_translate (hc : AdelicGLComponentProperties k n) (g₁ : G k n) (h1 : glInfiniteComponent g₁ = 1) (v : AdelicBoundedContinuous k n) (h : IsSmoothVector₃ v) : IsSmoothVector₃ (RightTranslationOperator₂ g₁ v) := by
  have e : orb (RightTranslationOperator₂ g₁ v) = fun Y => RightTranslationOperator₂ g₁ (orb v Y) := by
    funext Y
    unfold orb
    by_cases hY : IsUnit Y
    · rw [dif_pos hY, dif_pos hY, right_translate_right_translate, right_translate_right_translate, mul_arch_embedding_comm hc g₁ h1]
    · rw [dif_neg hY, dif_neg hY, map_zero]
  unfold IsSmoothVector₃
  rw [e]
  exact ((RightTranslationOperator₂ g₁).restrictScalars ℝ).contDiff.comp_contDiffOn h

theorem infinite_part_eq_one_of_norm_sub_one_le (y : G k n) (h : ‖(glInfiniteComponent y).val - 1‖ ≤ 0) : glInfiniteComponent y = 1 :=
  Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h))

theorem exists_level_right_translate (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (a : Sys k) (g₁ : G k n) (h1 : glInfiniteComponent g₁ = 1) (hA : IsTrivialOff (S : Set (Pl k)) g₁) (v : AdelicBoundedContinuous k n) (M' : (Ad k)ˣ)
    (hL : Lev Set.univ M' v) (hs : ∀ u ∉ S, Sat u v (a u)) : ∃ M, IsModulus₂ (S : Set (Pl k)) M ∧ Lev Set.univ M (RightTranslationOperator₂ g₁ v) := by
  have hU : {y : G k n | Near Set.univ 1 M' (g₁⁻¹ * y * g₁)} ∈ 𝓝 (1 : G k n) := by
    have hcont : Continuous fun y : G k n => g₁⁻¹ * y * g₁ := (continuous_const.mul continuous_id).mul continuous_const
    have h0 : {y : G k n | Near Set.univ 1 M' y} ∈ 𝓝 (g₁⁻¹ * 1 * g₁) := by
      rw [mul_one, inv_mul_cancel]
      exact hc.opn 1 M' one_pos
    exact hcont.continuousAt.preimage_mem_nhds h0
  obtain ⟨ε, M, hε, hM, hN⟩ := hc.nhd _ hU S
  refine ⟨M, hM, hc.lev Set.univ M _ (RightTranslationOperator₂ g₁ v).continuous fun u _ y g hy => ?_⟩
  rw [right_translate_apply, right_translate_apply]
  obtain ⟨y1, y2, y3⟩ := hy
  have hy1 := infinite_part_eq_one_of_norm_sub_one_le y y1
  by_cases hu : u ∈ S
  · have hn : Near (S : Set (Pl k)) ε M y := ⟨le_trans y1 hε.le, fun w hw => y2 w fun e => hw (by rw [Set.mem_singleton_iff.1 e]; exact hu), y3⟩
    obtain ⟨-, z2, z3⟩ : Near Set.univ 1 M' (g₁⁻¹ * y * g₁) := hN y hn
    have hz : Near Set.univ 0 M' (g₁⁻¹ * y * g₁) := by
      refine ⟨?_, z2, z3⟩
      rw [map_mul, map_mul, map_inv, h1, hy1]
      simp
    have e : g * y * g₁ = g * g₁ * (g₁⁻¹ * y * g₁) := by group
    rw [e]
    exact hL _ _ hz
  · have e1 : y = finitePlaceEmbedding u (gv u y) := by
      refine hc.ext _ _ ?_ fun w => ?_
      · rw [hy1, (hc.jF u _).1]
      · by_cases hw : w = u
        · subst hw
          rw [(hc.jF w _).2.1]
        · rw [(hc.jF u _).2.2 w hw]
          exact y2 w hw
    have e2 : y * g₁ = g₁ * y := by
      refine hc.ext _ _ ?_ fun w => ?_
      · rw [map_mul, map_mul, h1, hy1]
      · rw [map_mul, map_mul]
        by_cases hw : w = u
        · subst hw
          rw [hA w hu, one_mul, mul_one]
        · rw [y2 w hw, one_mul, mul_one]
    rw [mul_assoc, e2, ← mul_assoc, e1]
    exact (hs u hu).2.1 _ (y3 u).1 _

theorem main : AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → AdelicAnalysis.St_cmp → AdelicAnalysis.St_dif → MirabolicExpansion.St_co1 → ForcedZeros.WhittakerCoefficientBasePoint → SmoothVectors₃.LevelEigenspaceClosed → ExistsPreparedFactoredVector := by
  intro hchar hcusp hcmp hdif hco1 hbV hsp k _ _ _ 𝕜 _ ι _ A f S a v c κ W hc hUn hCl hs hsm hF
  obtain ⟨hcu, -, M', -, hL⟩ := hCl
  obtain ⟨η, c1, c2, c3⟩ := (hchar k).1 ⟨f.n, f.pos, v, hcu⟩
  dsimp only at c2 c3
  have hC := hcmp k f.n
  have hIn : In η (S : Set (Pl k)) a v := ⟨(hcusp k f.n v).1 hcu, c2, hs⟩
  have hpr : ∀ u ∉ S, (a u).prod ≠ 0 := fun u hu h0 => by
    have := (c3 u _ (hs u hu)).2
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have key : ∀ g₁ : G k f.n, glInfiniteComponent g₁ = 1 → IsTrivialOff (S : Set (Pl k)) g₁ → ∃ M, IsModulus₂ (S : Set (Pl k)) M ∧ In η (S : Set (Pl k)) a (RightTranslationOperator₂ g₁ v) ∧ Lev Set.univ M (RightTranslationOperator₂ g₁ v) ∧ IsSmoothVector₃ (RightTranslationOperator₂ g₁ v) ∧
      ∀ y x, glInfiniteComponent y = 1 → co (c : k) 0 (RightTranslationOperator₂ g₁ v) (y * jE x) = κ (y * g₁) * ∏ i, W i (A.gI i x) := by
    intro g₁ h1 hA
    obtain ⟨M, hM, hLM⟩ := exists_level_right_translate hC S a g₁ h1 hA v M' hL hs
    refine ⟨M, hM, ((hsp k f.n η (S : Set (Pl k)) Set.univ a 1 fun u hu => (hs u hu).1).2 v).1 g₁ hA hIn, hLM, smooth_right_translate hC g₁ h1 v hsm, fun y x hy => ?_⟩
    have e := (hco1 k f.n (c : k)).rt 0 v g₁ (y * jE x)
    have e' : co (c : k) 0 (RightTranslationOperator₂ g₁ v) (y * jE x) = co (c : k) 0 v (y * jE x * g₁) := e
    rw [e', mul_assoc, ← mul_arch_embedding_comm hC g₁ h1, ← mul_assoc]
    exact hF.2 _ x (by rw [map_mul, hy, h1, one_mul])
  by_cases hW : ∀ x : GL (Fin f.n) (EE k), ∏ i, W i (A.gI i x) = 0
  · obtain ⟨M, m1, m2, m3, m4, m5⟩ := key 1 (map_one _) fun u _ => map_one _
    exact ⟨η, M, RightTranslationOperator₂ 1 v, fun _ => 1, c1, m1, m2, m3, m4, ⟨⟨1, map_one _, one_ne_zero⟩, fun y x hy => by rw [m5 y x hy, hW x, mul_zero, mul_zero]⟩, one_ne_zero, hpr⟩
  · push Not at hW
    obtain ⟨x₀, hx₀⟩ := hW
    obtain ⟨y₀, hy₀, hκ⟩ := hF.1
    obtain ⟨D, hD⟩ := hdif k
    have hck : (c : k) ≠ 0 := by rcases hc with rfl | rfl <;> simp
    have hB : MirabolicExpansion.Base (n := f.n) (c : k) D (S : Set (Pl k)) (fun _ => 1) := by
      intro i
      refine ⟨by simp, fun u _ => by simp, fun _ u hu => ?_⟩
      have h1 := hUn.2 D hD u hu
      rw [← h1]
      rcases hc with rfl | rfl <;> simp [rt]
    obtain ⟨g, hgA, -, hg⟩ := hbV k f.n (c : k) D (S : Set (Pl k)) η a (fun _ => 1) v (y₀ * jE x₀) hck hD hIn hpr hB
      (by rw [hF.2 y₀ x₀ hy₀]; exact mul_ne_zero hκ hx₀)
    have hdg : (dg (fun _ : Fin f.n => (1 : (Ad k)ˣ)) : G k f.n) = 1 := Units.ext (by simp [dg])
    rw [hdg, one_mul] at hg
    have h1 : glInfiniteComponent (g * jE (glInfiniteComponent g)⁻¹) = 1 := by rw [map_mul, (hC.jE _).1, mul_inv_cancel]
    have hA : IsTrivialOff (S : Set (Pl k)) (g * jE (glInfiniteComponent g)⁻¹) := fun u hu => by rw [map_mul, (hC.jE _).2 u, mul_one, hgA u hu]
    have hgg : g = g * jE (glInfiniteComponent g)⁻¹ * jE (glInfiniteComponent g) := by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    rw [hgg, hF.2 _ _ h1] at hg
    obtain ⟨M, m1, m2, m3, m4, m5⟩ := key _ h1 hA
    have hk1 : κ (1 * (g * jE (glInfiniteComponent g)⁻¹)) ≠ 0 := by rw [one_mul]; exact left_ne_zero_of_mul hg
    exact ⟨η, M, _, fun y => κ (y * (g * jE (glInfiniteComponent g)⁻¹)), c1, m1, m2, m3, m4, ⟨⟨1, map_one _, hk1⟩, m5⟩, hk1, hpr⟩

end GeneralLinearForms.Proofs₂.RightTranslateSmoothLevel
