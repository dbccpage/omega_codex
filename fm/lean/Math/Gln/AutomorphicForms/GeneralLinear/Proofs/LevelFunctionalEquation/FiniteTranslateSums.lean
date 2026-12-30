import Gln.AutomorphicForms.GeneralLinear.RankinSelbergFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.DeeperModuli
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.TranslateLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.TwistSmoothness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ModelOfLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.ContinuousOrbitVectors (right_translate_apply right_translate_right_translate)
open GeneralLinearForms.Proofs₂.RightTranslateSmoothLevel (mul_arch_embedding_comm infinite_part_eq_one_of_norm_sub_one_le)
open GeneralLinearForms.Proofs₂.DeterminantCharacterTwist (archVectorFieldWord_cons smooth_add_const_mul)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def TT (ν : G k n →₀ ℂ) : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n := ∑ y ∈ ν.support, ν y • RankinSelbergDefinitions.RightTranslationOperator₂ y

theorem TT_apply (ν : G k n →₀ ℂ) (w : AdelicBoundedContinuous k n) : (TT ν w : G k n → ℂ) = act ν w := by
  funext g
  unfold TT act Finsupp.sum
  rw [ContinuousLinearMap.sum_apply, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  rfl

theorem TT_comm (hc : AdelicGLComponentProperties k n) (ν : G k n →₀ ℂ) (hν : ∀ y ∈ ν.support, glInfiniteComponent y = 1) (x : GL (Fin n) (EE k)) (w : AdelicBoundedContinuous k n) :
    TT ν (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w) = RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) (TT ν w) := by
  unfold TT
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [right_translate_right_translate, right_translate_right_translate, mul_arch_embedding_comm hc y (hν y hy)]

theorem TT_mem (V : Submodule ℂ (AdelicBoundedContinuous k n)) (ν : G k n →₀ ℂ) (w : AdelicBoundedContinuous k n) (h : ∀ y ∈ ν.support, RankinSelbergDefinitions.RightTranslationOperator₂ y w ∈ V) : TT ν w ∈ V := by
  unfold TT
  rw [ContinuousLinearMap.sum_apply]
  exact V.sum_mem fun y hy => V.smul_mem _ (h y hy)

theorem smooth_map_of_commute_rightTranslate (L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (hL : ∀ x w, L (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w) = RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) (L w)) (v : AdelicBoundedContinuous k n) (h : RankinSelbergDefinitions.IsSmoothVector₃ v) : RankinSelbergDefinitions.IsSmoothVector₃ (L v) := by
  have e : orb (L v) = fun Y => L (orb v Y) := by
    funext Y
    unfold orb
    by_cases hY : IsUnit Y
    · rw [dif_pos hY, dif_pos hY, hL]
    · rw [dif_neg hY, dif_neg hY, map_zero]
  unfold RankinSelbergDefinitions.IsSmoothVector₃
  rw [e]
  exact (L.restrictScalars ℝ).contDiff.comp_contDiffOn h

theorem co_L (L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (hL : ∀ x w, L (RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) w) = RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) (L w)) (v : AdelicBoundedContinuous k n)
    (h : Continuous fun x : GL (Fin n) (EE k) => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v) : Continuous fun x : GL (Fin n) (EE k) => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) (L v) :=
  (L.continuous.comp h).congr fun x => hL x v

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι)

theorem wd_tr (hc : AdelicGLComponentProperties k n) (y : G k n) (hy : glInfiniteComponent y = 1) (w : List (ι × Fin n × Fin n × Bool)) (v : G k n → ℂ) :
    archVectorFieldWord A w (fun g => v (g * y)) = fun g => archVectorFieldWord A w v (g * y) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [archVectorFieldWord_cons, archVectorFieldWord_cons, ih]
    funext g
    unfold lie
    congr 1
    funext t
    have e := mul_arch_embedding_comm hc y hy (A.infinitePlaceEmbedding₃ p.1 (Matrix.isUnit_exp ((t : 𝕜) • (single p.2.1 p.2.2.1 (if p.2.2.2 then RCLike.I else 1) : Matrix (Fin n) (Fin n) 𝕜))).unit)
    show archVectorFieldWord A w v (g * jE (A.infinitePlaceEmbedding₃ p.1 _) * y) = archVectorFieldWord A w v (g * y * jE (A.infinitePlaceEmbedding₃ p.1 _))
    rw [mul_assoc, mul_assoc, e]

theorem SmA_comp_mul_right (hc : AdelicGLComponentProperties k n) (y : G k n) (hy : glInfiniteComponent y = 1) {v : G k n → ℂ} (h : IsSmoothAtInfinity₄ A v) : IsSmoothAtInfinity₄ A fun g => v (g * y) := by
  intro w
  rw [wd_tr A hc y hy]
  obtain ⟨h1, ⟨C, h2⟩, h3⟩ := h w
  refine ⟨h1.comp (continuous_mul_const y), ⟨C, fun g => h2 _⟩, fun i g => ?_⟩
  obtain ⟨Φ, a1, a2⟩ := h3 i (g * y)
  refine ⟨Φ, a1, fun x => ?_⟩
  rw [← a2]
  show archVectorFieldWord A w v (g * jE (A.infinitePlaceEmbedding₃ i x) * y) = archVectorFieldWord A w v (g * y * jE (A.infinitePlaceEmbedding₃ i x))
  rw [mul_assoc, mul_assoc, mul_arch_embedding_comm hc y hy]

theorem SmA_sum_mul_translate (hc : AdelicGLComponentProperties k n) {u : G k n → ℂ} (h : IsSmoothAtInfinity₄ A u) (c : G k n → ℂ) (s : Finset (G k n)) :
    (∀ y ∈ s, glInfiniteComponent y = 1) → IsSmoothAtInfinity₄ A fun g => ∑ y ∈ s, c y * u (g * y) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    have := smooth_add_const_mul A h h (-1)
    convert this using 2
    simp
  | insert a s ha ih =>
    intro hs
    have := smooth_add_const_mul A (ih fun y hy => hs y (Finset.mem_insert_of_mem hy)) (SmA_comp_mul_right A hc a (hs a (Finset.mem_insert_self a s)) h) (c a)
    convert this using 2
    rw [Finset.sum_insert ha, add_comm]

theorem SmA_act_of_ginf_eq_one (hc : AdelicGLComponentProperties k n) {u : G k n → ℂ} (h : IsSmoothAtInfinity₄ A u) (ν : G k n →₀ ℂ) (hν : ∀ y ∈ ν.support, glInfiniteComponent y = 1) : IsSmoothAtInfinity₄ A (act ν u) :=
  SmA_sum_mul_translate A hc h ν ν.support hν

theorem lev_rt' (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (g₁ : G k n) (h1 : glInfiniteComponent g₁ = 1) (hA : IsTrivialOff (S : Set (Pl k)) g₁) (M' : (Ad k)ˣ) :
    ∃ M, IsModulus₂ (S : Set (Pl k)) M ∧ ∀ (v : AdelicBoundedContinuous k n) (a : Sys k), Lev Set.univ M' v → (∀ u ∉ S, Sat u v (a u)) → Lev Set.univ M (RankinSelbergDefinitions.RightTranslationOperator₂ g₁ v) := by
  have hU : {y : G k n | Near Set.univ 1 M' (g₁⁻¹ * y * g₁)} ∈ 𝓝 (1 : G k n) := by
    have hcont : Continuous fun y : G k n => g₁⁻¹ * y * g₁ := (continuous_const.mul continuous_id).mul continuous_const
    have h0 : {y : G k n | Near Set.univ 1 M' y} ∈ 𝓝 (g₁⁻¹ * 1 * g₁) := by
      rw [mul_one, inv_mul_cancel]
      exact hc.opn 1 M' one_pos
    exact hcont.continuousAt.preimage_mem_nhds h0
  obtain ⟨ε, M, hε, hM, hN⟩ := hc.nhd _ hU S
  refine ⟨M, hM, fun v a hL hs => hc.lev Set.univ M _ (RankinSelbergDefinitions.RightTranslationOperator₂ g₁ v).continuous fun u _ y g hy => ?_⟩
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

end GeneralLinearForms.Proofs₂.ModelOfLevel
