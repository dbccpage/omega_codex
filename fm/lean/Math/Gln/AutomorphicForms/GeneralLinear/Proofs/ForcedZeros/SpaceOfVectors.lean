import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.PartialLFunctionZeros

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroVectorSpace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → ForcedZeros.PrescribedLevelWhittakerVectors := by
  intro _ hc _ hco hrt hsp k _ _ _ n η S v A M₁ Mv 𝒢 ϑ hcard
  obtain ⟨⟨V1, hcl1, hV1⟩, hst1⟩ := hsp k n η (S : Set (Pl k)) {v}ᶜ A M₁ hcard
  obtain ⟨⟨V2, hcl2, hV2⟩, hst2⟩ := hsp k n η (S : Set (Pl k)) {v} A Mv hcard
  obtain ⟨L, -, hL⟩ := (hco k n 1).clm 0
  let V3 : Submodule ℂ (AdelicBoundedContinuous k n) :=
    { carrier := {w | ∀ g ∈ 𝒢, ∀ y, gv v y = 1 → L w (y * finitePlaceEmbedding v g) = ϑ g * L w y}
      add_mem' := fun {a b} ha hb g hg y hy => by
        simp only [map_add, BoundedContinuousFunction.coe_add, Pi.add_apply]
        rw [ha g hg y hy, hb g hg y hy]; ring
      zero_mem' := fun g _ y _ => by simp
      smul_mem' := fun c a ha g hg y hy => by
        simp only [map_smul, BoundedContinuousFunction.coe_smul, smul_eq_mul]
        rw [ha g hg y hy]; ring }
  have hcl3 : IsClosed (V3 : Set (AdelicBoundedContinuous k n)) := by
    have : (V3 : Set (AdelicBoundedContinuous k n)) = ⋂ g ∈ 𝒢, ⋂ y : G k n, ⋂ _ : gv v y = 1, {w | L w (y * finitePlaceEmbedding v g) = ϑ g * L w y} := by
      ext w; simp only [Set.mem_iInter, Set.mem_setOf_eq]; rfl
    rw [this]
    refine isClosed_biInter fun g _ => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    exact isClosed_eq ((continuous_eval_const (F := AdelicBoundedContinuous k n) (y * finitePlaceEmbedding v g)).comp L.continuous)
      (continuous_const.mul ((continuous_eval_const (F := AdelicBoundedContinuous k n) y).comp L.continuous))
  have hmem : ∀ w, w ∈ V1 ⊓ V2 ⊓ V3 ↔ In η S A w ∧ Lev {v}ᶜ M₁ w ∧ Lev {v} Mv w ∧ ∀ g ∈ 𝒢, ∀ y, gv v y = 1 → co 1 0 w (y * finitePlaceEmbedding v g) = ϑ g * co 1 0 w y := by
    intro w
    rw [Submodule.mem_inf, Submodule.mem_inf, hV1, hV2]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _, h3⟩, h4⟩
      exact ⟨h1, h2, h3, fun g hg y hy => by rw [← hL]; exact h4 g hg y hy⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h1, h3⟩, fun g hg y hy => by have := h4 g hg y hy; rwa [← hL] at this⟩
  refine ⟨V1 ⊓ V2 ⊓ V3, ?_, fun w hw y' => ?_, hmem⟩
  · exact (hcl1.inter hcl2).inter hcl3
  · obtain ⟨h1, h2, h3, h4⟩ := (hmem w).1 hw
    refine (hmem _).2 ⟨(hst1 w).1 (jE y') (fun u _ => ((hc k n).jE y').2 u) h1, (hst1 w).2 y' h2, (hst2 w).2 y' h3, fun g hg y hy => ?_⟩
    have e : ∀ x, co 1 0 (RightTranslationOperator₂ (jE y') w) x = co 1 0 w (x * jE y') := fun x => by
      rw [← (hco k n 1).rt 0 w (jE y') x]
      congr 1
    have hcomm : finitePlaceEmbedding v g * jE y' = jE y' * finitePlaceEmbedding v g := by
      apply (hc k n).ext
      · rw [map_mul, map_mul, ((hc k n).jF v g).1, one_mul, mul_one]
      · intro u; rw [map_mul, map_mul, ((hc k n).jE y').2 u, one_mul, mul_one]
    rw [e, e, mul_assoc, hcomm, ← mul_assoc]
    exact h4 g hg _ (by rw [map_mul, hy, ((hc k n).jE y').2 v, one_mul])

end GeneralLinearForms.Proofs₂.ForcedZeroVectorSpace
