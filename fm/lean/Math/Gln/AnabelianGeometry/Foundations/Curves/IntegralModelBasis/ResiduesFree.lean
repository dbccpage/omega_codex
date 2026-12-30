import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ResiduesIntegral
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem residuesFreeModule_holds : ResiduesFreeModule := by
  intro l _ Ω κ F _ _ _ _ b M
  letI : Algebra (Polynomial κ) (∀ i, M.Fb i) :=
    (Pi.ringHom fun i => (aeval (M.red i M.t)).toRingHom).toAlgebra
  have hsmul : ∀ (p : Polynomial κ) (v : ∀ i, M.Fb i) (i : Fin M.n),
      (p • v) i = aeval (M.red i M.t) p * v i := fun p v i => by
    rw [Algebra.smul_def]; rfl
  let Abar : Submodule (Polynomial κ) (∀ i, M.Fb i) :=
    { carrier := {v | ∃ a ∈ IntegralOverChart b M.t, v = fun i => M.red i a}
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩
        exact ⟨a + a', IsIntegral.add ha ha', funext fun i =>
          (gaussModel_red_add₂ M i (mem_prolongation_of_mem_integralOverChart M ha i) (mem_prolongation_of_mem_integralOverChart M ha' i)).symm⟩
      zero_mem' := ⟨0, isIntegral_zero, funext fun i => (red_zero_eq_zero₂ M i).symm⟩
      smul_mem' := by
        rintro p _ ⟨a, ha, rfl⟩
        obtain ⟨q, rfl⟩ := Polynomial.map_surjective b.r b.ok.2.1 p
        refine ⟨q.eval₂ (ArtinSchreierPicard.up b.O) M.t * a, IsIntegral.mul (eval_mem_integralOverChart M q) ha, funext fun i => ?_⟩
        rw [hsmul, gaussModel_red_mul₃ M i (mem_prolongation_of_mem_integralOverChart M (eval_mem_integralOverChart M q) i) (mem_prolongation_of_mem_integralOverChart M ha i),
          red_eval_parameter_eq_aeval M i q] }
  choose m g hg1 hg2 using fun i => residueIntegralClosureFinite_holds l Ω κ F b M i
  let Bfin : Submodule (Polynomial κ) (∀ i, M.Fb i) :=
    Submodule.span (Polynomial κ) (Set.range fun p : (Σ i, Fin (m i)) => Pi.single p.1 (g p.1 p.2))
  have hle : Abar ≤ Bfin := by
    rintro _ ⟨a, ha, rfl⟩
    have hdec : (fun i => M.red i a) = ∑ i, Pi.single i (M.red i a) := (Finset.univ_sum_single _).symm
    rw [hdec]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨q, hq⟩ := hg2 i (M.red i a) (isIntegral_red_of_mem_integralOverChart M i ha)
    have : Pi.single i (M.red i a) = ∑ k, q k • (Pi.single i (g i k) : ∀ j, M.Fb j) := by
      funext j
      rw [Finset.sum_apply]
      by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same, hsmul]
        exact hq
      · simp [Pi.single_eq_of_ne hj, hsmul]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, k⟩, rfl⟩)
  haveI : Module.Finite (Polynomial κ) Bfin := Module.Finite.span_of_finite _ (Set.finite_range _)
  haveI : Module.Finite (Polynomial κ) Abar :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  haveI : Module.IsTorsionFree (Polynomial κ) Abar := ⟨fun r hr v w hvw => by
    have hr0 : r ≠ 0 := hr.ne_zero
    apply Subtype.ext; funext i
    have h1 := congrFun (congrArg Subtype.val hvw) i
    simp only [Submodule.coe_smul, hsmul] at h1
    exact mul_left_cancel₀ (fun h => transcendental_reduction_coordinate₂ M i ⟨r, hr0, h⟩) h1⟩
  obtain ⟨N, bB⟩ := Module.basisOfFiniteTypeTorsionFree' (R := Polynomial κ) (M := Abar)
  have hb : ∀ s, ∃ a ∈ IntegralOverChart b M.t, ((bB s : Abar) : ∀ i, M.Fb i) = fun i => M.red i a := fun s => (bB s).2
  choose e heI he using hb
  refine ⟨N, e, heI, fun p hp => ?_, fun a ha => ?_⟩
  · have h0 : ∑ s, p s • bB s = 0 := by
      apply Subtype.ext; funext i
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, hsmul, he]
      exact hp i
    funext s
    exact Fintype.linearIndependent_iff.1 bB.linearIndependent p h0 s
  · let v : Abar := ⟨fun i => M.red i a, a, ha, rfl⟩
    refine ⟨fun s => bB.repr v s, fun i => ?_⟩
    have h1 := congrFun (congrArg Subtype.val (bB.sum_repr v)) i
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, hsmul, he] at h1
    exact h1.symm

end PadicSections.G.LocalCurveModels
