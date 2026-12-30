import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.DualWhittakerFunction₄
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientFourierRelation → GodementJacquet.St_fin1 → WhittakerDualBasisExpansion := by
  intro _ _ _ _ _ _ cusp _ co1 _ co4 fin1 k _ _ _ _ f V hfin hV
  have A := co1 k f.n 1
  obtain ⟨Lc, -, hLc⟩ := A.clm 0
  have bc : ∀ ψ ∈ V, ∃ ψb : AdelicBoundedContinuous k f.n, ⇑ψb = ψ := fun ψ hψ => by
    rcases hV ψ hψ with rfl | h
    · exact ⟨0, rfl⟩
    · exact exists_boundedContinuous_of_class h
  let Wm : V →ₗ[ℂ] (G k f.n → ℂ) :=
    { toFun := fun ψ => co 1 0 ψ.1
      map_add' := fun a b => by
        obtain ⟨a', ha⟩ := bc a.1 a.2
        obtain ⟨b', hb⟩ := bc b.1 b.2
        show co 1 0 (a.1 + b.1) = co 1 0 a.1 + co 1 0 b.1
        rw [← ha, ← hb, ← BoundedContinuousFunction.coe_add, ← hLc, ← hLc, ← hLc, map_add]; rfl
      map_smul' := fun c a => by
        obtain ⟨a', ha⟩ := bc a.1 a.2
        show co 1 0 (c • a.1) = c • co 1 0 a.1
        rw [← ha, show c • ⇑a' = ⇑(c • a') from rfl, ← hLc, ← hLc, map_smul]; rfl }
  have inj : ∀ ψ : V, Wm ψ = 0 → ψ = 0 := fun ψ h => by
    by_contra h0
    rcases hV ψ.1 ψ.2 with e | hc
    · exact h0 (Subtype.ext e)
    · obtain ⟨ψb, hb⟩ := exists_boundedContinuous_of_class hc
      have cu : IsCuspidalFunction₂ ⇑ψb := by rw [hb]; exact (cusp k f.n ψ.1).1 hc.1
      refine (co4 k f.n 1 ψb one_ne_zero cu).2 (fun e => h0 (Subtype.ext ?_)) (by rw [hb]; exact h)
      rw [← hb, e]; rfl
  let dl : Module.Dual ℂ V →ₗ[ℂ] (V → ℂ) := { toFun := fun l => ⇑l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have fd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun (g : G k f.n) (ψ : V) => co 1 0 ψ.1 g)) := by
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ LinearMap.range dl)
    rintro _ ⟨g, rfl⟩
    exact ⟨(LinearMap.proj g).comp Wm, rfl⟩
  obtain ⟨N, x, c, hc, hF⟩ := fin1 (G k f.n) V (fun g ψ => co 1 0 ψ.1 g) fd
  have rg : ∀ r, c r ∈ LinearMap.range Wm := fun r => by
    refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.range Wm) (hc r)
    rintro _ ⟨ψ, rfl⟩
    exact ⟨ψ, rfl⟩
  choose e he using rg
  refine ⟨N, x, fun r => (e r).1, fun r => (e r).2, fun ψ hψ => ?_⟩
  have : (⟨ψ, hψ⟩ : V) - ∑ r, co 1 0 ψ (x r) • e r = 0 := by
    refine inj _ ?_
    rw [map_sub, map_sum, sub_eq_zero]
    funext g
    rw [Finset.sum_apply]
    show co 1 0 ψ g = _
    rw [show co 1 0 ψ g = ∑ r, c r g * co 1 0 ψ (x r) from hF g ⟨ψ, hψ⟩]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, he]
    show _ = co 1 0 ψ (x r) * c r g
    ring
  have h2 := congrArg Subtype.val (sub_eq_zero.1 this)
  refine (h2 : ψ = _).trans ?_
  simp

end GeneralLinearForms.Proofs₂.DualWhittakerFunction₄
