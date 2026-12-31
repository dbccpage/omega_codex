import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ArchimedeanFactors

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ModelEntriesAtPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def P (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (i : ι) : (Fin (n * n) → RankinSelbergDefinitions.EE k) →L[ℝ] GodementJacquet.Mx n 𝕜 :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun c =>
    ((ContinuousLinearMap.proj i : (ι → 𝕜) →L[ℝ] 𝕜).comp (A.E.toAddEquiv.toAddMonoidHom.toRealLinearMap A.cont)).comp
      (ContinuousLinearMap.proj (finProdFinEquiv (a, c)))

theorem P_apply (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : Fin (n * n) → RankinSelbergDefinitions.EE k) :
    P A n i x = fun a c => A.E (x (finProdFinEquiv (a, c))) i := rfl

def R (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (y : ι → GodementJacquet.Mx n 𝕜) (j : Fin (n * n)) : RankinSelbergDefinitions.EE k :=
  A.E.symm fun i => y i (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

theorem R_cont (A : UniformInfinitePlaces k 𝕜 ι) : Continuous (R A n) := by
  refine continuous_pi fun j => A.conti.comp (continuous_pi fun i => ?_)
  exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply i))

theorem R_P (A : UniformInfinitePlaces k 𝕜 ι) (x : Fin (n * n) → RankinSelbergDefinitions.EE k) : R A n (fun i => P A n i x) = x := by
  funext j
  simp only [R, P_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  exact A.E.symm_apply_apply _

theorem main : St_bTs := by
  intro k _ _ 𝕜 _ ι _ A n Ψ h
  have e : (bT A fun i => Ψ i) = fun x => ∏ i, Ψ i (P A n i x) := rfl
  rw [e]
  refine ⟨contDiff_prod fun i _ => ((Ψ i).smooth ⊤).comp (P A n i).contDiff, ?_⟩
  have hK : IsCompact (R A n '' Set.pi Set.univ fun i => tsupport (Ψ i)) :=
    (isCompact_univ_pi fun i => (h i).isCompact).image (R_cont A)
  refine HasCompactSupport.intro hK fun x hx => ?_
  by_contra h0
  apply hx
  refine ⟨fun i => P A n i x, fun i _ => subset_tsupport _ ?_, R_P A x⟩
  exact fun hz => h0 (Finset.prod_eq_zero (Finset.mem_univ i) hz)

end GeneralLinearForms.Proofs₂.ModelEntriesAtPlace
