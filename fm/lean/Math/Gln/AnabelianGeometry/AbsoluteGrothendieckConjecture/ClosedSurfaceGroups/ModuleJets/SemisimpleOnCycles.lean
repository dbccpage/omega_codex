import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.SenOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.FoxDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.StableSubspaceBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointMapFoxDerivatives

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.GaussFieldAbelConverse AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem comp_mem_WS_of_subgroup_equivariant {X Z : Type} (a : padicInertiaSubgroup p → X → X) (a' : padicInertiaSubgroup p → Z → Z) {H H' : Subgroup (padicInertiaSubgroup p)}
    (hH : H' ≤ H) (Γ : X → Z) (hΓ : ∀ σ ∈ H', ∀ x, Γ (a σ x) = a' σ (Γ x)) {φ : Z → ℂ_[p]}
    (hφ : φ ∈ WeightFunctionSpan p a' H Set.univ) : (fun x => φ (Γ x)) ∈ WeightFunctionSpan p a H' Set.univ := by
  have h := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] Γ) hφ
  rw [WeightFunctionSpan, Submodule.map_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨f, ⟨k, -, hk⟩, rfl⟩
  exact Submodule.subset_span ⟨k, trivial, fun σ hσ y => by
    show f (Γ (a σ y)) = _
    rw [hΓ σ hσ]; exact hk σ (hH hσ) _⟩

theorem semisimple_on_cycles (p2 : p ≠ 2) {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)}
    {ρ : H0 →* MulAut F} {V : Subgroup F} {R k : ℕ} {b : Fin R → V} (hb : IsFreeProPBasis p V R b) {act : OpenInertiaAction p k}
    {ab : F → Fin k → ℤ_[p]} (hP : Pair p ρ V act ab) {D : F → Fin R → padicIntMvPowerSeries p k}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p k)}
    (hF : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) {j : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (hHG : H ≤ act.G)
    (hZ : ∀ (r : Fin R) (I : Fin k →₀ ℕ), multiIndexTotalDegree I < j →
      (fun m : {m : Fin R → padicIntMvPowerSeries p k // dZ p (fun r => ab (b r)) m = 0} =>
        zc p (MvPowerSeries.coeff I (m.1 r))) ∈ WeightFunctionSpan p (acZ p act U fun r => ab (b r)) H Set.univ)
    {T : Module.End ℂ_[p] (F → ℂ_[p])} (hT : IsSen p (ac p ρ) T) (E : Submodule ℂ_[p] (F → ℂ_[p]))
    [FiniteDimensional ℂ_[p] E] (hFn : ∀ f ∈ E, f ∈ Fn p (ac p ρ))
    (hst : ∀ σ ∈ H, ∀ f ∈ E, (fun y => σ⁻¹ • f (ac p ρ σ y)) ∈ E)
    (hrep : ∀ f ∈ E, ∃ ψ : Fin R → padicIntMvPowerSeries p k → ℂ_[p], (∀ r, ψ r ∈ lowOrderCoeffSpan p k j) ∧ ∀ v : V, f v = ∑ r, ψ r (D v r))
    {f : F → ℂ_[p]} (hf : f ∈ E) {μ : ℂ_[p]} (hg : f ∈ T.maxGenEigenspace μ) (s t : V) (hst0 : ab s = ab t) :
    (T f - μ • f) s = (T f - μ • f) t := by
  classical
  let X := {q : V × V // ab q.1 = ab q.2}
  have hK : ∀ σ (h : σ ∈ H) (v : V), ρ ⟨σ, hP.1 (hHG h)⟩ v ∈ V := fun σ h v => (hP.2.1 _ (hHG h) v).2 v.2
  let a' : padicInertiaSubgroup p → X → X := fun σ q => if h : σ ∈ H then
    ⟨(⟨_, hK σ h q.1.1⟩, ⟨_, hK σ h q.1.2⟩), funext fun i => Subtype.ext (by
      have e1 := hP.2.2.2.2 ⟨σ, hP.1 (hHG h)⟩ (hHG h) _ q.1.1.2 i
      have e2 := hP.2.2.2.2 ⟨σ, hP.1 (hHG h)⟩ (hHG h) _ q.1.2.2 i
      rw [q.2] at e1
      exact e1.trans e2.symm)⟩ else q
  let ι1 : X → F := fun q => q.1.1
  let ι2 : X → F := fun q => q.1.2
  have h1 : ∀ σ ∈ H, ∀ q, ι1 (a' σ q) = ac p ρ σ (ι1 q) := fun σ h q => by
    simp only [ι1, a', ac, dif_pos h, dif_pos (hP.1 (hHG h))]
  have h2 : ∀ σ ∈ H, ∀ q, ι2 (a' σ q) = ac p ρ σ (ι2 q) := fun σ h q => by
    simp only [ι2, a', ac, dif_pos h, dif_pos (hP.1 (hHG h))]
  have hd := AbsoluteGrothendieck.W71.Ch.dZ_foxDerivative_eq_th_sub_one hb hP.2.2.1 hF.1 hF.2.1 hF.2.2.2.1
  let Γ : X → {m : Fin R → padicIntMvPowerSeries p k // dZ p (fun r => ab (b r)) m = 0} := fun q =>
    ⟨D q.1.1 - D q.1.2, by
      have e := hd q.1.1
      rw [q.2, ← hd q.1.2, ← sub_eq_zero] at e
      simpa only [dZ, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] using e⟩
  have hΓ : ∀ σ ∈ H, ∀ q, Γ (a' σ q) = acZ p act U (fun r => ab (b r)) σ (Γ q) := fun σ h q => by
    have e : auxiliaryActionDatum p act U σ (Γ q).1 = (Γ (a' σ q)).1 := by
      have e1 := hF.2.2.2.2 ⟨σ, hP.1 (hHG h)⟩ (hHG h) _ q.1.1.2
      have e2 := hF.2.2.2.2 ⟨σ, hP.1 (hHG h)⟩ (hHG h) _ q.1.2.2
      have e3 := OpenGroupFoxCalculus.omv_add act U σ (D q.1.1 - D q.1.2) (D q.1.2)
      rw [sub_add_cancel] at e3
      simp only [Γ, a', dif_pos h]
      exact (eq_sub_of_add_eq e3.symm).trans (congrArg₂ _ e1.symm e2.symm)
    rw [acZ, dif_pos (e ▸ (Γ (a' σ q)).2)]
    exact Subtype.ext e.symm
  let δ : (F → ℂ_[p]) →ₗ[ℂ_[p]] (X → ℂ_[p]) := LinearMap.funLeft _ _ ι1 - LinearMap.funLeft _ _ ι2
  obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main p p2 X a'
  obtain ⟨A, hA⟩ := (Top.senFunctions_innerNilpotentAlgebraStep_holds p p2 X a' T' hT').1
  have hn1 := FiniteFunctionAlgebra.senOperatorEquivariance_holds p p2 F X _ a' T T' ι1 H hHo h1 hT hT'
  have hn2 := FiniteFunctionAlgebra.senOperatorEquivariance_holds p p2 F X _ a' T T' ι2 H hHo h2 hT hT'
  obtain ⟨m, g, w, hw, -, hsp⟩ := WeightLinearAlgebra.stableSubspaceWeightBasis_holds p X a' H Set.univ (E.map δ) inferInstance (by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨ψ, hψ, he⟩ := hrep f hf
    have e : δ f = ∑ r, fun q => ψ r ((Γ q).1 r) := funext fun q => by
      show f q.1.1 - f q.1.2 = _
      rw [he, he, ← Finset.sum_sub_distrib, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => sub_eq_of_eq_add ?_
      rw [← coeffFunctional_map_add (hψ r)]
      simp [Γ]
    refine e ▸ Submodule.sum_mem _ fun r _ => comp_mem_WS_of_subgroup_equivariant a' _ le_rfl Γ hΓ (φ := fun m => ψ r (m.1 r)) ?_
    have h3 := hψ r
    generalize ψ r = φ at h3
    induction h3 using Submodule.span_induction with
    | mem _ h => obtain ⟨I, hI, rfl⟩ := h; exact hZ r I hI
    | zero => exact zero_mem _
    | add f g _ _ hf hg => exact add_mem hf hg
    | smul c f _ hf => exact Submodule.smul_mem _ c hf) (by
    rintro σ h _ ⟨f, hf, rfl⟩
    refine ⟨_, hst σ h f hf, funext fun q => ?_⟩
    show σ⁻¹ • f (ac p ρ σ (ι1 q)) - σ⁻¹ • f (ac p ρ σ (ι2 q)) = σ⁻¹ • (f (ι1 (a' σ q)) - f (ι2 (a' σ q)))
    rw [h1 σ h, h2 σ h]
    exact (map_sub (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ⁻¹) _ _).symm)
  have h3 : δ f ∈ ⨆ ν, T'.eigenspace ν := by
    refine (Submodule.span_le.2 ?_ : Submodule.span ℂ_[p] (Set.range g) ≤ _) (hsp.ge ⟨f, hf, rfl⟩)
    rintro _ ⟨i, rfl⟩
    obtain ⟨f', hf', e⟩ := hsp.le (Submodule.subset_span ⟨i, rfl⟩)
    exact Submodule.mem_iSup_of_mem (w i : ℂ_[p]) (Module.End.mem_eigenspace_iff.2
      (Top.weightVectorIsEigenvector_holds p p2 X a' T' hT' _ (e ▸ hA.le (A.sub_mem (hA.ge (hn1 f' (hFn f' hf')).1)
        (hA.ge (hn2 f' (hFn f' hf')).1))) H _ hHo (hw i).2))
  have h4 := eigenvector_of_genEigenvector_mem_iSup_eigenspace T' μ (δ f) (Submodule.sub_mem _ (comp_mem_maxGenEigenspace p2 hT hT' ι1 hHo h1 (hFn f hf) hg)
    (comp_mem_maxGenEigenspace p2 hT hT' ι2 hHo h2 (hFn f hf) hg)) h3
  rw [show δ f = f ∘ ι1 - f ∘ ι2 from rfl, map_sub, (hn1 f (hFn f hf)).2, (hn2 f (hFn f hf)).2] at h4
  have h5 := congrFun h4 ⟨(s, t), hst0⟩
  simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, ι1, ι2, smul_eq_mul] at h5 ⊢
  linear_combination h5

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
