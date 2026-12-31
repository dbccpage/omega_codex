import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.LatticeSumIntegrable
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.LatticeSumBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeAction
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

theorem s2N_of_cnt_of_detAct_of_absN (hC : Cnt) (hDA : DetAct) (hAb : AbsoluteConvergenceImplication) : S2N := by
  have hD := dens_of hDA
  have hG := grpN_holds
  have hU := unfoldingIntegralSplit_of' kerCont
  have hA := adelicDetProperties_holds
  have hM := det_modulus_invariant_of_adelicDetProperties hA
  intro _ hQ hQL K _ _ N X D η' η hFD hη' hη φ hφ
  obtain ⟨r, hr⟩ := hAb hC hD hM hA hQL K N X D η' η hFD hη' hη φ hφ
  refine ⟨r, fun s hs => ?_⟩
  have hint := hr s hs
  have heq := hU hC hD hM hA hQ hQL K N X D η' η hFD hη' hη φ hφ s hint
  have hcnt := hC K N X
  have hsurj : Function.Surjective (fun q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => DoubleCoset.mk X.U X.U q.out) := by
    intro c
    refine ⟨(QuotientGroup.mk c.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U), ?_⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U c.out
    show DoubleCoset.mk X.U X.U (QuotientGroup.mk c.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out = c
    rw [hu]
    have h1 : DoubleCoset.mk X.U X.U (c.out * (u : FiniteAdelicGeneralLinear₂ K N)) = DoubleCoset.mk X.U X.U c.out := by
      rw [CompatibilityTheory.DoubleCoset.eq]
      exact ⟨1, X.U.one_mem, (u : FiniteAdelicGeneralLinear₂ K N)⁻¹, X.U.inv_mem u.2, by group⟩
    rw [h1]
    exact CompatibilityTheory.DoubleCoset.out_eq' _ _ c
  have hcQ : Countable (DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) X.U) := hsurj.countable
  have hms : MeasurableSingletonClass (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hmeas : ∀ c, MeasurableSet (B X c) := by
    intro c
    have hp : Measurable (fun w : X.Z × X.Z => (w.1.2, w.2.2)) :=
      (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
    exact hp (Set.to_countable {p : (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) × (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) |
      DoubleCoset.mk X.U X.U (p.1.out⁻¹ * p.2.out) = c}).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint (B X)) := by
    intro c c' hcc'
    show Disjoint (B X c) (B X c')
    rw [Set.disjoint_left]
    intro w h1 h2
    exact hcc' (h1.symm.trans h2)
  have hun : (⋃ c, B X c) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨_, rfl⟩
  have hs := hasSum_integral_iUnion hmeas hdisj (by rw [hun]; exact hint.integrableOn)
  rw [hun, Measure.restrict_univ, ← heq] at hs
  have hfun : (fun n => ∫ x in B X n, f X D φ η' η s x ∂X.μ.prod X.μ) =
      fun c => (Setup.adet c.out : ℂ) ^ s * X.KernelIntegral₂ D η' (X.conv φ c η) s :=
    funext fun c => hG hC hA K N X D η' η hFD hη' hη φ hφ s hint c
  rw [hfun] at hs
  exact hs
theorem cnt : Cnt := fun _ _ _ _ X => ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X

theorem detAct : DetAct := by
  intro K _ _ N X g
  have h := ArtinGaloisProofs.z6quo.det_coneActionLinear X g
  rw [show actLin X g = ArtinGaloisProofs.z6quo.coneActionLinear₂ X g from rfl, h, ArtinGaloisProofs.z6quo.cc]
  push_cast
  rfl

theorem s2N_of_latP (hP : LatticeSumPointwiseBound) : S2N := fun hS0 hQ hQL =>
  s2N_of_cnt_of_detAct_of_absN cnt detAct (fun hC hD hM hA hQL' => abs_of hC hD hM hA hQL' kerCont
    (absT_of_split hC kerCont hD hM hA hQL' (left_density_of_det_act detAct) (lattice_sum_integrable_of_pointwise_bound hC hP))) hS0 hQ hQL
end ArtinGaloisProofs.ThetaIntegralUnfolding

theorem ArtinGalois.Z.s2N_holds : ArtinGalois.Z.S2N := ArtinGaloisProofs.ThetaIntegralUnfolding.s2N_of_latP ArtinGaloisProofs.ThetaIntegralUnfolding.latticeSumPointwiseBound_holds
