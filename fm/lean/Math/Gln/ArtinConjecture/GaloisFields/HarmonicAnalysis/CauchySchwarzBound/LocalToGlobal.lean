import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CauchySchwarzBound.MeanConvergence
set_option autoImplicit false
set_option linter.style.haveILetI false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments ArtinGaloisProofs.hCS

theorem ArtinGalois.GaussianLocalMoments.cSofLoc_holds : ArtinGalois.GaussianLocalMoments.CSofLoc := by
  unfold ArtinGalois.GaussianLocalMoments.CSofLoc
  intro B W c hA hp hL
  obtain ⟨I, e, s, hbm, horth, hsp, hK⟩ := hL
  obtain ⟨Sq, hSq⟩ := sum_q_rpow_neg_two_bounded hA
  unfold ArtinGalois.GaussianLocalMoments.GaussianMomentBallBound
  intro M
  obtain ⟨K, hKM⟩ := hK M
  refine ⟨Real.exp (|K| * Sq / 2), fun i => ?_⟩
  intro ball l hl f hf a ha x hx hs
  have ha' : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2) := ha
  set Vs₀ := (finV hA l).toFinset with hVs₀
  obtain ⟨F₀, hF₀, rfl⟩ := exists_mem_span_of_bounded_length W (q_two hA) e s hsp i l Vs₀
    (fun v hv => by simp only [hVs₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hv) f hf
  haveI : ∀ v : Vs₀, IsProbabilityMeasure (W.hμ v.1) := fun v => hp v.1
  have hon : IsLocalOrthonormalSystem (fun v : Vs₀ => W.hμ v.1) (fun v : Vs₀ => e i v.1) :=
    ⟨fun v k => hbm i v.1 k, fun v k k' => horth i v.1 k k'⟩
  have hF₀bm : BoundedMeasurable F₀ := by
    obtain ⟨α, -, hαF⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hF₀
    have e1 : F₀ = fun y => ∑ k ∈ α.support, α k * E (fun v : Vs₀ => e i v.1) k y := by
      rw [← hαF, Finsupp.linearCombination_apply, Finsupp.sum]
      funext y; simp [Finset.sum_apply]
    rw [e1]; exact BoundedMeasurable.sum _ fun k _ => (BoundedMeasurable.const (α k)).mul (boundedMeasurable_product_system _ hon k)
  have hT := (Phi_tendsto W hA hp c M a ha' i Vs₀ F₀ hF₀bm).mul
    (tprod_tendsto W hA hp c M K (fun i v a ha => (hKM i v a ha).1) a ha' i Vs₀)
  have hT' := hT.congr (fun t => (meanTr_fact W hA hp i a Vs₀ F₀ hF₀bm t).symm)
  unfold TowerWithFamilies.placewiseMean
  rw [hT'.limUnder_eq]
  refine le_of_tendsto' hT'.norm fun t => ?_
  exact meanTr_le W hA hp c e s hbm horth hsp M K (fun i v a ha => (hKM i v a ha).2) Sq hSq i l hl _ hf a ha' x hx hs t
