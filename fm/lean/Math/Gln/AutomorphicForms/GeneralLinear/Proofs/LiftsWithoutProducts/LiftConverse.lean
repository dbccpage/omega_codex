import Gln.AutomorphicForms.GeneralLinear.Proofs.LiftsWithoutProducts.LiftData
import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Transfers.Part02

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.LiftsWithoutProducts_c6G
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.SolubleTowerLemmas GeneralLinearForms.Proofs₂.SolubleTowerFiniteSupport

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → AdelicAnalysis.AdelesLocallyCompact → GodementJacquet.St_fib → ArchimedeanParameters.WeakLiftUnitary → ArchimedeanParameters.TwistedFormSatakeParameters → SphericalZetaIntegral.UnramifiedEigenformOrderedSatake → ComplexPlaces.UnramifiedCharactersIndependent → ComplexPlaces.TwistsSeparatePlaces → ComplexPlaces.SignedRootCountBalance → WhittakerRays.St_o0 → WhittakerRays.St_o3 → WhittakerRays.St_o4 → WhittakerRays.St_mul → WeakTransferTowers.St_rk → SolubleTowerLemmas.WeakInductionPoleOrderSum → SatakeUniqueness.SatakeParametersUnique₂ → ArchimedeanConverse.InducedParameterProjectionFormula → ExactTransfers.WeakInductionLocalParameters → LiftsWithoutProducts.PoleOrderSumOfProducts → LiftsWithoutProducts.St_c6G := by
  intro q1 up adl fib lun twF sph hkG sepF bal o0 o3 o4 mul rk indT sat qP c1F mulS k K _ _ _ _ _ f D hi hf hW
  have lfD := LiftsWithoutProducts_c6G_b.lfD q1 twF lun sph o0 o3 mul indT up sat qP c1F mulS
  have hI := ExactTransfers_c6F.hasInduction_of_weakInduction₂ hi
  refine ⟨lun k K f D hf hW, rk k K f D hW, fun w α hE => ?_⟩
  haveI := adl k
  haveI := adl K
  obtain ⟨V, hV, -⟩ := fib k K (w.under (𝓞 k))
  have hfd : ∀ x : Pl K, 0 < x.asIdeal.inertiaDeg (𝓞 k) := fun x => ((up k K).2.2 x).1
  obtain ⟨κ, ⟨hκ1, hκ2⟩, hμ⟩ := hkG K V (fun x => x.asIdeal.inertiaDeg (𝓞 k)) (fun x _ => hfd x)
  have hκ0 : ∀ x, κ x ≠ 0 := fun x h => by have := hκ1 x; rw [h] at this; simp at this
  have hg : ∀ j, Eigen (D.f j) := by
    intro j
    refine hW.mono ?_
    rintro u ⟨a, -, b, hb, -⟩
    exact ⟨b j, hb j⟩
  choose o ho using fun (j : Fin D.r) (x : Pl K) => o0 K x (D.f j) (hg j)
  have hq : ∀ x : Pl K, (2 : ℝ) ≤ q x := (q1 K).1
  have hq0 : ∀ x : Pl K, ((q x : ℝ) : ℂ) ≠ 0 := fun x => by
    have := hq x; exact_mod_cast (by linarith : q x ≠ 0)
  have key := sepF (Pl K) V (fun x => x.asIdeal.inertiaDeg (𝓞 k)) κ
    (fun x => fun y : ℂ => ∑ j, o j x y - (((α.map (· ^ x.asIdeal.inertiaDeg (𝓞 k))).count y : ℤ) - (α.map (· ^ x.asIdeal.inertiaDeg (𝓞 k))).count (y / q x)))
    Set.univ Set.infinite_univ
    (fun x _ => ⟨hfd x, hκ0 x, by
      choose l p _ _ _ _ hl using fun j => o4 K x (D.f j) (o j x) (ho j x) (hg j)
      exact finite_support_count_sub D.r l _ p _ (hq0 x) (fun j => o j x) hl⟩)
    hκ2
    (fun N _ z hz => by
      obtain ⟨μ, hμN⟩ := hμ N
      exact lfD k K (w.under (𝓞 k)) V f α D μ (fun x => κ x ^ N) o hV hI hE hW
        (fun x => ⟨pow_ne_zero _ (hκ0 x), hμN x⟩) (fun j x _ => ho j x) z hz)
    w ((hV w).2 rfl)
  choose l p h1 h2 h3 h4 h5 using fun j => o4 K w (D.f j) (o j w) (ho j w) (hg j)
  have hα0 : (0 : ℂ) ∉ α.map (· ^ w.asIdeal.inertiaDeg (𝓞 k)) := by
    intro h
    obtain ⟨a, ha, ha0⟩ := List.mem_map.1 h
    rw [eq_zero_of_pow_eq_zero ha0] at ha
    exact hE.2.1 ha
  obtain ⟨ha, hb⟩ := WeakTransferMultisetCounting.pure bal D.r (q w) (by linarith [hq w]) (fun j => (D.f j).n) l p
    (α.map (· ^ w.asIdeal.inertiaDeg (𝓞 k))) (fun j => o j w)
    (fun j => ⟨h1 j, h2 j, h3 j⟩) hα0 (by rw [List.length_map, hE.1]; exact (rk k K f D hW).symm) h5
    (fun z hz => by
      have := key z hz
      simp only at this
      linarith)
  exact ⟨l, fun j => h4 j (ha j), by rw [hb]; rfl⟩

end GeneralLinearForms.Proofs₂.LiftsWithoutProducts_c6G
