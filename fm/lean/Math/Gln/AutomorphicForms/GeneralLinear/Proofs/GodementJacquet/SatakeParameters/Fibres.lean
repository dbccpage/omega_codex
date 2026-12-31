import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SatakeParameterFibres
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet

theorem main : GeneralLinearForms.NumberFieldPlaces.St_up → GeneralLinearForms.GodementJacquet.St_fib := by
  intro hup k K _ _ _ _ _ v
  obtain ⟨T, hT⟩ := (hup k K).1 {v}
  have hTv : ∀ w, w ∈ T ↔ w.under (𝓞 k) = v := fun w => by rw [hT w, Finset.mem_singleton]
  refine ⟨T, hTv, ?_, fun w _ => Ideal.ramificationIdx_pos _ _, fun c => ?_⟩
  · have hpS : Ideal.map (algebraMap (𝓞 k) (𝓞 K)) v.asIdeal ≠ ⊥ := by
      intro h
      apply v.ne_bot
      have := Ideal.le_comap_map (f := algebraMap (𝓞 k) (𝓞 K)) (I := v.asIdeal)
      rw [h, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 K))] at this
      exact le_bot_iff.mp this
    have hlo : ∀ w ∈ T, w.asIdeal.LiesOver v.asIdeal := fun w hw => ⟨by rw [← (hTv w).mp hw]; rfl⟩
    have h1 : ∑ w ∈ T, w.asIdeal.ramificationIdx (𝓞 k) * w.asIdeal.inertiaDeg (𝓞 k) =
        ∑ w ∈ T, (v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal) := by
      apply Finset.sum_congr rfl
      intro w hw
      have := hlo w hw
      rw [Ideal.ramificationIdx'_eq_ramificationIdx' v.asIdeal w.asIdeal hpS,
        Ideal.inertiaDeg'_eq_inertiaDeg v.asIdeal w.asIdeal]
    have himg : T.image (fun w : Pl K => w.asIdeal) = IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K) := by
      ext P
      rw [← Finset.mem_coe (s := IsDedekindDomain.primesOverFinset _ _),
        IsDedekindDomain.coe_primesOverFinset v.ne_bot, Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.isPrime, hlo w hw⟩
      · rintro ⟨hP, hPl⟩
        refine ⟨⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, (hTv _).mpr ?_, rfl⟩
        ext1
        rw [HeightOneSpectrum.under_asIdeal]
        exact (Ideal.over_def P v.asIdeal).symm
    rw [h1, ← Finset.sum_image (f := fun P => v.asIdeal.ramificationIdx' P * v.asIdeal.inertiaDeg' P)
      (fun x _ y _ h => HeightOneSpectrum.ext h), himg]
    exact Ideal.sum_ramification_inertia (𝓞 K) k K v.ne_bot
  · have hset : {w : Pl K | w.under (𝓞 k) = v} = ↑T := by
      ext w
      simp [hTv]
    show (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 k) = v}, (c w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)))) = _
    rw [hset, finsum_mem_coe_finset]

end GeneralLinearForms.GodementJacquet.SatakeParameterFibres
