import Gln.AutomorphicForms.GeneralLinear.LiftsWithoutProducts.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Transfers.SatakeSystem
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakLiftsWithoutProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ExactTransfers GeneralLinearForms.Proofs₂.ExactTransfers_c16_a

theorem e1 (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] (N : ℕ) (S : Finset (Pl M)) (hS : FieldsBelow.OvN N S) (u : Pl M) (hu : u ∉ S) :
    u.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  obtain ⟨hN, hd, hm⟩ := hS
  haveI := u.isPrime
  have hne : u.asIdeal.under ℤ ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot u.ne_bot
  have hpr : (u.asIdeal.under ℤ).IsPrime := inferInstance
  obtain ⟨p, hp⟩ : ∃ p : ℤ, u.asIdeal.under ℤ = Ideal.span {p} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hp)
  have hpp : Prime p := (Ideal.span_singleton_prime hp0).1 (hp ▸ hpr)
  have hpu : ((p : ℤ) : 𝓞 M) ∈ u.asIdeal := by
    have : p ∈ u.asIdeal.under ℤ := by rw [hp]; exact Ideal.mem_span_singleton_self p
    simpa [Ideal.mem_comap] using this
  have hnd : ¬ p ∣ discr M := by
    intro h
    apply hu
    rw [hm]
    have h2 : p ∣ (N : ℤ) := (h.trans (Dvd.intro_left _ rfl)).trans hd
    obtain ⟨c, hc⟩ := h2
    have : (N : 𝓞 M) = ((p : ℤ) : 𝓞 M) * ((c : ℤ) : 𝓞 M) := by
      rw [← Int.cast_mul, ← hc]; simp
    rw [this]
    exact Ideal.mul_mem_right _ _ hpu
  have hun : Algebra.IsUnramifiedAt ℤ u.asIdeal :=
    (NumberField.not_dvd_discr_iff_forall_mem M (𝓞 M) hpp).1 hnd u.asIdeal inferInstance hpu
  haveI : Algebra.IsUnramifiedAt (𝓞 F) u.asIdeal := Algebra.IsUnramifiedAt.of_restrictScalars ℤ u.asIdeal
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

theorem main : AdelicAnalysis.AdelesLocallyCompact → NumberFieldPlaces.St_up → RecurrencesAndSeparation.St_fs → RecurrencesAndSeparation.PlacesOverLevelProperties → WhittakerRays.St_sph → WhittakerRays.St_half → RankinSelbergIntegrals.St_herm → SphericalZetaIntegral.UnramifiedEigenformOrderedSatake → ExactTransfers.St_rep → ExactTransfers.St_fin → ExactTransfers.WeakTransfersAreExact → LiftsWithoutProducts.St_c6G → LiftsWithoutProducts.WeakLiftInductionConsequencesHold := by
  intro adl up fs ov sph half herm sphX rep fin c16 c6G k K _ _ _ _ _ hi hw
  have := adl k
  have h6 : C6F k K := fun f => by
    obtain ⟨g, gn, gE, gS, -⟩ := rep k f
    have und : Tendsto (fun w : Pl K => w.under (𝓞 k)) cofinite cofinite := Tendsto.cofinite_of_finite_preimage_singleton fun v => (fs k K v).1
    obtain ⟨γ, hγ⟩ := sys g gE
    obtain ⟨D, hD⟩ := hw g gE
    have h1 : ∀ᶠ w : Pl K in cofinite, Sat (w.under (𝓞 k)) g.φ (γ (w.under (𝓞 k))) ∧ D.HasIsobaricSatakeParameters w (SatakeSystemBackground.res K γ w) := by
      filter_upwards [hD, und.eventually hγ] with w h h' using ⟨h', h _ h'⟩
    obtain ⟨dU, dR, dF⟩ := c6G k K g D hi gE (h1.mono fun w h => ⟨_, h.1, h.2⟩)
    obtain ⟨S, sR, sU, sS, -⟩ := fin K D (SatakeSystemBackground.res K γ) dU (h1.mono fun w h => h.2)
    refine ⟨S, by rw [sR, dR, gn], sU, fun w a h => ?_⟩
    obtain ⟨α, hα, rfl⟩ := sphX k _ g a gE (gS _ _ h)
    refine sS w _ (dF w α hα) fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [ht_pow up w y]
    exact hts adl sph half herm _ g gE _ (gS _ _ h) y hy
  refine ⟨h6, fun N S S' hS hS' => ?_⟩
  have hO := ov.2.2.1 k K N S S' hS hS'
  refine ⟨fun f a ha => ?_, fun f b hb => ?_⟩
  · obtain ⟨Y, -, -, hY⟩ := h6 f
    exact ⟨Y, fun w hw' => hY w _ (ha _ fun h => hw' ((hO w).2 h))⟩
  · obtain ⟨Y, -, -, hY, -⟩ := (c16 k K hi).1 f
    refine ⟨Y, fun v hv => hY v b fun w hw' => ?_⟩
    have h : w ∉ S' := fun h => hv (hw' ▸ (hO w).1 h)
    exact ⟨e1 k K N S' hS' w h, hb w h⟩

end GeneralLinearForms.Proofs₂.WeakLiftsWithoutProducts
