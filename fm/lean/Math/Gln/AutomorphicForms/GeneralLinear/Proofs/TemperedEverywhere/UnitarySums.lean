import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.Conclusions
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedUnitarySums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem eventually_norm_eq_one_of_temperedAE {k : Type} [Field k] [NumberField k] (sU : SatakeUniqueness.SatakeParametersUnique₂) (Y : RealIsobaricSum k) (hU : Y.Unitary) (h : ∀ i, (Y.f i).IsTemperedAtAlmostAllPlaces) :
    ∀ᶠ v in cofinite, ∀ a, Y.HasIsobaricSatakeParameters v a → ∀ z ∈ a, ‖z‖ = 1 := by
  filter_upwards [eventually_all.2 h] with v hv a ⟨b, hb, e⟩ z hz
  rw [e] at hz
  obtain ⟨i, -, hz⟩ := Multiset.mem_sum.1 hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨c, hc, h1⟩ := hv i
  rw [hU i, neg_zero, Real.rpow_zero, ofReal_one, mul_one]
  exact h1 y (sU k _ v _ _ (hb i) hc ▸ hy)

theorem eig {k : Type} [Field k] [NumberField k] (Y : RealIsobaricSum k) (h : ∀ᶠ v in cofinite, ∃ a, Y.HasIsobaricSatakeParameters v a) (i : Fin Y.r) : Eigen (Y.f i) :=
  h.mono fun _ ⟨_, b, hb, _⟩ => ⟨b i, hb i⟩

theorem main : NumberFieldPlaces.St_up → SatakeUniqueness.SatakeParametersUnique₂ → RecurrencesAndSeparation.St_fs → GodementJacquet.WeakInductionHasNoShift → ArchimedeanParameters.WeakLiftUnitary → TemperedEverywhere.UnitModuliPassAlongExtensions := by
  intro hup sU fs ui lun k K _ _ _ _ _
  have und : Tendsto (fun w : Pl K => w.under (𝓞 k)) cofinite cofinite := Tendsto.cofinite_of_finite_preimage_singleton fun v => (fs k K v).1
  refine ⟨fun hi hf n f _ hE => ?_, fun hl hf n f _ hE => ?_⟩
  · obtain ⟨S, a, ha⟩ := TemperedEverywhere_ends.par f hE
    obtain ⟨Y, hY⟩ := hi f S a ha
    have hE' := eig Y (hY.mono fun v h => ⟨_, h⟩)
    have hb : ∀ v, ∃ b : Fin Y.r → Multiset ℂ, Y.HasIsobaricSatakeParameters v (GodementJacquet.ind k a v) → (∀ i, Sat v (Y.f i).φ (b i)) ∧ GodementJacquet.ind k a v = ∑ i, (b i).map fun z : ℂ => z * (q v ^ (-Y.x i) : ℝ) := fun v => by
      by_cases h : Y.HasIsobaricSatakeParameters v (GodementJacquet.ind k a v)
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
    choose b hb using hb
    have hYf : {v | ¬ Y.HasIsobaricSatakeParameters v (GodementJacquet.ind k a v)}.Finite := hY
    have h0 := ui k K f S a (Finset.univ.val.map fun i => (-Y.x i, Y.f i, fun v => b v i)) hYf.toFinset ha (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      exact fun v hv => (hb v (not_not.1 fun h => hv (hYf.mem_toFinset.2 h))).1 i) (hY.mono fun v hv => by
      rw [(hb v hv).2, shiftedSatakeUnion, Multiset.bind_map]; rfl)
    have hU : Y.Unitary := fun i => neg_eq_zero.1 (h0 _ (Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩))
    filter_upwards [und.eventually (hY.and (eventually_norm_eq_one_of_temperedAE sU Y hU fun i => hf _ _ rfl (hE' i))), S.eventually_cofinite_notMem] with w ⟨h1, h2⟩ hw
    refine ⟨_, ha w hw, fun z hz => ?_⟩
    have hp := ((hup k K).2.2 w).1
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z hp
    have : ‖y‖ = 1 := by
      refine h2 _ h1 y ?_
      show y ∈ GodementJacquet.ind k a _
      rw [GodementJacquet.ind, finsum_mem_eq_finite_toFinset_sum _ (fs k K _).1]
      exact Multiset.mem_sum.2 ⟨w, (fs k K _).1.mem_toFinset.2 rfl, Multiset.mem_bind.2 ⟨z, hz, (mem_nthRoots hp).2 hy⟩⟩
    rw [← hy, norm_pow, this, one_pow]
  · obtain ⟨Y, hY⟩ := hl f hE
    have h1 : ∀ᶠ w : Pl K in cofinite, ∃ a, Sat (w.under (𝓞 k)) f.φ a ∧ Y.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 k))) := by
      filter_upwards [hY, und.eventually hE] with w h ⟨a, ha⟩ using ⟨a, ha, h a ha⟩
    have hE' := eig Y (h1.mono fun v ⟨_, _, h⟩ => ⟨_, h⟩)
    have h2 := h1.and (eventually_norm_eq_one_of_temperedAE sU Y (lun k K f Y hE h1) fun i => hf _ _ rfl (hE' i))
    refine (Set.Finite.image (fun w : Pl K => w.under (𝓞 k)) h2).subset fun v hv => ?_
    obtain ⟨w, rfl⟩ := (hup k K).2.1 v
    refine ⟨w, fun ⟨⟨a, ha, h3⟩, h4⟩ => hv ⟨a, ha, fun z hz => ?_⟩, rfl⟩
    have := h4 _ h3 _ (Multiset.mem_map_of_mem _ hz)
    rw [norm_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) ((hup k K).2.2 w).1.ne').1 this

end GeneralLinearForms.Proofs₂.TemperedUnitarySums
