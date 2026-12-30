import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TowerLiftsInductions

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.FieldFamilyAllFields
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.FieldsTogether GeneralLinearForms.WeakTransferTowers GeneralLinearForms.FieldFamilies

lemma mem_ind (hfs : RecurrencesAndSeparation.St_fs) {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    (b : Sys K) (w : Pl K) (y : ℂ)
    (hy : y ∈ (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)))) :
    y ∈ WhittakerExponentBound.ind K b (w.under (𝓞 k)) := by
  unfold WhittakerExponentBound.ind
  rw [finsum_mem_eq_finite_toFinset_sum _ (hfs k K (w.under (𝓞 k))).1]
  exact Multiset.mem_sum.2 ⟨w, by simp, hy⟩

lemma temp (hup : NumberFieldPlaces.St_up) (hsU : SatakeUniqueness.SatakeParametersUnique₂) (hs0 : SolubleTowerLemmas.CommonBadPlaceSetExists) (hfs : RecurrencesAndSeparation.St_fs) (hyi : ProductsFromTransfers.CuspidalInductionHasNoShift) (htwo : St_two)
    (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (hst : StF k K)
    (hQ : ∀ f : Form k, Eigen f → f.IsTemperedAtAlmostAllPlaces) (f : Form K) (hf : Eigen f) : f.IsTemperedAtAlmostAllPlaces := by
  obtain ⟨S₀, -, -, hb⟩ := hs0 K Unit (fun _ => f) ∅ (fun _ => hf)
  obtain ⟨b, hb⟩ := hb ()
  obtain ⟨N, S, S', hS, hS', -, hsub, hov⟩ := htwo k K ∅ S₀
  have hb' : Par f S' b := fun w hw => hb w (fun h => hw (hsub h))
  obtain ⟨m, hm, hind⟩ := hyi k K S S' b (hst N S S' hS hS') hov ⟨f, hb'⟩
  have h1 : ∀ c ∈ m.toFinset, ∀ᶠ v in cofinite, v ∉ S → ∀ z ∈ c v, ‖z‖ = 1 := by
    intro c hc
    obtain ⟨g, hg⟩ := hm c (Multiset.mem_toFinset.1 hc)
    have hE : Eigen g := (Finset.eventually_cofinite_notMem S).mono fun v hv => ⟨_, hg v hv⟩
    refine (hQ g hE).mono ?_
    rintro v ⟨a, ha, ha1⟩ hv
    rw [hsU k g v _ _ (hg v hv) ha]
    exact ha1
  have h2 := ((Filter.eventually_all_finset m.toFinset).2 h1).and (Finset.eventually_cofinite_notMem S)
  have hfin := Filter.eventually_cofinite.1 h2
  obtain ⟨S'', hS''⟩ := (hup k K).1 hfin.toFinset
  refine (Finset.eventually_cofinite_notMem S'').mono fun w hw => ?_
  have hw' : w.under (𝓞 k) ∉ hfin.toFinset := fun h => hw ((hS'' w).2 h)
  rw [Set.Finite.mem_toFinset] at hw'
  simp only [Set.mem_setOf_eq, not_not] at hw'
  obtain ⟨hall, hvS⟩ := hw'
  refine ⟨b w, hb' w (fun h => hvS ((hov w).1 h)), fun z hz => ?_⟩
  have hpos := ((hup k K).2.2 w).1
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z hpos
  have hy1 : y ∈ WhittakerExponentBound.ind K b (w.under (𝓞 k)) :=
    mem_ind hfs b w y (Multiset.mem_bind.2 ⟨z, hz, (Polynomial.mem_nthRoots hpos).2 hy⟩)
  rw [hind _ hvS] at hy1
  obtain ⟨c, hc, hyc⟩ := Multiset.mem_bind.1 hy1
  have := hall c (Multiset.mem_toFinset.2 hc) hvS y hyc
  rw [← hy, norm_pow, this, one_pow]

theorem main : NumberFieldPlaces.St_up → SatakeUniqueness.SatakeParametersUnique₂ → SolubleTowerLemmas.CommonBadPlaceSetExists → RecurrencesAndSeparation.St_fs → ProductsFromTransfers.CuspidalInductionHasNoShift → ProductsFromTransfers.RiemannHypothesisPassesUp → St_two → St_abv → St_QAll := by
  intro hup hsU hs0 hfs hyi hyrh htwo habv C hC K _ _ hK
  obtain ⟨-, hR, hst⟩ := habv C hC K hK
  exact ⟨hR, hst, hyrh ℚ K hst, fun hQ f hf => temp hup hsU hs0 hfs hyi htwo ℚ K hst hQ f hf⟩

end GeneralLinearForms.Proofs₂.FieldFamilyAllFields
