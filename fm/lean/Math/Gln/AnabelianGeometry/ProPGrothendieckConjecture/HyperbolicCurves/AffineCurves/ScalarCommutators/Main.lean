import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.ScalarCommutators.KernelPreservation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.ScalarCommutators.NontrivialCocycles

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem badLayerStatement_of (hP : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues ∧ ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.FX ∧ ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.FreeLineConnected ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.F1 ∧ ProPGrothendieck.HyperbolicCurves.F3 ∧ ProPGrothendieck.HyperbolicCurves.FZ ∧ ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers)
    (_ri : ProPGrothendieck.HyperbolicCurves.RowsStatement) (we : ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (mk : ProPGrothendieck.HyperbolicCurves.MarkingStatement) (cw : ProPGrothendieck.HyperbolicCurves.KernelDimension) (dp : ProPGrothendieck.HyperbolicCurves.PointwiseDichotomy) (eg : ProPGrothendieck.HyperbolicCurves.DeepLayersGood) : ProPGrothendieck.HyperbolicCurves.BadLayerStatement := by
  obtain ⟨ec', wa, -, -, cn, -, sl, co, -, -, -, -, -, -, ga⟩ := hP
  intro p _ X hp Q _ _ _ _ _ _ A tg na cs
  obtain ⟨N1, mk⟩ := mk p X hp Q A tg na cs
  obtain ⟨N2, dp⟩ := dp p X hp Q A tg na cs
  obtain ⟨N3, eg⟩ := eg p X hp Q A tg na cs
  refine ⟨N1 ⊓ N2 ⊓ N3, fun O le r x ch r1 fr ky N cN nm sc n hn A₁ cm => ?_⟩
  obtain ⟨g, k, a, b, y, g3, gr, -, mc⟩ := mk O (fun _ h => (le h).1.1) r x ch r1 fr
  obtain ⟨S, fS, hS⟩ := id nm
  obtain ⟨δ, hδ, δ0, sn⟩ := (dp O (fun _ h => (le h).1.2) r x ch r1 fr ky (trivialOnHomsSubgroup₃ p ch ⊓ galoisInducedSubgroup A S) (fun _ h => h.1) ⟨S, fS, fun s hs κ h e he => ⟨1, O.one_mem, by
    have : κ ∈ galoisInducedSubgroup A S := ⟨s, hs, h⟩
    rw [map_one, one_mul]
    exact ⟨tv_conj₂ ch h.1 he.1, (galoisInducedSubgroup A S).mul_mem ((galoisInducedSubgroup A S).mul_mem this he.2) (inv_mem this)⟩⟩⟩).resolve_left fun h =>
      eg O (fun _ h => (le h).2) r x ch r1 fr ⟨S, fS, fun s hs κ a b => h κ ⟨b, s, hs, a⟩⟩
  refine ⟨δ, hδ, δ0, fun ζ tr ne => ?_⟩
  replace sn := sn ζ tr ne
  have H : scalarCommutatorHypotheses x ζ := by
    obtain ⟨-, -, z, hz, -⟩ := id fr
    refine ⟨ch, fun i => hz i ▸ (z i).2, sub_ne_zero.2 sn.1, fun w => ?_⟩
    obtain ⟨a, b, -, c⟩ := (ec' p Q O r x hp r1 fr).2.2.2.1 ζ.1 w ζ.2.1
    exact ⟨a, b, fun e z h => (c _ e z rfl h).2⟩
  have tΓ : ∀ e, IsTrivialOnHoms p O e → e ∈ characterStabilizer₇ ζ := fun e h => mem_characterStabilizer₂ H h.1 fun u hu => character_map_eq_of_tv ec' wa cn hp r1 fr ch h ζ hu
  obtain ⟨⟨c0, z0, b0, n0⟩, c1, z1, b1⟩ := exists_cocycles_form_zero_and_ne_zero cw hp A tg r1 fr H tr g3 gr mc
  obtain ⟨m, hm⟩ := tr
  obtain ⟨K1, hK1⟩ := exists_openNormal_trace_ne_zero H r1 fr.1
  obtain ⟨K2, hK2⟩ := d1_ker ⟨O, fr.1⟩ ζ.2.1 hm
  obtain ⟨-, -, ga, -⟩ := ga p X hp Q A tg
  obtain ⟨K', lK, cK⟩ := (ga (K1.toOpenSubgroup ⊓ K2.toOpenSubgroup)).2.1
  let K : OpenNormalSubgroup Q := ⟨K', ⟨fun u hu q => (cK _ (continuous_mulAut_conj q) u).2 hu⟩⟩
  have KO : ∀ u ∈ K', u ∈ O ∧ ζ.1 u = 1 := fun u hu => hK2 u (lK hu).2
  have cn' := cN n hn
  have nK : ∀ u ∈ K', n u ∈ K' := fun u => (cK n cn' u).2
  have C := (co p X hp _ _ _ Q _ A.mp K').2 1
  have zK : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair K'.toSubgroup 1 c := fun c z => d1_mono (fun u hu => (KO u hu).1) z fun u hu => (KO u hu).2.symm
  have e1 : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → A.bz 1 c = A.bz ζ.1 c := fun c z => (C c (zK c z)).1 _ _ (fun u hu => (KO u hu).2.symm) fun _ _ => rfl
  have nΓ : ∀ κ : MulAut Q, Continuous κ → (∀ u, u⁻¹ * κ u ∈ K') → κ ∈ characterStabilizer₇ ζ := fun κ c h => mem_characterStabilizer₂ H c fun u hu => by
    rw [← mul_inv_cancel_left u (κ u), (ζ.2.1.2.2.2 _ hu _ (KO _ (h u)).1).1, (KO _ (h u)).2, mul_one]
  have key := form_comp_eq_zero_iff co sl we hp A tg K cK (cocycleSubmodule ζ) zK cn' ?_ ⟨c0, z0, (e1 _ z0).trans b0, by_contra fun h => n0 (coboundary_of_vanishing_on_openNormal H K z0 fun u hu => by_contra fun e => h ⟨u, hu, e⟩)⟩
    ⟨c1, z1, e1 _ z1 ▸ b1⟩
  · obtain ⟨t, B, J, π, mp⟩ := A₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := cm
    unfold Cu.Fi
    refine congrArg (Submodule.span ℂ_[p]) (Set.ext fun w => ?_)
    have z := (H.ec w).1
    have e2 : A.bz 1 (ec O x ζ.1 w ∘ n) = A.bz (ζ.1 ∘ n) (ec O x ζ.1 w ∘ n) := (C _ (zc_comp_mulAut_of_mapsTo (zK _ z) cn' nK)).1 _ _ (fun u hu => (KO _ (nK u hu)).2.symm) fun _ _ => rfl
    have := key _ z
    rw [e1 _ z, e2] at this
    exact this.symm
  obtain ⟨S', fS', hS'⟩ := nearOne_inter (nearOne_inter (ga K').1 nm) (R' := fun s => s (X.c (X.ζ m)) = X.c (X.ζ m)) ⟨{_}, Set.finite_singleton _, fun s hs => mem_pointwiseFixer_iff_forall.1 hs _ rfl⟩
  refine ⟨S', fS', fun s hs => ?_⟩
  obtain ⟨⟨⟨κ, gκ, hκ⟩, nκ⟩, fz⟩ := hS' s hs
  have hκ' : ∀ u, u⁻¹ * κ⁻¹ u ∈ K' := fun u => by simpa using inv_mem (hκ (κ⁻¹ u))
  have cκ := continuous_mulAut_inv₃ gκ.1
  refine ⟨κ, gκ, fun c z => ?_, ?_⟩
  · have z' := zc_comp_of_mem H (nΓ _ cκ hκ') z
    have fx : ∀ u ∈ O, galoisRingHom₂ (X.res s) (ζ.1 u) = ζ.1 u := fun u hu => by
      obtain ⟨e, -, he⟩ := exists_zeta_pow_eq_of_pow_eq_one X (hm u hu)
      rw [← he, map_pow, ← smul_eq_galoisRingHom, padicAbsGalois_smul_coe, show X.res s (X.ζ m) = X.ζ m from X.c.injective ((c_res_eq_apply_c s _).trans fz)]
    exact ⟨z'.1, (galoisExtendCompletion_continuous (X.res s)).comp_continuousOn z'.2.1, z'.2.2.1, fun u hu v hv => ⟨(z'.2.2.2 u hu v hv).1, by
      rw [Function.comp_apply, (z'.2.2.2 u hu v hv).2, map_add, map_mul, fx u hu]; rfl⟩⟩
  · have cm : Continuous (κ * n * κ⁻¹ * n⁻¹ : MulAut Q) := ((gκ.1.comp cn').comp cκ).comp (continuous_mulAut_inv₃ cn')
    have m1 : ∀ u, u⁻¹ * (κ * n * κ⁻¹ * n⁻¹) u ∈ K' := fun u => by
      simpa [mul_assoc] using mul_mem (nK _ (hκ' (n⁻¹ u))) (hκ (n (κ⁻¹ (n⁻¹ u))))
    have mΓ := nΓ _ cm m1
    generalize hμ : κ * n * κ⁻¹ * n⁻¹ = μ at *
    have tr := hK1 μ mΓ fun u => (lK (show _ ∈ K' by simpa using inv_mem (m1 (μ⁻¹ u)))).1
    obtain ⟨q, hq, h1⟩ := nκ κ gκ n hn
    have h2 : MulAut.conj q * μ ∈ N := by rw [← hμ, ← mul_assoc]; exact mul_mem h1 (inv_mem hn)
    have iq := conj_mem_scalarActionSubgroup H hq
    have νΓ := mul_mem iq.1 mΓ
    have h3 : MulAut.conj q * μ ∈ scalarActionSubgroup₂ H := by
      refine scalarCommutator_key H sn νΓ (fun e => tr ?_) ?_
      · obtain ⟨i, a, ha⟩ := inv_mem iq
        rw [← inv_mul_cancel_left (MulAut.conj q) μ, normalizedActionMatrix_mul H i νΓ, ha, smul_mul_assoc, one_mul, Matrix.trace_smul, e, smul_zero]
      · rintro e ⟨tv, s', hs', ge⟩
        refine ⟨tΓ e tv, ?_⟩
        generalize MulAut.conj q * μ = ν at *
        obtain ⟨q', hq', h4⟩ := hS s' hs' e ge ν h2
        have t1 : MulAut.conj q' * (e * ν * e⁻¹) * ν⁻¹ ∈ trivialOnHomsSubgroup₃ p ch := by
          rw [show MulAut.conj q' * (e * ν * e⁻¹) * ν⁻¹ = MulAut.conj q' * (e * (ν * e⁻¹ * ν⁻¹)) by simp only [mul_assoc]]
          exact mul_mem (tv_mulAut_conj_of_mem hq') (mul_mem tv (tv_conj₂ ch νΓ.1 ((trivialOnHomsSubgroup₃ p ch).inv_mem tv)))
        have := (mem_scalarActionSubgroup_iff H (tΓ _ t1)).2 (sc _ (mul_mem h4 (inv_mem h2)) t1 ζ)
        rwa [mul_assoc, mul_mem_cancel_left (conj_mem_scalarActionSubgroup H hq')] at this
    obtain ⟨a, ha⟩ := (mem_scalarActionSubgroup_iff H mΓ).1 ((mul_mem_cancel_left iq).1 h3)
    refine ⟨a, fun c z u hu => ?_⟩
    obtain ⟨b, hb⟩ := ha c z
    have := hb u (KO u hu).1
    rw [(KO u hu).2, sub_self, mul_zero] at this
    exact sub_eq_zero.1 this
end ProPGrothendieck.HyperbolicCurves
