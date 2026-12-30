import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart15.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open MvPowerSeries Multiplicative Filter Topology
open scoped MvPowerSeries.WithPiTopology Classical
theorem ratioOftenRootOfUnity_holds : RatioOftenRootOfUnity := by
  intro p hp h χ u v un H
  obtain ⟨r, cr, hr⟩ := IR.exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h => (X (some i) : MvPowerSeries (Option (Fin h)) ℤ_[p])) (by simp)
  obtain ⟨s, cs, hs⟩ := IR.exists_continuous_eval_mvPowerSeries (p := p) (fun o : Option (Fin h) => (o.elim 0 X : MvPowerSeries (Fin h) ℤ_[p])) (fun o => by cases o <;> simp)
  have sr : ∀ f, s (r f) = f := DFunLike.congr_fun (IR.continuous_eval_mvPowerSeries_ext (e := s.comp r) (e' := RingHom.id _) (cs.comp cr) continuous_id fun i => by simp [hr, hs])
  have p1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have F0 : r u ^ (p - 1) - (1 + X none) * r v ^ (p - 1) ≠ 0 := fun z => H (p - 1) p1 1 (by
    have := congrArg s z
    simpa [sr, hs, sub_eq_zero] using this)
  obtain ⟨d, hd⟩ := exists_sum_zC_coeff_ne_zero F0
  obtain ⟨S', hS', H'⟩ := VirtuallySolubleAction.mk_holds p (Option (Fin h)) Unit _ _ d hd
  have W := fun w (m : w ∈ S') => gw_tuR_of_pow_ne un H w (fun q => hS' w m (Set.mem_singleton_iff.2 q))
  unfold VirtuallySolubleAction.HoldsOffFinitelyManyWalls at W
  choose! T hT using W
  refine ⟨S'.biUnion T, fun y m => ?_, fun ω lc b c e ce ee n n0 E => ?_⟩
  · obtain ⟨w, mw, my⟩ := Finset.mem_biUnion.1 m
    exact (hT w mw).1 y my
  obtain ⟨ξ, j, hξ, E'⟩ := exists_rootOfUnity_pow_eq_mul_pow_of_pow_eq un lc ce ee u v n0 E
  obtain ⟨ev, cev, hev, -⟩ := IR.exists_continuous_eval_hasSum (p := p) (fun o : Option (Fin h) => o.elim (ξ - 1) fun i => e (X i)) (fun o => by cases o; exacts [VirtuallySolubleAction.mk_lt hξ, IR.norm_map_X_lt_one ce _])
  obtain ⟨χ', cχ', hχ'⟩ := VirtuallySolubleAction.exists_universal_character_single_eq_one_add_X p (Option (Fin h))
  have a1 : ∀ o, (ev.toMonoidHom.comp χ') (ofAdd (Pi.single o 1)) = 1 + ev (X o) := fun o => by change ev (χ' _) = _; rw [hχ', map_add, map_one]
  have hΨ := eval_comp_mem_ch cχ' (fun i => by convert hχ' i) cev (fun o => by
    cases o with
    | none => exact ⟨j, by rw [hev]; simpa using hξ⟩
    | some i =>
      obtain ⟨n, hn⟩ := VirtuallySolubleAction.mk_or lc (ofAdd (Pi.single i 1))
      exact ⟨n, by rw [hev]; change (1 + e (X i)) ^ _ = 1; rw [one_add_eval_X_eq_omega_single un ee, hn]⟩)
  have evr : ∀ f, ev (r f) = e f := DFunLike.congr_fun (IR.continuous_eval_mvPowerSeries_ext (e := ev.comp r) (e' := e) (cev.comp cr) ce fun i => by simp [hr, hev])
  have hE : ∀ y, (ev.toMonoidHom.comp χ') (tuE p h y) = ω y := VirtuallySolubleAction.mem_closed_submonoid_of_single_mem (((ev.toMonoidHom.comp χ').comp (tuE p h)).eqLocusM ω) (isClosed_eq ((cev.comp cχ').comp continuous_tuE) lc.continuous) fun i => by
    change (ev.toMonoidHom.comp χ') (tuE p h (ofAdd (Pi.single i 1))) = _
    rw [tuE_ofAdd_single, a1, hev]; exact one_add_eval_X_eq_omega_single un ee i
  have hn : (ev.toMonoidHom.comp χ') (ofAdd (Pi.single none 1)) = ξ := by rw [a1, hev]; simp
  by_cases q : ∀ w ∈ S', (ev.toMonoidHom.comp χ') w ≠ 1
  · refine H' _ hΨ (by simp) q ev cev (fun o => by convert (a1 o).symm) ?_
    simp [evr, hev, E']
  · obtain ⟨w, mw, hw⟩ : ∃ w ∈ S', (ev.toMonoidHom.comp χ') w = 1 := by_contra fun z => q fun w m k => z ⟨w, m, k⟩
    exact (hT w mw).2 ω lc b (fun y my => c y (Finset.mem_biUnion.2 ⟨w, mw, my⟩)) e ce ee _ hΨ hE hw (hn.symm ▸ E')
end ProPGrothendieck.MotivicMarkedExtensions.G
