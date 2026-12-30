import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.ExistenceAndFactorisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.Freeness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GraphFundamentalGroup

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.MarkedGraphOfGroups (IsPadicPower₄ padicPower_map padicPower_unique padicPower_exponent_injective exists_unit_padicPower_of_cyc_eq)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {D D1 : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [Group D1] [TopologicalSpace D1] [IsTopologicalGroup D1] [CompactSpace D1] [T2Space D1]
  [TotallyDisconnectedSpace D1] {r : D →* D1} {g m : ℕ} {α β : Fin g → D} {z y : Fin m → D}

theorem markSys_proP_quotient (hr : gr_UP p r) (h : PreAll α β z) (h1 : 1 ≤ m) (h3 : 3 ≤ 2 * g + m) :
    MarkSys p (fun i : Fin g => r (α i)) (fun i : Fin g => r (β i)) fun j : Fin m => r (z j) := by
  refine ⟨h1, h3, by rw [← gr_map_rel, h.1, map_one], fun P _ _ hP a b ξ hrel => ?_⟩
  obtain ⟨t, ⟨t1, t2, t3, t4⟩, hu⟩ := h.2 P a b ξ hrel
  obtain ⟨t', t5, t6⟩ := gr_up_fac r hr P t hP t1
  refine ⟨t', ⟨t5, fun i => (t6 _).trans (t2 i), fun i => (t6 _).trans (t3 i), fun c => (t6 _).trans (t4 c)⟩,
    fun s hs => MonoidHom.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := hr.2.1 x
  rw [t6, ← hu (s.comp r) ⟨hs.1.comp_continuous hr.1, hs.2⟩]
  rfl

theorem exists_unit_pow_of_cyc_eq (hp : p ≠ 2) {α1 β1 : Fin g → D1} {z1 y1 : Fin m → D1} (hP : ProP p D1) (hM : MarkSys p α1 β1 z1)
    (h : Cyc y1 = Cyc z1) : ∃ u : ℤ_[p]ˣ, ∀ j : Fin m, IsPadicPower₄ p (z1 j) u (y1 j) := by
  choose e he he1 _ using fun j : Fin m => exists_padicInt_hom_range_cyc p hP (z1 j)
  let E : Multiplicative ℤ_[p] →* Fin m → D1 := MonoidHom.pi e
  have hE : Continuous E := continuous_pi he
  obtain ⟨a, ha⟩ : y1 ∈ E.range := Subgroup.topologicalClosure_minimal (s := Subgroup.zpowers z1) (t := E.range)
    (Subgroup.zpowers_le.2 ⟨_, funext he1⟩) (isCompact_range hE).isClosed (show y1 ∈ Cyc z1 from h ▸ grp_self y1)
  have h1 : ∀ j : Fin m, IsPadicPower₄ p (z1 j) a.toAdd (y1 j) := fun j => ⟨e j, he j, he1 j, congrFun ha j⟩
  let j0 : Fin m := ⟨0, hM.1⟩
  have hz := (grp_cusp_max p hp hP hM j0).1
  have hc : Cyc (y1 j0) = Cyc (z1 j0) :=
    (grp_cyc_map (Pi.evalMonoidHom (fun _ : Fin m => D1) j0) (continuous_apply j0) y1).trans
      (h ▸ (grp_cyc_map (Pi.evalMonoidHom (fun _ : Fin m => D1) j0) (continuous_apply j0) z1).symm)
  obtain ⟨u, hu⟩ := exists_unit_padicPower_of_cyc_eq hP hM hz hc
  exact ⟨u, padicPower_exponent_injective hP hM hz hu (h1 j0) ▸ h1⟩

theorem markSys_proP_quotient_vertexGroup (hp : p ≠ 2) (hr : gr_UP p r) (h : PreAll α β z) (h1 : 1 ≤ m) (h3 : 3 ≤ 2 * g + m)
    (hc : Cyc y = Cyc z) : ∃ (α1 β1 : Fin g → D1) (d : Fin m → D),
      MarkSys p α1 β1 fun j : Fin m => r (d j * y j * (d j)⁻¹) := by
  have hP := proP_of_largest_proL_quotient r hr
  have hM := markSys_proP_quotient hr h h1 h3
  let R : (Fin m → D) →* Fin m → D1 := r.compLeft (Fin m)
  have hR : Continuous R := continuous_pi fun j => hr.1.comp (continuous_apply j)
  obtain ⟨u, hu⟩ := exists_unit_pow_of_cyc_eq hp (y1 := fun j : Fin m => r (y j)) hP hM
    ((grp_cyc_map R hR y).trans (hc ▸ (grp_cyc_map R hR z).symm))
  obtain ⟨α1, β1, x, hx, hw⟩ := NodalDataConverse.reMarking_holds p D1 g m _ _ _ u hP hM
  have : ∀ j : Fin m, ∃ d : D, r (d * y j * d⁻¹) = x j := fun j => by
    obtain ⟨w, w1, w2⟩ := hw j
    obtain ⟨c, hc⟩ := isConj_iff.1 w2
    obtain ⟨d, rfl⟩ := hr.2.1 c
    exact ⟨d, by rw [map_mul, map_mul, map_inv, padicPower_unique (hu j) w1, hc]⟩
  choose d hd using this
  exact ⟨α1, β1, d, by rw [funext hd]; exact hx⟩

theorem exists_factor_through_max_proP_quotient {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (hr : gr_UP p r) (hP : ProP p F1) (φ : D →* F1) (hφ : Continuous φ) :
    ∃ i : D1 →* F1, Continuous i ∧ ∀ d : D, i (r d) = φ d := by
  obtain ⟨i, hi⟩ := gr_lift r hr.2.1 φ fun u hu => by
    by_contra hne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := φ u)) (Set.mem_compl_singleton_iff.2 (Ne.symm hne))
    have := N.isNormal'
    obtain ⟨a, ha⟩ := hP N.toSubgroup N.isOpen' this
    have hd : (N.toSubgroup.comap φ).index ∣ p ^ a := by
      rw [Subgroup.index_comap, ← ha]; exact Subgroup.relIndex_dvd_index_of_normal _ φ.range
    exact hN ((hr.2.2 u).1 hu _ (this.comap φ) (N.isOpen'.preimage hφ) (gr_pow_of_dvd Fact.out hd)) rfl
  refine ⟨i, ?_, hi⟩
  rw [(hr.1.isClosedMap.isQuotientMap hr.1 hr.2.1).continuous_iff, show (i ∘ r) = φ from funext hi]
  exact hφ

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
