import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.TowerRestriction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.SurfaceActionWeightCriterion (level_is_fixed_field_of_subgroup base_level_is_fixed_field place_valuation_lt_one_iff_of_comap_eq₂ level_places_extend_and_restrict valuation_le_uniformizer_of_lt_one place_comap_inclusion_eq)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : ProPGrothendieck.BranchedGaloisCover (Qb p) Q)
theorem b_top {V : ValuationSubring T.KK} (pl : IsPlaceTrivialOnConstants (Qb p) V) {t z : T.KK} (u : IsParameterAt (fx (Qb p) T.af ⊤) V t)
    (ur : ∀ V', IsPlaceTrivialOnConstants (Qb p) V' → (∀ a ∈ fx (Qb p) T.af ⊤, a ∈ V' ↔ a ∈ V) → ∀ d, Kv (T.af d) V' → T.af d z = z) (l : V.valuation z < 1) : V.valuation z ≤ V.valuation t := by
  classical
  let O : Place (Qb p) T.KK := ⟨V, SurfaceActionLimitTower.A.place_algebraMap_mem pl, pl.1⟩
  let N : Subgroup Q := (MulAction.stabilizer (RingAut T.KK) z).comap T.af
  have hN : IsOpen (N : Set Q) := T.lin.2 z
  obtain ⟨U, hU⟩ := (level_places_extend_and_restrict T ⊤ isOpen_univ).2 O
  obtain ⟨V', hV'⟩ := (level_places_extend_and_restrict T N hN).2 O
  let _ : Algebra (fx (Qb p) T.af ⊤) (fx (Qb p) T.af N) := (inclusion (tower_fixedField_top_le T N)).toRingHom.toAlgebra
  have : IsScalarTower (Qb p) (fx (Qb p) T.af ⊤) (fx (Qb p) T.af N) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (fx (Qb p) T.af ⊤) (fx (Qb p) T.af N) := (tower_finrank_level_eq_index T N hN).1
  have hd : Module.finrank (fx (Qb p) T.af ⊤) (fx (Qb p) T.af N) = N.index := (tower_finrank_level_eq_index T N hN).2
  obtain ⟨g, hT⟩ := T.curveCondition
  obtain ⟨m, _, _, _, -⟩ := exists_genus_of_finite_extension (L := fx (Qb p) T.af N) hT
  obtain ⟨_, _, _, -⟩ := hT
  obtain ⟨s, hs⟩ := exists_isUnif_thm U
  obtain ⟨h1, h2, h3⟩ := (FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds (Qb p) (fx (Qb p) T.af ⊤) (fx (Qb p) T.af N)).2 U s hs
  have hc := ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.index_le_ncard_places_over ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits (fx (Qb p) T.af ⊤).val (fx (Qb p) T.af N).val (inclusion (tower_fixedField_top_le T N)) T.lin (base_level_is_fixed_field T) N N.normalCore hN
    (level_is_fixed_field_of_subgroup T N) (fun _ => rfl) inferInstance N.normalCore_le U (fun O' e f hf q => by
      obtain ⟨r, hr⟩ := ((ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits (Qb p) _ Q T.KK _ _ T.lin (base_level_is_fixed_field T)).2.2 O' O).1 (e.trans hU.symm)
      refine ur (V.comap (T.af (r * q⁻¹)).toRingHom) (SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed (fun o => pl.1 (eq_top_iff.2 fun a _ => ?_)) fun c => ?_) (fun a n => ?_) _ fun a => ?_
      · have : (T.af (r * q⁻¹)).symm a ∈ V.comap (T.af (r * q⁻¹)).toRingHom := o ▸ trivial
        simpa using this
      · show T.af _ _ ∈ V
        rw [T.lin.1]
        exact SurfaceActionLimitTower.A.place_algebraMap_mem pl c
      · show T.af _ a ∈ V ↔ _
        rw [(tower_mem_fixedField_top_iff T a).1 n]
      · show T.af _ (T.af _ a) ∈ O.1 ↔ T.af _ a ∈ O.1
        rw [← RingAut.mul_apply, ← map_mul, show r * q⁻¹ * (q * f * q⁻¹) = r * (f * q⁻¹) by group, map_mul, map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, RingAut.mul_apply, ← hr, ← hr, ← hf]) h1
  rw [finsum_mem_eq_finite_toFinset_sum _ h1] at h3
  have h4 := ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.eq_one_of_sum_eq_of_le_card h1.toFinset _ _ (fun a ha => h2 a (h1.mem_toFinset.1 ha)) h3
    (by rw [hd, ← Set.ncard_eq_toFinset_card _ h1]; exact hc) V' (h1.mem_toFinset.2 (place_comap_inclusion_eq (tower_fixedField_top_le T N) hU hV'))
  exact (valuation_le_uniformizer_of_lt_one (tower_fixedField_top_le T N) hV' (FunctionFieldAdelesRiemannRoch.isUnif_of_ord V' h4) ((tower_mem_fixedField_iff T N z).2 fun _ o => o) l).trans (u.2.2 _ s.2 ((place_valuation_lt_one_iff_of_comap_eq₂ hU s).2 hs.2.1))
theorem valuation_le_of_fixed_by_inertia [T2Space Q] [TotallyDisconnectedSpace Q] (O : OpenSubgroup Q) {V : ValuationSubring T.KK} (pl : IsPlaceTrivialOnConstants (Qb p) V) {t z : T.KK} (u : IsParameterAt (fx (Qb p) T.af O) V t)
    (ur : ∀ V', IsPlaceTrivialOnConstants (Qb p) V' → (∀ a ∈ fx (Qb p) T.af O, a ∈ V' ↔ a ∈ V) → ∀ d ∈ O, Kv (T.af d) V' → T.af d z = z) (l : V.valuation z < 1) : V.valuation z ≤ V.valuation t := by
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have e : fx (Qb p) (MetabelianQuotients.towerRestrict T O.toSubgroup O.isOpen).af ⊤ = fx (Qb p) T.af O :=
    IntermediateField.ext fun a => (tower_mem_fixedField_top_iff (MetabelianQuotients.towerRestrict T O.toSubgroup O.isOpen) a).trans (Subtype.forall.trans (tower_mem_fixedField_iff T _ a).symm)
  exact b_top (MetabelianQuotients.towerRestrict T O.toSubgroup O.isOpen) pl (e ▸ u) (fun V' a b d => ur V' a (e ▸ b) d.1 d.2) l
theorem b_sz {F : Type} [Field F] [Algebra (Qb p) F] {L : IntermediateField (Qb p) F} {x : F} {W V V' : ValuationSubring F} (h : PlaceLiesInResidueDisc L x W V) (m : ∀ a ∈ ModelLocalRing L x W, a ∈ L) (pl : IsPlaceTrivialOnConstants (Qb p) V')
    (e : ∀ a ∈ L, a ∈ V' ↔ a ∈ V) : PlaceLiesInResidueDisc L x W V' := ⟨pl, fun a n => (h.2 a n).imp fun c o => ⟨by
  have := o.1
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
  rwa [e _ (inv_mem (sub_mem (m a n) (L.algebraMap_mem c)))], o.2⟩⟩
end ProPGrothendieck.CurveTowers.A.P
