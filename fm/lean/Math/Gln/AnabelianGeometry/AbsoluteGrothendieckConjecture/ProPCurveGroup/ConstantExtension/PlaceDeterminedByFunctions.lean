import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.ValuationComap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem exists_pole_finite_poles (W : Place k F) : ∃ g : F, g ∉ W.1 ∧ {W' : Place k F | g ∉ W'.1}.Finite := by
  by_cases h : LiesOverInfty W
  · refine ⟨algebraMap (RatFunc k) F RatFunc.X, ?_, (finite_liesOverInfty_thm (k := k) (F := F)).subset ?_⟩
    · rw [← ValuationSubring.valuation_le_one_iff]
      exact not_le.2 h
    · intro W' hW'
      simp only [Set.mem_setOf_eq, ← ValuationSubring.valuation_le_one_iff] at hW'
      exact not_le.1 hW'
  · obtain ⟨q, hq, hqi, hW⟩ := not_not.1 (mt (liesOverInfty_iff_thm W).2 h)
    have h0 : algebraMap (RatFunc k) F (algebraMap (Polynomial k) (RatFunc k) q) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc k) F).injective).2 (RatFunc.algebraMap_ne_zero hq.ne_zero)
    refine ⟨_, ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₂ _).1 hW).resolve_left h0, (finite_liesOver_thm (F := F) hq hqi).subset ?_⟩
    intro W' hW'
    exact (valuation_lt_one_iff_eq_zero_or_inv_not_mem₂ _).2 (Or.inr hW')

theorem exists_finite_set_determining_place (W : Place k F) : ∃ Z : Set F, Z.Finite ∧ ∀ a : F →+* F,
    (∀ c : k, ∃ c' : k, a (algebraMap k F c) = algebraMap k F c') → (∀ z ∈ Z, a z = z) →
    ∀ z : F, z ∈ W.1 ↔ a z ∈ W.1 := by
  obtain ⟨g, hg, hfin⟩ := exists_pole_finite_poles W
  have hsep : ∀ W' : Place k F, ∃ f : F, (f ∈ W'.1 ↔ f ∈ W.1) → W' = W := by
    intro W'
    by_contra hno
    simp only [not_exists, Classical.not_imp] at hno
    exact (hno 0).2 (Subtype.ext (SetLike.ext fun f => (hno f).1))
  choose f hf using hsep
  refine ⟨insert g (f '' {W' : Place k F | g ∉ W'.1}), (hfin.image f).insert g, fun a hc hZ z => ?_⟩
  have hg' : g ∉ W.1.comap a := by
    rw [ValuationSubring.mem_comap, hZ g (Set.mem_insert _ _)]
    exact hg
  let W' : Place k F := ⟨W.1.comap a, fun c => by
      obtain ⟨c', h⟩ := hc c
      rw [ValuationSubring.mem_comap, h]
      exact W.2.1 c', fun h => hg' (by rw [h]; trivial)⟩
  have hW : W' = W := hf W' (by
    show a (f W') ∈ W.1 ↔ _
    rw [hZ _ (Set.mem_insert_of_mem _ ⟨W', hg', rfl⟩)])
  show z ∈ W.1 ↔ z ∈ W'.1
  rw [hW]
end

theorem isOpen_map_inf_of_map_le {A G : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (r : A →* G) (hr : Continuous r)
    (hs : Function.Surjective r) (D A' N : Subgroup A) (hD : IsClosed (D : Set A)) (hA : IsOpen (A' : Set A))
    (hle : A'.map r ≤ D.map r) (hN : IsOpen (N : Set A)) : IsOpen (((D ⊓ N).map r : Subgroup G) : Set G) := by
  haveI := Subgroup.quotient_finite_of_isOpen A' hA
  haveI := Subgroup.quotient_finite_of_isOpen N hN
  haveI : A'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : (A'.map r).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (A'.index_map_dvd hs)⟩
  haveI : (D.map r).FiniteIndex := Subgroup.finiteIndex_of_le hle
  haveI : ((N.subgroupOf D).map (r.subgroupMap D)).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero
      ((N.subgroupOf D).index_map_dvd (r.subgroupMap_surjective D))⟩
  have h1 : (N.subgroupOf D).map (r.subgroupMap D) ≤ ((D ⊓ N).map r).subgroupOf (D.map r) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.1, ⟨x.2, hx⟩, rfl⟩
  haveI h2 : (((D ⊓ N).map r).subgroupOf (D.map r)).FiniteIndex := Subgroup.finiteIndex_of_le h1
  haveI : ((D ⊓ N).map r).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index (Subgroup.map_mono (f := r) (inf_le_left : D ⊓ N ≤ D))]
    exact mul_ne_zero h2.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  refine Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_
  exact ((hD.inter (N.isClosed_of_isOpen hN)).isCompact.image hr).isClosed

end
end AbsoluteGrothendieck.CurveSurfaceGroup
