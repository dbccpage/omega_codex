import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion

theorem Sf_of_surfSys_top {p : ℕ} {D : Type} [Group D] [TopologicalSpace D] {g : ℕ} {a b : Fin g → D} (h : SurfSys p ⊤ g (tp a) (tp b)) : IsProPSurfaceGroup p a b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun P _ _ hP α β hr => ?_⟩
  · have := congrArg (⊤ : Subgroup D).subtype h2
    rw [map_list_prod, List.map_ofFn] at this
    exact this
  · obtain ⟨t, ⟨t1, t2, t3⟩, ht⟩ := h3 P hP α β hr
    refine ⟨t.comp ((MonoidHom.id D).codRestrict ⊤ fun _ => trivial), ⟨t1.comp_continuous (continuous_id.subtype_mk fun _ => trivial), funext t2, funext t3⟩,
      fun u ⟨u1, u2, u3⟩ => ?_⟩
    rw [← ht (u.comp (⊤ : Subgroup D).subtype) ⟨u1.comp_continuous continuous_subtype_val, congrFun u2, congrFun u3⟩]
    rfl

theorem exists_index_eq_pow_of_proP₂ {p : ℕ} [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (h : ProP p D) (U : OpenSubgroup D) :
    ∃ e, U.toSubgroup.index = p ^ e := by
  have : U.toSubgroup.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ _ (U.toSubgroup.quotient_finite_of_isOpen U.isOpen)
  obtain ⟨n, e⟩ := h U.toSubgroup.normalCore (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)) inferInstance
  obtain ⟨k, -, e'⟩ := (Nat.dvd_prime_pow Fact.out).1 (e ▸ Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le)
  exact ⟨k, e'⟩

theorem doubleExists_holds : DoubleExists := by
  intro p _ Q _ _ _ _ _ _ g n a b x hp hQ hM
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, o, h, h1⟩ := CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p Q g (n + 1) a b x hQ hM
  exact ⟨{ Q := D, g := _, a := fun k => (A k).1, b := fun k => (B k).1, odd := hp, pro := exists_index_eq_pow_of_proP₂ h.1, sf := Sf_of_surfSys_top h.2.1 }, i, i', r, t, o, h, fun e => h1 (by omega)⟩
end ProPGrothendieck.MarkedSurfaceGroups
