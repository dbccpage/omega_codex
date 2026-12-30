import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PowerLemma
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField ProPGrothendieck.SurfaceActionLimitTower
theorem marked_group_openSubgroup_index_eq_prime_pow {p : ℕ} [hp : Fact p.Prime] {k F P : Type} [Field k] [CharZero k] [Field F] [Algebra k F] [IsAlgClosed F] [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [T2Space P] {M : IntermediateField k F} {C} {h : Ge M →* P} {𝓘} (mc : IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (U : OpenSubgroup P) : ∃ e, U.toSubgroup.index = p ^ e := by
  obtain ⟨cv, hc, hs, hk, -, -⟩ := mc
  have := cv.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨N, -, -, ⟨e, he⟩, hN⟩ := exists_open_normal_prime_pow_index_subset hp.out (fun X : Subgroup (Ge M) => ∀ V, IsPlaceTrivialOnConstants k V → V.comap (algebraMap M F) ∉ C →
      ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ X) (fun _ _ _ _ _ => trivial)
    (fun _ _ h1 h2 V a b s c => ⟨h1 V a b s c, h2 V a b s c⟩) h hc hs (by
      rw [hk]
      refine sInf_le_sInf fun X ⟨x1, x2, x3, x4⟩ => ⟨x1, x2, ?_, x4⟩
      have := X.quotient_finite_of_isOpen x2
      exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd X.index_ne_zero_of_finite fun {d} a b => x3 d a b⟩) U U.isOpen U.one_mem
  exact exists_eq_pow_of_dvd_prime_pow hp.out (he ▸ Subgroup.index_dvd_of_le hN)
theorem markedGroupProP_holds : DK := by
  intro p _ k F P N _ _ _ _ _ _ _ _ _ _ _ M Y C h 𝓘 i mc ie le hy
  have a1 := have := mc.1.2.2.2.1; a0_main h (marked_group_openSubgroup_index_eq_prime_pow mc) mc.2.1 mc.2.2.2.1
  obtain ⟨cv, hc, hs, -, -, hI⟩ := mc
  have oj : IsOpen ((i.range.comap h : Subgroup _) : Set (Ge M)) := ie.isOpen_range.preimage hc
  have cy : Cv Y ∅ := cv_of_isOpen_fixing cv le (by convert oj using 1; exact Set.ext fun s => (hy s).symm)
  have := cv.2.2.2.1
  have := cy.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := Y)
  obtain ⟨j, jc, je, jr⟩ := exists_continuous_inclusion_geometricGroup le
  have ji : Function.Injective j := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← je, e, je])
  have rg : j.range = i.range.comap h := le_antisymm (by rintro _ ⟨s, rfl⟩; exact (hy _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)) fun s m => jr s ((hy s).1 m)
  have jo : Topology.IsOpenEmbedding j := ⟨(jc.isClosedEmbedding ji).isEmbedding, by convert oj using 1; exact congrArg SetLike.coe rg⟩
  let f : Ge Y →* N := (MonoidHom.ofInjective ie.injective).symm.toMonoidHom.comp ((h.comp j).codRestrict _ fun s => rg.le ⟨s, rfl⟩)
  have fe : ∀ s, i (f s) = h (j s) := fun s => MonoidHom.apply_ofInjective_symm ie.injective _
  have lift : ∀ x s, h s = i x → ∃ t, j t = s ∧ f t = x := fun x s e => by
    obtain ⟨t, rfl⟩ := rg.ge (show h s ∈ i.range from ⟨x, e.symm⟩)
    exact ⟨t, rfl, ie.injective ((fe t).trans e)⟩
  have fs : Function.Surjective f := fun x => let ⟨s, e⟩ := hs (i x); let ⟨t, _, w⟩ := lift x s e; ⟨t, w⟩
  have fc : Continuous f := ie.isInducing.continuous_iff.2 (by convert hc.comp jc using 1; exact funext fe)
  have := ie.isEmbedding.t2Space
  refine ⟨cy, f, fs, fun s s' e => (fe s).trans (congrArg h (Subtype.ext (AlgEquiv.ext fun x => (je s x).trans (e x)))), ?_, fs.injective_comp_right.injOn, ?_⟩
  · rintro l ⟨c, a, z⟩
    have a' : ∀ x y, (l ∘ f) (x * y) = (l ∘ f) x + (l ∘ f) y := fun x y => by simp [a]
    refine ⟨c.comp fc, a', fun x m => eq_zero_of_forall_norm_lt fun ε e => ?_⟩
    obtain ⟨U, u1, u2, u3, u⟩ := exists_open_normal_subgroup_norm_lt (c.comp fc) a' e
    refine (u x).1 (Subgroup.mem_sInf.1 m U ⟨u1, u2, u3, fun V v _ s w => (u s).2 ?_⟩)
    rw [Function.comp, z _ ⟨_, hI.ge ⟨V, v, rfl⟩, j s, fun x m => by rw [je]; exact w x m, (fe s).symm⟩, norm_zero]
    exact e
  · rintro l ⟨c, a, z⟩
    have z' : ∀ V, IsPlaceTrivialOnConstants k V → ∀ t, (∀ x ∈ V, V.valuation ((j t).1 x - x) < 1) → l t = 0 := fun V v t w =>
      z t (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v (Set.notMem_empty _) t fun x m => je t x ▸ w x m)
    have kr : ∀ t, f t = 1 → l t = 0 := fun t e => eq_zero_of_forall_norm_lt fun ε e' => by
      obtain ⟨U, u1, u2, ⟨b, u3⟩, u⟩ := exists_open_normal_subgroup_norm_lt c a e'
      have := a1 i.range (U.map j) b ie.isOpen_range (jo.isOpenMap _ u2) ?_ ?_ ?_ (show h (j t) = 1 by rw [← fe, e, map_one])
      · exact (u t).1 ((Subgroup.mem_map_iff_mem ji).1 this)
      · rw [← rg]
        refine ⟨fun ⟨_, x, r⟩ m ⟨_, y, r'⟩ => ?_⟩
        subst r r'
        exact ⟨y * x * y⁻¹, u1.conj_mem x ((Subgroup.mem_map_iff_mem ji).1 m) y, by simp⟩
      · rw [← rg, j.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ ji, Subgroup.relIndex_top_right, u3]
      · intro V v o s w
        obtain ⟨t, rfl, -⟩ := lift 1 s ((o.le ⟨s, w, rfl⟩).trans (map_one i).symm)
        exact ⟨t, (u t).2 (by rwa [z' V v t w, norm_zero]), rfl⟩
    have eq : ∀ s t, f s = f t → l s = l t := fun s t e => by
      rw [show s = s * t⁻¹ * t by simp, a, kr _ (by simp [e]), zero_add]
    have q : (l ∘ Function.surjInv fs) ∘ f = l := funext fun t => eq _ _ (Function.surjInv_eq fs _)
    refine ⟨l ∘ Function.surjInv fs, ⟨(fc.isClosedMap.isQuotientMap fc fs).continuous_iff.2 (q.symm ▸ c), fun x y => ?_, ?_⟩, q⟩
    · exact (eq _ _ (by simp [Function.surjInv_eq])).trans (a _ _)
    · rintro x ⟨_, m, r⟩
      obtain ⟨V, v, rfl⟩ := hI.le m
      obtain ⟨s, w, e⟩ := r
      obtain ⟨t, rfl, rfl⟩ := lift x s e
      exact (congrFun q t).trans (z' V v t w)
end ProPGrothendieck.AbsoluteGenusZero
