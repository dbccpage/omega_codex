import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.ArtinSurjectivity

namespace AbsoluteGrothendieck.NodalDataConverse.Lc
open Polynomial

theorem lc_normal (K L : Type) [Field K] [Field L] [Algebra K L]
    (hfin : ∀ z : L, (Set.range fun T : L ≃ₐ[K] L => T z).Finite)
    (hfix : ∀ z : L, (∀ T : L ≃ₐ[K] L, T z = z) → ∃ s : K, algebraMap K L s = z) : Normal K L := by
  classical
  refine normal_iff.2 fun z => ?_
  set O := (hfin z).toFinset with hO
  have hmO : ∀ w, w ∈ O ↔ ∃ T : L ≃ₐ[K] L, T z = w := fun w => by simp [hO]
  set f : L[X] := ∏ w ∈ O, (X - C w) with hf
  have hT : ∀ e : L ≃ₐ[K] L, f.map (e : L →+* L) = f := by
    intro e
    rw [hf, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_nbij' (fun w => e w) (fun w => e.symm w) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨a, rfl⟩ := (hmO w).1 hw
      exact (hmO _).2 ⟨a.trans e, rfl⟩
    · intro w hw
      obtain ⟨a, rfl⟩ := (hmO w).1 hw
      exact (hmO _).2 ⟨a.trans e.symm, rfl⟩
    · intro w _
      simp
    · intro w _
      simp
    · intro w _
      rfl
  have hl : f ∈ lifts (algebraMap K L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine hfix _ fun e => ?_
    have := congrArg (fun q : L[X] => q.coeff n) (hT e)
    simpa using this
  have hm : f.Monic := monic_prod_of_monic _ _ fun w _ => monic_X_sub_C w
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  have hz : aeval z q = 0 := by
    rw [← eval_map_algebraMap, hq, hf, eval_prod]
    exact Finset.prod_eq_zero ((hmO z).2 ⟨1, rfl⟩) (by simp)
  refine ⟨⟨q, hqm, hz⟩, ?_⟩
  have hs : f.Splits := by
    rw [hf]
    exact Splits.prod fun w _ => Splits.X_sub_C w
  refine hs.of_dvd hm.ne_zero ?_
  rw [← hq]
  exact Polynomial.map_dvd _ (minpoly.dvd K z hz)

theorem lc_cont {K L G : Type} [Field K] [Field L] [Algebra K L] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (φ : G →* (L ≃ₐ[K] L)) (h : ∀ z : L, IsOpen {e : G | φ e z = z}) : Continuous φ := by
  refine continuous_of_continuousAt_one φ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff K L s).1 hs
  let b := Module.finBasis K E
  have ho : IsOpen (⋂ i, {e : G | φ e (b i : L) = b i}) := isOpen_iInter_of_finite fun i => h _
  refine Filter.mem_map.2 (Filter.mem_of_superset (ho.mem_nhds (by simp)) fun e he => hEs ?_)
  have hl : (φ e).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => Set.mem_iInter.1 he i
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  exact LinearMap.congr_fun hl ⟨x, hx⟩

end AbsoluteGrothendieck.NodalDataConverse.Lc
