import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {D : Type} [Group D] [TopologicalSpace D] [Pf D]

theorem fp_sep {a b : D} (h : ∀ U : OpenNormalSubgroup D, (a : D ⧸ U.toSubgroup) = b) : a = b := by
  by_contra hne
  have h1 : (1 : D) ∈ ({a⁻¹ * b}ᶜ : Set D) := fun e => hne (inv_mul_eq_one.1 (Set.mem_singleton_iff.1 e).symm)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton h1
  exact hU (QuotientGroup.eq.1 (h U)) rfl

theorem fp_lc (U : OpenNormalSubgroup D) : IsLocallyConstant (QuotientGroup.mk' U.toSubgroup) := by
  have := QuotientGroup.discreteTopology U.isOpen
  exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk

theorem fp_lim (s : ∀ U : OpenNormalSubgroup D, D ⧸ U.toSubgroup)
    (hs : ∀ U V : OpenNormalSubgroup D, U ≤ V → ∀ d : D, (d : D ⧸ U.toSubgroup) = s U → (d : D ⧸ V.toSubgroup) = s V) :
    ∃ d : D, ∀ U : OpenNormalSubgroup D, (d : D ⧸ U.toSubgroup) = s U := by
  have : Nonempty (OpenNormalSubgroup D) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  have hc : ∀ U : OpenNormalSubgroup D, IsClosed {d : D | (d : D ⧸ U.toSubgroup) = s U} :=
    fun U => ((fp_lc U).isClopen_fiber (s U)).1
  obtain ⟨d, hd⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun U : OpenNormalSubgroup D => {d : D | (d : D ⧸ U.toSubgroup) = s U})
    (fun U V => ⟨U ⊓ V, hs _ _ inf_le_left, hs _ _ inf_le_right⟩)
    (fun U => QuotientGroup.mk_surjective (s U)) (fun U => (hc U).isCompact) hc
  exact ⟨d, Set.mem_iInter.1 hd⟩

theorem fp_cont {X : Type} [TopologicalSpace X] (t : X → D)
    (h : ∀ U : OpenNormalSubgroup D, IsLocallyConstant fun y => (t y : D ⧸ U.toSubgroup)) : Continuous t := by
  refine continuous_def.2 fun W hW => isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hW.preimage (continuous_const_mul (t y))) (by simpa using hy)
  filter_upwards [((IsLocallyConstant.iff_eventually_eq _).1 (h U)) y] with z hz
  simpa using hU (QuotientGroup.eq.1 hz.symm)
end

theorem fp_holds : FreeMapsToProP := by
  intro p P D I _ _ _ _ _ _ O x v hD hx
  have key : ∀ U : OpenNormalSubgroup D, ∃! t : O →* D ⧸ U.toSubgroup,
      IsLocallyConstant t ∧ ∀ i (y : O), y = x i → t y = (v i : D ⧸ U.toSubgroup) := fun U => by
    obtain ⟨e, he⟩ := hD U.toOpenSubgroup
    exact hx.2 _ (IsPGroup.of_card he) _
  choose T hT hu using key
  have cp : ∀ y : O, ∃ d : D, ∀ U : OpenNormalSubgroup D, (d : D ⧸ U.toSubgroup) = T U y := fun y =>
    fp_lim _ fun U V hUV d hd => by
      have := hu V ((QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id D) hUV).comp (T U))
        ⟨(hT U).1.comp _, fun i z hz => by rw [MonoidHom.comp_apply, (hT U).2 i z hz]; rfl⟩
      rw [← this, MonoidHom.comp_apply, ← hd]; rfl
  choose f hf using cp
  refine ⟨MonoidHom.mk' f fun a b => fp_sep fun U => by rw [QuotientGroup.mk_mul, hf, hf, hf, map_mul], ⟨?_, ?_⟩, ?_⟩
  · exact fp_cont _ fun U => by simpa only [MonoidHom.mk'_apply, hf] using (hT U).1
  · exact fun i y hy => fp_sep fun U => (hf y U).trans ((hT U).2 i y hy)
  · intro t ht
    ext y
    refine fp_sep fun U => ?_
    have := hu U ((QuotientGroup.mk' U.toSubgroup).comp t)
      ⟨(fp_lc U).comp_continuous ht.1, fun i z hz => by rw [MonoidHom.comp_apply, ht.2 i z hz]; rfl⟩
    rw [MonoidHom.mk'_apply, hf, ← this]; rfl
end ProPGrothendieck.AbsoluteGenusZero
