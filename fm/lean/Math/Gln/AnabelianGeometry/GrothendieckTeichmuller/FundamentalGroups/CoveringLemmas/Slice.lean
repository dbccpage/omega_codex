import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem continuous_planeConfiguration_apply {I : Type} (k : I) : Continuous (fun a : PlaneConfiguration I => a.1 k) :=
  (continuous_apply k).comp continuous_subtype_val

theorem planeConfiguration_sub_ne_zero {I : Type} {i j : I} (h : i ≠ j) (a : PlaneConfiguration I) : a.1 j - a.1 i ≠ 0 :=
  sub_ne_zero.2 fun e => h (a.2 e).symm

theorem exists_section_mk_fixing_two_points (I : Type) (i j : I) (z w : ℂ) (hij : i ≠ j) (hzw : z ≠ w) :
    ∃ s : C(M I, PlaneConfiguration I), (∀ x, mk (s x) = x ∧ (s x).1 i = z ∧ (s x).1 j = w) ∧
      ∀ a k, (s (mk a)).1 k = (w - z) / (a.1 j - a.1 i) * (a.1 k - a.1 i) + z := by
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
  let n : PlaneConfiguration I → PlaneConfiguration I := fun a =>
    ⟨fun k => (w - z) / (a.1 j - a.1 i) * (a.1 k - a.1 i) + z, fun k l e =>
      a.2 (sub_left_injective (mul_left_cancel₀ (div_ne_zero hwz (planeConfiguration_sub_ne_zero hij a))
        (add_right_cancel e)))⟩
  have hn : Continuous n := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    exact ((continuous_const.div ((continuous_planeConfiguration_apply j).sub (continuous_planeConfiguration_apply i)) (planeConfiguration_sub_ne_zero hij)).mul
      ((continuous_planeConfiguration_apply k).sub (continuous_planeConfiguration_apply i))).add continuous_const
  have hr : ∀ a b : PlaneConfiguration I, (affineSetoid I).r a b → n a = n b := by
    rintro a b ⟨c, d, hc, e⟩
    refine Subtype.ext (funext fun k => ?_)
    have := planeConfiguration_sub_ne_zero hij a
    have e1 : ∀ l, b.1 l - b.1 i = c * (a.1 l - a.1 i) := fun l => by rw [e, e]; ring
    simp only [n, e1]
    field_simp
  refine ⟨⟨Quotient.lift n hr, hn.quotient_lift hr⟩, ?_, fun _ _ => rfl⟩
  rintro ⟨a⟩
  have := planeConfiguration_sub_ne_zero hij a
  refine ⟨(Quotient.sound (s := affineSetoid I) (a := a) (b := n a) ⟨(w - z) / (a.1 j - a.1 i),
    z - (w - z) / (a.1 j - a.1 i) * a.1 i, div_ne_zero hwz this, fun k => ?_⟩).symm, ?_, ?_⟩
  · simp only [n]; ring
  · show (w - z) / (a.1 j - a.1 i) * (a.1 i - a.1 i) + z = z
    simp
  · show (w - z) / (a.1 j - a.1 i) * (a.1 j - a.1 i) + z = w
    rw [div_mul_cancel₀ _ this]; ring

theorem slice_holds  :
    ConfigurationSlice := by
  intro I i j z w hij hzw
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
  obtain ⟨s, hs, hf⟩ := exists_section_mk_fixing_two_points I i j z w hij hzw
  obtain ⟨t, ht, hg⟩ := exists_section_mk_fixing_two_points (Option I) (some i) (some j) z w
    (fun e => hij (Option.some.inj e)) hzw
  have hst : ∀ y k, (s (fg (sm I) y)).1 k = (t y).1 (some k) := by
    rintro ⟨b⟩ k
    exact (hf (forgetConfiguration (sm I) b) k).trans (hg b (some k)).symm
  refine ⟨s, hs, ?_, ?_⟩
  · refine isHomeomorph_iff_exists_inverse.2 ⟨(PuncturedLineFamily.up s).continuous,
      fun y => ⟨(fg (sm I) y, (t y).1 none), ?_⟩, ?_, ?_, ?_⟩
    · rintro ⟨k, e⟩
      have := (t y).2 ((hst y k).symm.trans e)
      cases this
    · intro p
      refine Subtype.ext (Prod.ext (hs p.1.1).1 ?_)
      refine (hg (tc s p) none).trans ?_
      show (w - z) / ((s p.1.1).1 j - (s p.1.1).1 i) * (p.1.2 - (s p.1.1).1 i) + z = p.1.2
      rw [(hs _).2.1, (hs _).2.2, div_self hwz]; ring
    · intro y
      refine Eq.trans (congrArg mk (Subtype.ext (funext fun o => ?_))) (ht y).1
      cases o with
      | none => rfl
      | some k => exact hst y k
    · exact ((fg (sm I)).continuous.prodMk ((continuous_planeConfiguration_apply none).comp t.continuous)).subtype_mk _
  · have e0 : (fun a : PlaneConfiguration I => (mk a, a.1 i,
        if h : a.1 j - a.1 i ≠ 0 then (⟨_, h⟩ : {c : ℂ // c ≠ 0}) else ⟨1, one_ne_zero⟩)) =
        fun a : PlaneConfiguration I => (mk a, a.1 i, (⟨_, planeConfiguration_sub_ne_zero hij a⟩ : {c : ℂ // c ≠ 0})) :=
      funext fun a => by rw [dif_pos (planeConfiguration_sub_ne_zero hij a)]
    rw [e0]
    refine isHomeomorph_iff_exists_inverse.2 ⟨mk.continuous.prodMk ((continuous_planeConfiguration_apply i).prodMk
      (((continuous_planeConfiguration_apply j).sub (continuous_planeConfiguration_apply i)).subtype_mk _)),
      fun q => ⟨fun k => q.2.2.1 / (w - z) * ((s q.1).1 k - z) + q.2.1, fun k l e =>
        (s q.1).2 (sub_left_injective (mul_left_cancel₀ (div_ne_zero q.2.2.2 hwz)
          (add_right_cancel e)))⟩, ?_, ?_, ?_⟩
    · intro a
      refine Subtype.ext (funext fun k => ?_)
      have := planeConfiguration_sub_ne_zero hij a
      show (a.1 j - a.1 i) / (w - z) * ((s (mk a)).1 k - z) + a.1 i = a.1 k
      rw [hf]; field_simp; ring
    · rintro ⟨x, u, c, hc⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
      · refine Eq.trans (Quotient.sound (s := affineSetoid I) (a := s x)
          ⟨c / (w - z), u - c / (w - z) * z, div_ne_zero hc hwz, fun k => ?_⟩).symm (hs x).1
        show c / (w - z) * ((s x).1 k - z) + u = _
        ring
      · show c / (w - z) * ((s x).1 i - z) + u = u
        rw [(hs x).2.1]; ring
      · show (c / (w - z) * ((s x).1 j - z) + u) - (c / (w - z) * ((s x).1 i - z) + u) = c
        rw [(hs x).2.1, (hs x).2.2, div_mul_cancel₀ _ hwz]; ring
    · refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
      exact (((continuous_subtype_val.comp continuous_snd.snd).div_const _).mul
        (((continuous_planeConfiguration_apply k).comp (s.continuous.comp continuous_fst)).sub continuous_const)).add
        continuous_snd.fst

end PadicSections.GrothendieckTeichmullerTheory.T
