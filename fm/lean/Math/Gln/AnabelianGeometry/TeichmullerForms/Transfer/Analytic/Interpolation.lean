import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.AffineExtension
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Set
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F]

theorem Interpolation.exists_affine_neighbourhood {X : IntermediateField Qbar F} {t w : Set F} {s : F} {z₀ : Point F}
    (ht : IsLinearSystem X t) (hs : z₀.InChart t s) (hw : w.Finite) (h : w ⊆ z₀.stalk X t) :
    ∃ u, IsLinearSystem X u ∧ (∀ j ∈ t, j / s ∈ u) ∧ u ⊆ z₀.ring ∧
      ∀ z : Point F, u ⊆ z.ring → u ⊆ z.stalk X t ∧ w ⊆ z.stalk X t := by
  obtain ⟨b, hb, h0, hbw⟩ := hs.exists_denominator ht hw h
  have hb0 := z₀.ne_zero_of_value_ne_zero h0
  refine ⟨insert b⁻¹ ((· / s) '' t), ⟨(ht.finite.image _).insert _, insert_nonempty _ _,
    by simp [hb0.symm, ht.ne_zero hs.1, ht.zero_notMem],
    insert_subset (inv_mem (mem_chart.1 hb).1) (image_subset_iff.2 fun j hj => (div_mem_chart ht hs.1 hj).1)⟩,
    fun j hj => .inr ⟨j, hj, rfl⟩, insert_subset (z₀.inv_mem h0) (image_subset_iff.2 hs.2), fun z hz => ?_⟩
  have hzs : z.InChart t s := ⟨hs.1, fun j hj => hz (.inr ⟨j, hj, rfl⟩)⟩
  have hzb := z.value_ne_zero_iff.2 ⟨hb0, hzs.chart_le hb, hz (.inl rfl)⟩
  exact ⟨insert_subset (Point.inv_mem_stalk (hzs.mem_stalk hb) hzb)
    (image_subset_iff.2 fun j hj => hzs.mem_stalk (div_mem_chart ht hs.1 hj)), fun f hf => ⟨s, hzs, b, hb, hzb, hbw f hf⟩⟩

open Interpolation in
theorem exists_interpolation_of_near (T : Tower p F) {z₀ : Point F} (hz₀ : z₀ ∈ T.interior) {r : ℝ} (hr : 0 < r) :
    ∃ (u : Set F) (c : ℝ), u.Finite ∧ z₀ ∈ T.domain u ∧ T.domain u ⊆ T.interior ∧
      ∀ (ι : Qbar →+* ℂ) (Z : IntermediateField Qbar F), Z.FG → T.X ≤ Z → ∀ S : Finset (Point F), ↑S ⊆ T.domain u →
        (S : Set (Point F)).Pairwise (fun z z' => ¬ Point.SameCentre Z T.t z z') →
        (∀ z ∈ S, ∀ z' ∈ S, Near ι Z T.t r z z' → Point.SameCentre T.X T.t z z') →
        ∀ a : Point F → Qbar, ∑ z ∈ S, ‖ι (a z)‖ ^ 2 ≤ 1 →
          ∃ f ∈ Z, Dominated (NumberField.place ι) u c f ∧ ∀ z ∈ S, z f = a z := by
  have ht := T.isLinearSystem
  obtain ⟨s, hs⟩ := ht.exists_inChart z₀
  have hs0 := ht.ne_zero hs.1
  obtain ⟨d, C₀, -⟩ := T.isSmoothLevel.exists_coordinates
  obtain ⟨C, hC, hx⟩ := T.exists_isEtaleAt C₀ hs
  obtain ⟨w, hw, hzw, hetale⟩ := hC.exists_finite ht T.fg
  obtain ⟨w', hw', hzw', hint⟩ := T.exists_domain_subset hz₀
  obtain ⟨u, hu, htu, hu₀, hstalk⟩ := exists_affine_neighbourhood ht hs (hw.union hw') (union_subset hzw hzw')
  simp only [union_subset_iff] at hstalk
  have h1 : 1 ∈ u := div_self hs0 ▸ htu s hs.1
  have hxu i : C.x i ∈ u := mul_div_cancel_right₀ (C.x i) hs0 ▸ htu _ (hx i)
  have hmem {Z f} : f ∈ chart Z u 1 ↔ f ∈ Z ∧ ∀ z : Point F, u ⊆ z.ring → f ∈ z.ring := by
    simp [mem_chart_iff hu.finite h1, Point.InChart, h1, subset_def]
  have huR {Z} (hZ : T.X ≤ Z) : u ⊆ chart Z u 1 := fun f hf => hmem.2 ⟨hZ (hu.subset hf), fun z hz => hz hf⟩
  have hreg {Z f} (hZ : T.X ≤ Z) (hf : f ∈ chart Z u 1) {z : Point F} (hz : u ⊆ z.ring) : f ∈ z.stalk Z T.t :=
    (Point.mem_stalk_iff_forall (ht.mono hZ)).2 ⟨hf.1, fun z' h => (hmem.1 hf).2 z'
      ((hstalk z hz).1.trans ((Point.sameCentre_iff_stalk_subset ht).1 (h.mono hZ)))⟩
  have hD {Z} (hZ : T.X ≤ Z) i f (hf : f ∈ chart Z u 1) : C.D i f ∈ chart Z u 1 :=
    hmem.2 ⟨C.D_mem (fun i => hZ (hu.subset (hxu i))) i hf.1, fun z hz => Point.mem_ring_of_mem_stalk
      ((((T.isUnramified_top (hint (hstalk z hz).2.2)).mono le_rfl le_top).isEtaleAt ht hZ
        (hetale z (hstalk z hz).2.1)).D_mem i f (hreg hZ hf hz))⟩
  let model Z (hfg : Z.FG) (hZ : T.X ≤ Z) : AffineModel C :=
    ⟨chart Z u 1, chart_fg (hu.mono hZ) h1 hfg, fun i => huR hZ (hxu i), hD hZ⟩
  have := ht.finite.fintype
  obtain ⟨c, hc, n, hn, H⟩ := exists_affine_interpolates (C := C) (J := T.t)
    ⟨fun j => j / s, fun _ _ h => Subtype.ext ((div_left_inj' hs0).1 h)⟩ (o := ⟨s, hs.1⟩) (x := fun i => ⟨_, hx i⟩)
    (div_self hs0) (fun i => (mul_div_cancel_right₀ _ hs0).symm) hu (fun j => htu j j.2)
    (fun f hf i => hD le_rfl i f (huR le_rfl hf)) hr
  have hdom {z} (hz : z ∈ T.domain (u ^ n)) : u ⊆ z.ring := fun f hf =>
    Point.mem_ring_of_mem_stalk (hz (subset_pow h1 hn hf))
  refine ⟨u ^ n, c + 1 + 1, (hu.pow n).finite,
    fun f hf => hreg le_rfl (pow_subset_ring (R := model _ T.fg le_rfl) (huR le_rfl) n hf) hu₀,
    fun z hz => hint (hstalk z (hdom hz)).2.2, fun ι Z hfg hZ S hS hdistinct hnear a ha => ?_⟩
  let R := model Z hfg hZ
  have comp_eq_chart {z : Point F} (hz : u ⊆ z.ring) : z.InChart T.t s := ⟨hs.1, fun j hj => hz (htu j hj)⟩
  have hR : chart Z T.t s ≤ R.ring := fun f hf => hmem.2 ⟨hf.1, fun z hz => (comp_eq_chart hz).chart_le hf⟩
  have hSR (z : S) : R.ring ≤ z.1.subalgebra := fun f hf => (hmem.1 hf).2 z (hdom (hS z.2))
  have hi : Function.Injective fun z : S => point ι z.1 (hSR z) := fun z z' h =>
    Subtype.ext <| hdistinct.eq z.2 z'.2 <| not_not.2 ⟨s, comp_eq_chart (hdom (hS z.2)), comp_eq_chart (hdom (hS z'.2)),
      fun f hf => ι.injective (by simpa only [value_point _ _ (hR hf)] using congrArg (value f) h)⟩
  obtain ⟨f, hf, hd, hfa⟩ := by
    refine (H ι R (huR hZ) fun f hf => (Point.isIntegral_iff hu.finite).2 (hmem.1 hf).2).exists_section (Z := Z) hc
      (hu.pow n) (pow_subset_ring (huR hZ) n) (fun f hf => hf.1) Subtype.val hSR hi ?_ (fun z => a z)
      ((S.sum_coe_sort _).trans_le ha)
    refine Finset.forall_mem_map.2 fun z _ => Finset.forall_mem_map.2 fun z' _ k V hk hV h h' hclose => funext fun j => ?_
    have he := (hnear z z.2 z' z'.2 (near_of_close (hz := hSR z) (hz' := hSR z') (ht.mono hZ) hs.1 hR hk hV h h'
      hclose)).value_eq ht ((hstalk z (hdom (hS z.2))).1 (htu j j.2))
    have hj : j / s ∈ R.ring := huR hZ (htu j j.2)
    exact (value_point _ (hSR z) hj).trans ((congrArg ι he).trans (value_point _ (hSR z') hj).symm)
  exact ⟨f, hf, hd, fun z hz => hfa ⟨z, hz⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
