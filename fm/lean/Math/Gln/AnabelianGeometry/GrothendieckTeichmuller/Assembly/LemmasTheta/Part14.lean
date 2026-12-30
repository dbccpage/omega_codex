import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
open PadicSections.GrothendieckTeichmullerTheory.X PadicSections.GrothendieckTeichmullerTheory.Y

theorem rad_surj (H : T.HomotopyStatement) {X : Type} [TopologicalSpace X] (c : X → Prop)
    (F : C(unitInterval × X, X)) (h0 : ∀ z, F (0, z) = z) (h1 : ∀ z, c (F (1, z)))
    (hf : ∀ s z, c z → F (s, z) = z) (x y : Subtype c) :
    Set.SurjOn (profinitePathMap ⟨Subtype.val, continuous_subtype_val⟩) (P x y) (P x.1 y.1) := by
  intro p hp
  let ρ : C(X, Subtype c) := ⟨fun z => ⟨F (1, z), h1 z⟩, by fun_prop⟩
  let v : C(Subtype c, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have e : ∀ x : Subtype c, ρ x.1 = x := fun x => Subtype.ext (hf 1 _ x.2)
  have hm := P.map ρ hp
  rw [e, e] at hm
  refine ⟨_, hm, ?_⟩
  let K : (ContinuousMap.id X).Homotopy (v.comp ρ) := ⟨F, h0, fun _ => rfl⟩
  have := (H X X (.id X) (v.comp ρ) K x.1 y.1).2 p hp
  rw [cls_congr (K.evalAt x.1) (Path.refl x.1) (fun s => hf s _ x.2),
    cls_congr (K.evalAt y.1) (Path.refl y.1) (fun s => hf s _ y.2),
    cls_refl, cls_refl, mul_one, one_mul, gmap_id_apply, profinitePathMap_comp] at this
  exact this

section
variable {I : Type} [Fintype I] (a : I → ℂ) (r : I → ℝ) (R : ℝ)

def displacementToRegion (z : ℂ) : ℂ :=
  ∑ i, (max 0 (r i - ‖z - a i‖) / ‖z - a i‖) • (z - a i) + (R / max R ‖z‖ - 1) • z

theorem rad_far {R : ℝ} {z : ℂ} (h : ‖z‖ ≤ R) : (R / max R ‖z‖ - 1) • z = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  · have : 0 < R := (norm_pos_iff.2 hz).trans_le h
    rw [max_eq_left h, div_self this.ne', sub_self, zero_smul]

omit [Fintype I] in
theorem rad_near {i : I} {z : ℂ} (h : r i ≤ ‖z - a i‖) :
    (max 0 (r i - ‖z - a i‖) / ‖z - a i‖) • (z - a i) = 0 := by
  rw [max_eq_left (by linarith), zero_div, zero_smul]

theorem rad_zero {z : ℂ} (h : ‖z‖ ≤ R) (h' : ∀ i, r i ≤ ‖z - a i‖) : displacementToRegion a r R z = 0 := by
  rw [displacementToRegion, rad_far h, Finset.sum_eq_zero fun i _ => rad_near a r (h' i), add_zero]

theorem rad_norm {v : ℂ} {t s : ℝ} (hv : 0 < ‖v‖) (ht : 0 ≤ t) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ‖v + s • (t / ‖v‖ - 1) • v‖ = (1 - s) * ‖v‖ + s * t := by
  have e : v + s • (t / ‖v‖ - 1) • v = ((1 - s) + s * (t / ‖v‖)) • v := by module
  have : 0 ≤ 1 - s := by linarith
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem rad_key (hR : 0 ≤ R) (h0 : ∀ i, 0 ≤ r i) (hd : ∀ i j, i ≠ j → r i + r j < ‖a i - a j‖)
    (hb : ∀ i, ‖a i‖ + r i < R) {z : ℂ} (hz : z ∉ Set.range a) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    z + s • displacementToRegion a r R z ∉ Set.range a ∧ (s = 1 → ‖z + s • displacementToRegion a r R z‖ ≤ R ∧
      ∀ i, r i ≤ ‖z + s • displacementToRegion a r R z - a i‖) := by
  have hin : ∀ w i, ‖w - a i‖ ≤ r i → ‖w‖ < R ∧ ∀ j, j ≠ i → r j < ‖w - a j‖ := fun w i h =>
    ⟨by linarith [norm_sub_norm_le w (a i), hb i], fun j hj => by
      have := norm_sub_le (w - a i) (w - a j)
      rw [sub_sub_sub_cancel_left] at this
      linarith [hd j i hj]⟩
  by_cases hA : ∃ i, ‖z - a i‖ < r i
  · obtain ⟨i, hi⟩ := hA
    have hn : 0 < ‖z - a i‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hz ⟨i, e.symm⟩)
    obtain ⟨k1, k2⟩ := hin z i hi.le
    have e : displacementToRegion a r R z = (r i / ‖z - a i‖ - 1) • (z - a i) := by
      rw [displacementToRegion, rad_far k1.le, add_zero, Finset.sum_eq_single i
        (fun j _ hj => rad_near a r (k2 j hj).le) (by simp), max_eq_right (by linarith),
        sub_div, div_self hn.ne']
    have n := rad_norm hn (h0 i) s0 s1
    rw [← e, ← add_sub_right_comm] at n
    generalize z + s • displacementToRegion a r R z = w at n ⊢
    obtain ⟨m1, m2⟩ := hin w i (by nlinarith)
    refine ⟨?_, fun h => ⟨m1.le, fun j => ?_⟩⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj
        rw [sub_self, norm_zero] at n
        nlinarith
      · have := m2 j hj
        rw [sub_self, norm_zero] at this
        linarith [h0 j]
    · by_cases hj : j = i
      · subst hj h; rw [n]; simp
      · exact (m2 j hj).le
  · have hA' : ∀ i, r i ≤ ‖z - a i‖ := fun i => not_lt.1 fun h => hA ⟨i, h⟩
    rcases le_or_gt ‖z‖ R with hB | hB
    · rw [rad_zero a r R hB hA', smul_zero, add_zero]
      exact ⟨hz, fun _ => ⟨hB, hA'⟩⟩
    · have e : displacementToRegion a r R z = (R / ‖z‖ - 1) • z := by
        rw [displacementToRegion, Finset.sum_eq_zero fun i _ => rad_near a r (hA' i), zero_add, max_eq_right hB.le]
      have n := rad_norm (hR.trans_lt hB) hR s0 s1
      rw [← e] at n
      generalize z + s • displacementToRegion a r R z = w at n ⊢
      have m : R ≤ ‖w‖ := by nlinarith
      refine ⟨?_, fun h => ⟨?_, fun j => ?_⟩⟩
      · rintro ⟨j, rfl⟩
        linarith [hb j, h0 j]
      · subst h; rw [n]; simp
      · exact not_lt.1 fun k => not_lt.2 m (hin w j k.le).1

theorem rad_cont (hR : 0 ≤ R) :
    Continuous fun z : {z : ℂ // z ∉ Set.range a} => displacementToRegion a r R z.1 := by
  have k1 : ∀ i, Continuous fun z : {z : ℂ // z ∉ Set.range a} =>
      max 0 (r i - ‖z.1 - a i‖) / ‖z.1 - a i‖ := fun i =>
    Continuous.div₀ (by fun_prop) (by fun_prop) fun z =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun e => z.2 ⟨i, e.symm⟩)
  have k2 : Continuous fun z : {z : ℂ // z ∉ Set.range a} => R / max R ‖z.1‖ := by
    rcases hR.eq_or_lt with rfl | h
    · simpa using continuous_const
    · exact Continuous.div₀ (by fun_prop) (by fun_prop)
        fun z => (h.trans_le (le_max_left _ _)).ne'
  exact (continuous_finsetSum _ fun i _ =>
    (k1 i).smul (continuous_subtype_val.sub continuous_const)).add
    ((k2.sub continuous_const).smul continuous_subtype_val)
end

theorem rad_of (h : AssemblyPremises) : DiscComplementGroup := by
  intro I _ a r R h0 hd hb x y
  have := Fintype.ofFinite I
  have hR : 0 ≤ R := (norm_nonneg _).trans x.2.1
  have hc := rad_cont a.1 r R hR
  refine rad_surj h.lib.ta.homotopy_holds _ ⟨fun q => ⟨q.2.1 + (q.1 : ℝ) • displacementToRegion a.1 r R q.2.1,
    (rad_key a.1 r R hR h0 hd hb q.2.2 q.1.2.1 q.1.2.2).1⟩, ?_⟩ (fun z => ?_) (fun z => ?_)
    (fun s z hz => ?_) x y
  · exact ((continuous_subtype_val.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul (hc.comp continuous_snd))).subtype_mk _
  · exact Subtype.ext (by simp)
  · exact (rad_key a.1 r R hR h0 hd hb z.2 zero_le_one le_rfl).2 rfl
  · exact Subtype.ext (by simp [rad_zero a.1 r R hz.1 hz.2])
end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
end
