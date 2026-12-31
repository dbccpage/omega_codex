import Gln.ArtinConjecture.GaloisFields.LFunctions.LineShift.RegularFactor
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourShiftStep
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)
variable {M : Set B.Form} {m : ℕ} (π : Fin m → B.Form) {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}
variable {π0 : B.Form} {z0 : ℂ} {bb : Fr mt}

lemma line_t (F : Fix W c i M π S mt bb π0 z0) (Φ : List (Ptc B) → ℂ) (b : ℝ) (hPhi : IsSymmetricBoundedOnStrip W c i Φ b)
    (hχ : Differentiable ℂ (W.χ c i)) (hR : ∑ a, B.rank (π a) ≤ c.R) (hRR : ArtinGalois.MeanValueIntermediateSteps.RectRes)
    (t : OtherUnmatchedIndex bb → ℝ) (ht : t ∈ Box' W c i π bb)
    (hinj : ∀ x ∈ CrossedPoleIndices W c i π bb t, ∀ x' ∈ CrossedPoleIndices W c i π bb t, ArtinGalois.ContourResidueClaims.ext bb t x = ArtinGalois.ContourResidueClaims.ext bb t x' → x = x')
    (hedge : ∀ x ∈ CrossedPoleIndices W c i π bb t, ArtinGalois.ContourResidueClaims.ext bb t x - z0.im ≠ 3 * W.H c i ∧
      ArtinGalois.ContourResidueClaims.ext bb t x - z0.im ≠ -(3 * W.H c i)) :
    (∫ τ in (-(3 * W.H c i))..(3 * W.H c i), gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t (((W.ι i : ℝ) : ℂ) + τ * I)) -
        (∫ τ in (-(3 * W.H c i))..(3 * W.H c i),
          gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t (((W.ι i + dl W i : ℝ) : ℂ) + τ * I)) =
      -(2 * Real.pi : ℂ) * ∑ a ∈ CrossedPoleIndices W c i π bb t, CrossedPoleResidue W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t a +
        HorizontalSegmentsTerm W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t := by
  set g := gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t with hg
  set X := xs W i S mt (ArtinGalois.ContourResidueClaims.ext bb t) with hX
  set C := CrossedPoleIndices W c i π bb t with hC
  set G := RegularIntegrandFactor W c i π Φ bb X C π0 z0 with hG
  set q : Fr mt → ℂ := fun x => X x - z0 with hq
  have hH := F.N.H1
  have hqinj : Set.InjOn q C := by
    intro x hx x' hx' h
    apply hinj x hx x' hx'
    have := congrArg Complex.im h
    simpa [hq, hX, im_xs_ext] using this
  set Z := C.image q with hZ
  have hprodZ : ∀ s, ∏ w ∈ Z, (s - w) = ∏ x ∈ C, (s - q x) := fun s => Finset.prod_image hqinj
  have hgF : ∀ s, g s = G s / ∏ w ∈ Z, (s - w) := by
    intro s; rw [hprodZ]; exact g_div W c i π F Φ b hPhi t ht s
  have hInR : ∀ z : ℂ, W.ι i ≤ z.re ∧ z.re ≤ W.ι i + dl W i ∧ -(3 * W.H c i) ≤ z.im ∧ z.im ≤ 3 * W.H c i →
      InR W c i z := fun z hz => ⟨hz.1, hz.2.1, abs_le.2 ⟨hz.2.2.1, hz.2.2.2⟩⟩
  have hAn : AnalyticOnNhd ℂ G {z | W.ι i ≤ z.re ∧ z.re ≤ W.ι i + dl W i ∧ -(3 * W.H c i) ≤ z.im ∧
      z.im ≤ 3 * W.H c i} := fun z hz => analyticAt_regularFactor W c i π F Φ b hPhi hχ hR t ht z (hInR z hz)
  have hqx : ∀ x ∈ C, W.ι i < (q x).re ∧ (q x).re < W.ι i + dl W i ∧ -(3 * W.H c i) < (q x).im ∧
      (q x).im < 3 * W.H c i := by
    intro x hx
    obtain ⟨_, hxS, hzc, _, _⟩ := e1 W c i F t ht x hx
    have hre : (q x).re = W.ι i - z0.re := by simp [hq, hX, re_xs_ext_of_notMem W i bb t x hxS]
    have him : (q x).im = ArtinGalois.ContourResidueClaims.ext bb t x - z0.im := by simp [hq, hX, im_xs_ext]
    have hc3 : |ArtinGalois.ContourResidueClaims.ext bb t x - z0.im| ≤ 3 * W.H c i := by
      have := hx; simp only [hC, CrossedPoleIndices, Finset.mem_filter, Finset.mem_univ, true_and] at this
      rw [hzc] at this; exact this.2.2
    have h5 := F.Z.cp.2.2.2.2.1
    have hd5 := F.N.d5
    obtain ⟨e3, e4⟩ := hedge x hx
    rw [hre, him]
    refine ⟨by linarith [F.Z.reneg], by linarith, ?_, ?_⟩
    · exact lt_of_le_of_ne (abs_le.1 hc3).1 (Ne.symm e4)
    · exact lt_of_le_of_ne (abs_le.1 hc3).2 e3
  have hint : ∀ w ∈ Z, W.ι i < w.re ∧ w.re < W.ι i + dl W i ∧ -(3 * W.H c i) < w.im ∧ w.im < 3 * W.H c i := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    exact hqx x hx
  have E := hRR G (W.ι i) (W.ι i + dl W i) (-(3 * W.H c i)) (3 * W.H c i) Z (by linarith [F.N.dpos])
    (by linarith) hAn hint
  simp only [← hgF] at E
  have hres : ∀ x ∈ C, CrossedPoleResidue W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t x =
      G (q x) / ∏ x' ∈ C.erase x, (q x - q x') := by
    intro x hx
    obtain ⟨_, _, hzc, _, _⟩ := e1 W c i F t ht x hx
    unfold CrossedPoleResidue
    rw [hzc]
    apply Tendsto.limUnder_eq
    have hden : ∏ x' ∈ C.erase x, (q x - q x') ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro x' hx' h
      exact (Finset.ne_of_mem_erase hx') (hqinj hx (Finset.mem_of_mem_erase hx') (sub_eq_zero.1 h)).symm
    have hcont : ContinuousAt (fun s => G s / ∏ x' ∈ C.erase x, (s - q x')) (q x) := by
      have hG : ContinuousAt G (q x) := (hAn _ (by
        obtain ⟨a1, a2, a3, a4⟩ := hqx x hx
        exact ⟨a1.le, a2.le, a3.le, a4.le⟩)).continuousAt
      exact hG.div (by fun_prop) hden
    have ht1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {q x}ᶜ))
    refine ht1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s - q x ≠ 0 := sub_ne_zero.2 hs
    show G s / ∏ x' ∈ C.erase x, (s - q x') = (s - q x) * g s
    rw [hgF, hprodZ, ← Finset.mul_prod_erase C (fun x' => s - q x') hx]
    field_simp
  have hsum : ∑ w ∈ Z, G w / ∏ w' ∈ Z.erase w, (w - w') =
      ∑ x ∈ C, CrossedPoleResidue W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t x := by
    rw [hZ, Finset.sum_image hqinj]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hres x hx]
    congr 1
    have : (C.image q).erase (q x) = (C.erase x).image q := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hw, y, hy, rfl⟩
        exact ⟨y, ⟨fun h => hw (by rw [h]), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyx, hy⟩, rfl⟩
        exact ⟨fun h => hyx (hqinj hy hx h), y, hy, rfl⟩
    rw [this, Finset.prod_image (fun y hy y' hy' h => hqinj (Finset.mem_of_mem_erase hy) (Finset.mem_of_mem_erase hy') h)]
  rw [hsum] at E
  unfold HorizontalSegmentsTerm
  rw [← hg]
  linear_combination I * E + ((∫ τ in (-(3 * W.H c i))..(3 * W.H c i), g (((W.ι i : ℝ) : ℂ) + τ * I)) -
    (∫ τ in (-(3 * W.H c i))..(3 * W.H c i), g (((W.ι i + dl W i : ℝ) : ℂ) + τ * I)) +
    2 * Real.pi * ∑ x ∈ C, CrossedPoleResidue W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t x) * Complex.I_sq

end ArtinGaloisProofs.ContourShiftStep
