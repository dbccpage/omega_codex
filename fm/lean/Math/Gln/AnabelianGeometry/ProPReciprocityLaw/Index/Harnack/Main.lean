import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Harnack.Plane
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Harnack.Thick

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Metric Set MulAction

namespace Harnack
variable {z : ℂ} {L δ R N c : ℝ}

theorem abs_log_sub_le_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ t ↔ a ≤ Real.exp t * b ∧ b ≤ Real.exp t * a := by
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add, Real.log_le_iff_le_exp ha,
    Real.log_le_iff_le_exp hb, Real.exp_add, Real.exp_add, Real.exp_log ha, Real.exp_log hb]

theorem add_sum_min_le {ι : Type*} {S : Finset ι} {a b : ι → ℝ} {t : ℝ} (hc : 0 ≤ c) (ht : 1 ≤ t)
    (h : ∀ i ∈ S, a i ≤ t * b i) :
    c + ∑ i ∈ S, min (a i) c ≤ t * (c + ∑ i ∈ S, min (b i) c) := by
  have hle := le_mul_of_one_le_left hc ht
  rw [mul_add, Finset.mul_sum]
  refine add_le_add hle (Finset.sum_le_sum fun i hi => ?_)
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans ht)]
  exact min_le_min (h i hi) hle

theorem isAlmostSuperharmonic_add_sum_min {ι : Type*} {S : Finset ι} {f : ι → ℂ → ℝ} {F : ℂ → ℝ}
    (hc : 0 < c) (hδ : 0 ≤ δ) (hR : 0 < R) (hpos : ∀ i w, 0 < f i w) (hF₀ : ∀ w, 0 < F w)
    (hcont : ∀ i ∈ S, ContinuousOn (f i) (ball z R))
    (h : ∀ i ∈ S, IsAlmostSuperharmonic L δ (f i) z R)
    (hF : ∀ w ∈ ball z R, F w = c + ∑ i ∈ S, min (f i w) c) :
    IsAlmostSuperharmonic |L| δ F z R where
  abs_log_sub_le w hw := by
    have ht : 1 ≤ Real.exp (|L| * ‖w - z‖ / R) := Real.one_le_exp (by positivity)
    have key (i : ι) (hi : i ∈ S) := (abs_log_sub_le_iff (t := |L| * ‖w - z‖ / R) (hpos i w)
      (hpos i z)).1 (((h i hi).abs_log_sub_le w hw).trans (by gcongr; exact le_abs_self L))
    rw [abs_log_sub_le_iff (hF₀ w) (hF₀ z), hF z (mem_ball_self hR),
      hF w (closedBall_subset_ball (half_lt_self hR) hw)]
    exact ⟨add_sum_min_le hc.le ht fun i hi => (key i hi).1,
      add_sum_min_le hc.le ht fun i hi => (key i hi).2⟩
  circleAverage_le := by
    have hr := (half_pos hR).le
    have hsub := sphere_subset_ball (x := z) (half_lt_self hR)
    have hmin (i : ι) (hi : i ∈ S) : ContinuousOn (fun w => min (f i w) c) (sphere z (R / 2)) :=
      ((hcont i hi).mono hsub).inf continuousOn_const
    have hint (i : ι) (hi : i ∈ S) := (hmin i hi).circleIntegrable hr
    rw [Real.circleAverage_congr_sphere (f₂ := fun w => c + ∑ i ∈ S, min (f i w) c) (c := z)
        (R := R / 2) fun w hw => hF w (hsub (abs_of_nonneg hr ▸ hw)), hF z (mem_ball_self hR),
      Real.circleAverage_fun_add (circleIntegrable_const ..)
        ((continuousOn_finsetSum _ hmin).circleIntegrable hr),
      Real.circleAverage_const, Real.circleAverage_fun_sum hint]
    refine le_trans ?_ (add_sum_min_le hc.le (by linarith) fun i hi => (h i hi).circleAverage_le)
    gcongr with i hi
    exact le_min (Real.circleAverage_mono (hint i hi) (((hcont i hi).mono hsub).circleIntegrable hr)
      fun _ _ => min_le_left ..)
      (Real.circleAverage_mono_on_of_le_circle (hint i hi) fun _ _ => min_le_right ..)

variable {D : ℕ} {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X] (W : Covering D Γ X)
  {u : X → ℝ} {x y : X}

theorem exists_orbits (z : ℂ) : ∃ O : Finset (orbitRel.Quotient Γ X), O.card ≤ D ∧
    ∀ q, q ∈ O ↔ ∃ x, (W.proj x).val = z ∧ ⟦x⟧ = q := by
  classical
  by_cases hz : z ∈ W.punctures
  · exact ⟨∅, D.zero_le, fun q => iff_of_false (Finset.notMem_empty q)
      fun ⟨x, hx, _⟩ => (W.proj x).2 (hx ▸ hz)⟩
  obtain ⟨F, hcard, hF⟩ := W.exists_finset ⟨z, hz⟩
  refine ⟨{q ∈ F.image (Quotient.mk (orbitRel Γ X)) | ∃ x, (W.proj x).val = z ∧ ⟦x⟧ = q},
    (Finset.card_filter_le ..).trans (Finset.card_image_le.trans hcard), fun q => ?_⟩
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨x, hx, rfl⟩
  obtain ⟨γ, hγ⟩ := hF x (Subtype.ext hx)
  exact Finset.mem_image.2 ⟨_, hγ, Quotient.sound ⟨γ, rfl⟩⟩

def orbits (z : ℂ) : Finset (orbitRel.Quotient Γ X) := (exists_orbits W z).choose

theorem card_orbits_le (z : ℂ) : (orbits W z).card ≤ D := (exists_orbits W z).choose_spec.1

theorem mem_orbits {q : orbitRel.Quotient Γ X} :
    q ∈ orbits W z ↔ ∃ x, (W.proj x).val = z ∧ ⟦x⟧ = q := (exists_orbits W z).choose_spec.2 q

omit [TopologicalSpace X] in
theorem apply_out (hinv : ∀ (γ : Γ) x, u (γ • x) = u x) (x : X) :
    u (⟦x⟧ : orbitRel.Quotient Γ X).out = u x := by
  obtain ⟨γ, hγ⟩ := Quotient.mk_out (s := orbitRel Γ X) x
  rw [← hγ, hinv]

theorem exists_sections (hR : 0 < R) (hZ : ∀ w ∈ ball z R, w ∉ W.punctures) :
    ∃ s : orbitRel.Quotient Γ X → ℂ → X, (∀ q ∈ orbits W z, W.IsDisc z R (s q)) ∧
      ∀ w ∈ ball z R,
        BijOn (fun q => (⟦s q w⟧ : orbitRel.Quotient Γ X)) (orbits W z) (orbits W w) := by
  have := W.connectedSpace
  have hz := mem_ball_self (x := z) hR
  have hex : ∀ q ∈ orbits W z, ∃ s, W.IsDisc z R s ∧ ⟦s z⟧ = q := fun q hq => by
    obtain ⟨x, rfl, rfl⟩ := (mem_orbits W).1 hq
    exact (W.exists_isDisc hZ x hz).imp fun s hs => ⟨hs.1, by rw [hs.2]⟩
  choose! s hs hsz using hex
  have key {s s' : ℂ → X} {v w : ℂ} (h : W.IsDisc z R s) (h' : W.IsDisc z R s') (hv : v ∈ ball z R)
      (hw : w ∈ ball z R) (he : (⟦s v⟧ : orbitRel.Quotient Γ X) = ⟦s' v⟧) :
      (⟦s w⟧ : orbitRel.Quotient Γ X) = ⟦s' w⟧ := by
    obtain ⟨γ, hγ⟩ := Quotient.exact he
    exact Quotient.sound ⟨γ, (h'.smul γ).eqOn h hv hγ hw⟩
  refine ⟨s, hs, fun w hw => ⟨fun q hq => (mem_orbits W).2 ⟨_, (hs q hq).2.2 w hw, rfl⟩,
    fun q hq q' hq' he => ?_, fun q hq => ?_⟩⟩
  · exact (hsz q hq).symm.trans ((key (hs q hq) (hs q' hq') hw hz he).trans (hsz q' hq'))
  obtain ⟨x, rfl, rfl⟩ := (mem_orbits W).1 hq
  obtain ⟨t, ht, htx⟩ := W.exists_isDisc hZ x hw
  have hmem := (mem_orbits W).2 ⟨_, ht.2.2 z hz, rfl⟩
  exact ⟨_, hmem, (key (hs _ hmem) ht hz hw (hsz _ hmem)).trans (by rw [htx])⟩

def truncatedSum (u : X → ℝ) (c : ℝ) (z : ℂ) : ℝ := c + ∑ q ∈ orbits W z, min (u q.out) c

theorem truncatedSum_le (hc : 0 ≤ c) : truncatedSum W u c z ≤ (D + 1) * c := by
  grw [truncatedSum, Finset.sum_le_card_nsmul _ _ c fun _ _ => min_le_right .., nsmul_eq_mul,
    card_orbits_le]
  linarith

theorem isAlmostSuperharmonicOff_truncatedSum (hpos : ∀ x, 0 < u x)
    (hinv : ∀ (γ : Γ) x, u (γ • x) = u x)
    (hu : ∀ z R s, W.IsDisc z R s → IsAlmostSuperharmonic L δ (u ∘ s) z R) (hδ : 0 ≤ δ)
    (hc : 0 < c) : IsAlmostSuperharmonicOff W.punctures |L| δ (truncatedSum W u c) := by
  have hF (z : ℂ) : 0 < truncatedSum W u c z :=
    add_pos_of_pos_of_nonneg hc (Finset.sum_nonneg fun q _ => le_min (hpos _).le hc.le)
  refine ⟨hF, fun z R hR hZ => ?_⟩
  obtain ⟨s, hs, hbij⟩ := exists_sections W hR hZ
  refine isAlmostSuperharmonic_add_sum_min (S := orbits W z) (f := fun q => u ∘ s q) hc hδ hR
    (fun _ _ => hpos _) hF
    (fun q hq => (W.continuous_of_isAlmostSuperharmonic hpos hu).comp_continuousOn (hs q hq).2.1)
    (fun q hq => hu _ _ _ (hs q hq)) fun w hw => ?_
  rw [truncatedSum, add_right_inj, eq_comm]
  exact Finset.sum_nbij _ (hbij w hw).1 (hbij w hw).2.1 (hbij w hw).2.2 fun q _ => by
    rw [apply_out hinv, Function.comp_apply]

theorem sub_le_of_mem_thick {F : ℂ → ℝ} (hF : IsAlmostSuperharmonicOff W.punctures L (N ^ 14)⁻¹ F)
    (hL : 0 ≤ L) (hN : D + 4 ≤ N) (hx : x ∈ W.thick) (hy : y ∈ W.thick) :
    F (W.proj x) - F (W.proj y) ≤ (2 * L + 4) / N * F (W.proj x) := by
  have hexp : (2 : ℝ) ^ (D + 2) * 2 ≤ Real.exp N :=
    calc _ = (2 : ℝ) ^ (D + 3) := by ring
      _ ≤ Real.exp 1 ^ (D + 3) := by gcongr; linarith [Real.add_one_le_exp 1]
      _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; linarith
  have h₀ : (0 : ℝ) < 2 ^ (D + 2) := by positivity
  have h₁ : (2 : ℝ) ^ D ≤ 2 ^ (D + 2) := pow_le_pow_right₀ one_le_two (by omega)
  have hinv : (Real.exp N)⁻¹ ≤ (2 ^ (D + 2))⁻¹ := inv_anti₀ h₀ (by linarith)
  exact hF.sub_le hL (by linarith [D.cast_nonneg (α := ℝ)]) (by grw [W.card_le]; linarith)
    (fun a ha => (norm_sub_le ..).trans (by linarith [hx.1, W.norm_le a ha]))
    (fun a ha => hinv.trans (hx.2 a ha)) (fun a ha => hinv.trans (hy.2 a ha))
    ((norm_sub_le ..).trans (by linarith [hx.1, hy.1]))

theorem truncatedSum_secondDifference (u : X → ℝ) (c : ℝ) {h : ℝ} (hh : 0 ≤ h) (z : ℂ) :
    2 * truncatedSum W u c z - truncatedSum W u (c - h) z - truncatedSum W u (c + h) z =
      ∑ q ∈ orbits W z, max 0 (h - |u q.out - c|) := by
  have (v : ℝ) : max 0 (h - |v - c|) = 2 * min v c - min v (c - h) - min v (c + h) := by grind
  simp only [this, truncatedSum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem exists_gap {ι : Type*} {S : Finset ι} (hS : S.card ≤ D) (v : ι → ℝ) (a : ℝ) {h : ℝ}
    (hh : 0 < h) : ∃ c, a + h ≤ c ∧ c + h ≤ a + 2 * (D + 1) * h ∧ ∀ i ∈ S, h ≤ |v i - c| := by
  obtain ⟨k, hk, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S.image fun i => ⌊(v i - a) / (2 * h)⌋₊) (t := Finset.range (D + 1))
    (Finset.card_image_le.trans_lt (by simpa using hS))
  have hkD : (k : ℝ) ≤ D := by simpa using hk
  refine ⟨a + (2 * k + 1) * h, by nlinarith [k.cast_nonneg (α := ℝ)], by nlinarith,
    fun i hi => le_of_not_gt fun hlt => hnot (Finset.mem_image.2 ⟨i, hi, ?_⟩)⟩
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hlt
  exact Nat.floor_eq_on_Ico _ _
    ⟨(le_div_iff₀ (by linarith)).2 (by linarith), (div_lt_iff₀ (by linarith)).2 (by linarith)⟩

theorem le_of_truncatedSum {θ : ℝ} (hD : 1 ≤ (D : ℝ)) (hθ₀ : 0 ≤ θ)
    (hθ : 16 * D * (D + 1) * θ < 1) (hpos : 0 < u y) (hinv : ∀ (γ : Γ) x, u (γ • x) = u x)
    (hcont : Continuous u) (hF : ∀ c > 0, ∀ x ∈ W.thick, ∀ y ∈ W.thick,
      truncatedSum W u c (W.proj x) - truncatedSum W u c (W.proj y) ≤ θ * c)
    (hx : x ∈ W.thick) (hy : y ∈ W.thick) : u x ≤ (1 + (D : ℝ)⁻¹) * u y := by
  have hD₀ : (0 : ℝ) < D := by linarith
  obtain ⟨h, hh, hy₀⟩ : ∃ h > 0, u y = 2 * D * (D + 1) * h :=
    ⟨u y / (2 * D * (D + 1)), by positivity, by field_simp⟩
  have hstep : 2 * (D + 1) * h = (D : ℝ)⁻¹ * u y := by rw [hy₀]; field_simp
  obtain ⟨c, hc, hc', hgap⟩ := exists_gap (card_orbits_le W (W.proj y)) (u ·.out) (u y) hh
  by_contra! hlt
  obtain ⟨w, hw, hwc⟩ := (thickPartConnected D Γ X W).2.intermediate_value hy hx hcont.continuousOn
    (show c ∈ Icc (u y) (u x) from ⟨by linarith, by linarith⟩)
  have h₁ := (truncatedSum_secondDifference W u c hh.le (W.proj y)).trans
    (Finset.sum_eq_zero fun q hq => max_eq_left (sub_nonpos.2 (hgap q hq)))
  have h₂ := (Finset.single_le_sum (f := fun q : orbitRel.Quotient Γ X => max 0 (h - |u q.out - c|))
    (fun _ _ => le_max_left ..) ((mem_orbits W).2 ⟨w, rfl, rfl⟩)).trans_eq
    (truncatedSum_secondDifference W u c hh.le (W.proj w)).symm
  simp only [apply_out hinv, hwc, sub_self, abs_zero, sub_zero, max_eq_right hh.le] at h₂
  have hc₂ : c ≤ 4 * D * (D + 1) * h := by
    linarith [mul_le_of_le_one_left hpos.le (inv_le_one_of_one_le₀ hD)]
  linarith [hF c (by linarith) w hw y hy, hF (c - h) (by linarith) y hy w hw,
    hF (c + h) (by linarith) y hy w hw, mul_le_mul_of_nonneg_left hc₂ hθ₀,
    mul_lt_mul_of_pos_right hθ hh]

end Harnack

open Harnack in
theorem harnackInequality : HarnackInequality := by
  intro L
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (64 * (2 * |L| + 4)) one_lt_two
  refine ⟨(k + 3) * 14, fun D Γ X _ _ _ W u hD hpos hinv hu x hx y hy => ?_⟩
  have hD₂ : (2 : ℝ) ≤ D := mod_cast hD
  have hN : 16 * D * (D + 1) * ((2 * |L| + 4) * (D + 1)) < (D : ℝ) ^ (k + 3) :=
    calc _ ≤ 16 * (D : ℝ) * (2 * D) * ((2 * |L| + 4) * (2 * D)) := by gcongr <;> linarith
      _ = 64 * (2 * |L| + 4) * (D : ℝ) ^ 3 := by ring
      _ < (D : ℝ) ^ k * D ^ 3 := by gcongr; exact hk.trans_le (by gcongr)
      _ = _ := by ring
  have hN' : D + 4 ≤ (D : ℝ) ^ (k + 3) :=
    le_trans (by nlinarith [sq_nonneg ((D : ℝ) - 2)])
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left 3 k))
  rw [pow_mul] at hu
  generalize (D : ℝ) ^ (k + 3) = N at hN hN' hu
  have hN₀ : 0 < N := by linarith
  refine le_of_truncatedSum W (θ := (2 * |L| + 4) / N * (D + 1)) (by linarith) (by positivity) ?_
    (hpos y) hinv (W.continuous_of_isAlmostSuperharmonic hpos hu) (fun c hc x hx y hy => ?_) hx hy
  · rwa [div_mul_eq_mul_div, ← mul_div_assoc, div_lt_one hN₀]
  refine (sub_le_of_mem_thick W (isAlmostSuperharmonicOff_truncatedSum W hpos hinv hu
    (by positivity) hc) (abs_nonneg L) hN' hx hy).trans ?_
  grw [truncatedSum_le W hc.le, mul_assoc]

end MainClauses.AnabelianReciprocity.ProP.Index
