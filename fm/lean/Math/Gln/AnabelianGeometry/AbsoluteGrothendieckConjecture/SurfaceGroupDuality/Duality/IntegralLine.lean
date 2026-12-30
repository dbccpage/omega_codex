import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Duality.BaseChange

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
open AbsoluteGrothendieck.SecondMomentDistributions Matrix
noncomputable section

theorem as_line {K : Type} [NormedField K] {ι : Type} [Fintype ι] [DecidableEq ι] (φ d : ι → K) :
    ∃ (h : ι → K) (μ : K), d ⬝ᵥ h = 0 ∧ ‖h‖ ≤ 1 ∧ ∀ j : ι, ‖φ j - μ * d j‖ ≤ ‖h ⬝ᵥ φ‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, 0, by simp, by simp, fun j => hι.elim j⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun i : ι => ‖d i‖
  obtain ⟨j0, hj0⟩ := Finite.exists_max fun j : ι => ‖φ j - φ i0 / d i0 * d j‖
  have hq : ‖d j0 / d i0‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ (hi0 j0) (norm_nonneg _)
  have hz : d i0 = 0 → ∀ j : ι, d j = 0 := fun h j => by
    have := hi0 j
    rw [h, norm_zero] at this
    exact norm_le_zero_iff.1 this
  refine ⟨Pi.single j0 1 - Pi.single i0 (d j0 / d i0), φ i0 / d i0, ?_, ?_, fun j => ?_⟩
  · rw [dotProduct_sub, dotProduct_single, dotProduct_single]
    by_cases h : d i0 = 0
    · simp [hz h]
    · field_simp
      ring
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    simp only [Pi.sub_apply, Pi.single_apply]
    by_cases h1 : j = j0 <;> by_cases h2 : j = i0
    · subst h1
      subst h2
      by_cases h : d j = 0
      · simp [h]
      · simp [h]
    · simp [h1, show ¬ j0 = i0 from h1 ▸ h2]
    · simpa [h1, h2, show ¬ i0 = j0 from h2 ▸ h1] using hq
    · simp [h1, h2]
  · refine (hj0 j).trans (le_of_eq ?_)
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    congr 1
    ring

def as_O (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

theorem norm_cupProductMatrix_le_one (hM : Map_Cut) (hD : Det_Cut) {K : Type} [NormedField K] [IsUltrametricDist K] {g n : ℕ}
    (u : Gen g n → Kˣ) (hu : surfaceRelator₄ u = 1) (h1 : ∀ s : Gen g n, ‖(u s : K)‖ = 1) (s t : Gen g n) :
    ‖CupProductMatrix u s t‖ ≤ 1 := by
  let u0 : Gen g n → (as_O K)ˣ := fun s =>
    ⟨⟨u s, (h1 s).le⟩, ⟨((u s)⁻¹ : Kˣ), by
      change ‖(((u s)⁻¹ : Kˣ) : K)‖ ≤ 1
      rw [Units.val_inv_eq_inv_val, norm_inv, h1, inv_one]⟩,
      Subtype.ext (u s).mul_inv, Subtype.ext (u s).inv_mul⟩
  have hu0 : surfaceRelator₄ u0 = 1 := by
    have e := map_surfaceRelator₅ (Units.map ((as_O K).subtype : as_O K →* K)) u0
    have e2 : (Units.map ((as_O K).subtype : as_O K →* K)) ∘ u0 = u := funext fun s => Units.ext rfl
    rw [e2, hu] at e
    exact Units.ext (Subtype.ext (congrArg Units.val e))
  rw [(rho_cupProductMatrix_form_baseChange hM hD (as_O K).subtype u0 u hu0 fun _ => rfl).2.1]
  exact (CupProductMatrix u0 s t).2

theorem valuedFieldDistanceBound_of_identities (hA : Alg_Cut) (hM : Map_Cut) (hD : Det_Cut) : ValuedFieldDistanceBound := by
  intro K _ _ g n u c0 hu h1 hc1 hc v
  obtain ⟨w, rfl⟩ := as_surj hD u hu v
  obtain ⟨h, μ, hd, hn, hb⟩ := as_line (UnderlyingCochain u w) (bd u⁻¹)
  refine ⟨h, μ, hd, hn, ?_⟩
  rw [bf, form_mulVec_cupProductMatrix_mulVec hD u hu, ← as_Gcb hA u hu, ← mulVec_smul, ← mulVec_sub]
  rcases le_or_gt c0 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 (norm_nonneg _)).trans (norm_nonneg _)
  have hj : ∀ j : Gen g n, c0 ≤ ‖jd u j‖ := by
    intro j
    rcases j with i | i | c
    · simpa [jd] using hc1
    · simpa [jd] using hc1
    · have e : jd u (gx c) = -(((u (gx c))⁻¹ : Kˣ) : K) * ((u (gx c) : K) - 1) := by
        have := (u (gx c)).inv_mul
        simp only [jd, Sum.elim_inr]
        linear_combination this
      rw [e, norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, h1, inv_one, one_mul]
      exact hc c
  have hw : ∀ j : Gen g n, ‖(w - μ • cb u) j‖ ≤ ‖h ⬝ᵥ UnderlyingCochain u w‖ / c0 := by
    intro j
    have e := hb j
    rw [← underlyingCochain_coboundary, show UnderlyingCochain u w j - μ * UnderlyingCochain u (cb u) j = jd u j * (w - μ • cb u) j from by
      simp only [UnderlyingCochain, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring, norm_mul] at e
    rw [le_div_iff₀' h0]
    exact (mul_le_mul_of_nonneg_right (hj j) (norm_nonneg _)).trans e
  rw [← le_div_iff₀' h0, pi_norm_le_iff_of_nonneg (by positivity)]
  intro s
  change ‖∑ t : Gen g n, CupProductMatrix u s t * (w - μ • cb u) t‖ ≤ _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cupProductMatrix_le_one hM hD u hu h1 s t)).trans (hw t)
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
