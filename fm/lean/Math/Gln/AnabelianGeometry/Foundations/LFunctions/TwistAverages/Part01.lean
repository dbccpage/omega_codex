import Mathlib
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.B2

theorem eventually_norm_powerSum_le_mul_pow (B : Multiset ℂ) (r : ℝ) (hr : 0 < r) (hB : ∀ b ∈ B, ‖b‖ < r) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, ‖(B.map (· ^ m)).sum‖ ≤ δ * r ^ m := by
  induction B using Multiset.induction_on with
  | empty => intro δ hδ; refine Eventually.of_forall fun m => ?_; simp; positivity
  | cons b B ih =>
    intro δ hδ
    have h1 := ih (fun c hc => hB c (Multiset.mem_cons_of_mem hc)) (δ / 2) (by positivity)
    have hb := hB b (Multiset.mem_cons_self _ _)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ‖b‖ / r) (by positivity)
      ((div_lt_one hr).2 hb)).eventually (ge_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))
    filter_upwards [h1, h2] with m h1 h2
    rw [div_pow, div_le_iff₀ (by positivity)] at h2
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]; linarith

theorem norm_powerSum_le_card_mul_pow (B : Multiset ℂ) (r : ℝ) (hB : ∀ b ∈ B, ‖b‖ ≤ r) (m : ℕ) :
    ‖(B.map (· ^ m)).sum‖ ≤ B.card * r ^ m := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih =>
    have h1 := ih (fun c hc => hB c (Multiset.mem_cons_of_mem hc))
    have hb := pow_le_pow_left₀ (norm_nonneg _) (hB b (Multiset.mem_cons_self _ _)) m
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]; push_cast; linarith

variable {G Om X : Type} [CommGroup G] [Finite G] [Field Om] [CharZero Om] [IsAlgClosed Om]

omit [CharZero Om] [IsAlgClosed Om] in
theorem norm_map_character_eq_one (io : Om →+* ℂ) (χ : G →* Omˣ) (g : G) : ‖io (χ g)‖ = 1 := by
  have h : ‖io (χ g)‖ ^ Nat.card G = 1 := by
    rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one']; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Nat.card_pos.ne').1 h

theorem finite_monoidHom_units : Finite (G →* Omˣ) := by
  have : NeZero ((Monoid.exponent G : ℕ) : Om) := ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  exact .of_equiv _ (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G Om).some.toEquiv.symm

theorem card_mul_fibre_sum_le_of_character_sums (io : Om →+* ℂ) (T : Finset X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (g : X → G)
    (U : (G →* Omˣ) → Prop) (h : ℕ) (hU : Nat.card {χ // U χ} ≤ h) (W δ : ℝ) (hδ : 0 ≤ δ)
    (hW : ∑ x ∈ T, w x ≤ W) (hs : ∀ χ, ¬ U χ → ‖∑ x ∈ T, (w x : ℂ) * io (χ (g x))‖ ≤ δ) (y : G) :
    (Nat.card G : ℝ) * ∑ x ∈ T with g x = y, w x ≤ h * W + Nat.card G * δ := by
  have : NeZero ((Monoid.exponent G : ℕ) : Om) := ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  have := finite_monoidHom_units (G := G) (Om := Om)
  have := Fintype.ofFinite (G →* Omˣ)
  have hc : Fintype.card (G →* Omˣ) = Nat.card G := by
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun x _ => hw x).trans hW
  have orth : ∀ a : G, ∑ χ : G →* Omˣ, io (χ a) = if a = 1 then (Nat.card G : ℂ) else 0 := by
    intro a
    split_ifs with ha
    · simp [ha, hc]
    · obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G Om ha
      let f : (G →* Omˣ) →* ℂ := ⟨⟨fun χ => io (χ a), by simp⟩, by intro x y; simp⟩
      refine sum_hom_units_eq_zero f fun hf => hφ ?_
      have : io (φ a) = io 1 := by simpa [f] using DFunLike.congr_fun hf φ
      exact Units.ext (io.injective this)
  have key : (((Nat.card G : ℝ) * ∑ x ∈ T with g x = y, w x : ℝ) : ℂ) =
      ∑ χ : G →* Omˣ, io (χ y⁻¹) * ∑ x ∈ T, (w x : ℂ) * io (χ (g x)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∀ χ : G →* Omˣ, io (χ y⁻¹) * ((w x : ℂ) * io (χ (g x))) = w x * io (χ (g x * y⁻¹)) := by
      intro χ; rw [map_mul, Units.val_mul, map_mul]; ring
    simp_rw [this, ← Finset.mul_sum, orth, mul_inv_eq_one]
    split_ifs <;> simp [mul_comm]
  have h1 := Real.le_norm_self ((Nat.card G : ℝ) * ∑ x ∈ T with g x = y, w x)
  rw [← Complex.norm_real, key] at h1
  refine h1.trans ((norm_sum_le _ _).trans ?_)
  have h2 : ∀ χ ∈ (Finset.univ : Finset (G →* Omˣ)),
      ‖io (χ y⁻¹) * ∑ x ∈ T, (w x : ℂ) * io (χ (g x))‖ ≤ (if U χ then W else 0) + δ := by
    intro χ _
    rw [norm_mul, norm_map_character_eq_one, one_mul]
    split_ifs with hu
    · refine (norm_sum_le _ _).trans ?_
      have : ∀ x, ‖(w x : ℂ) * io (χ (g x))‖ = w x := by
        intro x; rw [norm_mul, norm_map_character_eq_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (hw x)]
      simp_rw [this]; linarith
    · simpa using hs χ hu
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, hc, nsmul_eq_mul, nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hU
  have : ((Finset.univ.filter U).card : ℝ) ≤ h := by exact_mod_cast hU
  gcongr

theorem preimage_sum_le_of_character_sums (io : Om →+* ℂ) (T : Finset X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (g : X → G)
    (U : (G →* Omˣ) → Prop) (h : ℕ) (hU : Nat.card {χ // U χ} ≤ h) (W δ η : ℝ) (hδ : 0 ≤ δ)
    (hW : ∑ x ∈ T, w x ≤ W) (hs : ∀ χ, ¬ U χ → ‖∑ x ∈ T, (w x : ℂ) * io (χ (g x))‖ ≤ δ)
    (Y : Finset G) (hY : (Y.card : ℝ) ≤ η * Nat.card G) :
    ∑ x ∈ T with g x ∈ Y, w x ≤ η * (h * W + Nat.card G * δ) := by
  have hG : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun x _ => hw x).trans hW
  refine le_of_mul_le_mul_left ?_ hG
  rw [← Finset.sum_fiberwise_eq_sum_filter, Finset.mul_sum]
  refine (Finset.sum_le_sum fun y _ => card_mul_fibre_sum_le_of_character_sums io T w hw g U h hU W δ hδ hW hs y).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ η]
  gcongr
end PadicSections.G.FunctionFieldLanglands.B2
