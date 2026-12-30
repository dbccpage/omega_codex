import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecompositionStatement

open Filter Topology

namespace AbsoluteGrothendieck

section
variable {M : Type} [NormedRing M] [NormOneClass M] [IsUltrametricDist M] [CompleteSpace M]

theorem norm_sub_le_max_norm (a b : M) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max a (-b)).trans (by rw [norm_neg])

theorem norm_unit_inv_le_one_of_eq_one_add {V : M} (u : Mˣ) (hu : (u : M) = 1 + V) (hV : ‖V‖ < 1) :
    ‖((u⁻¹ : Mˣ) : M)‖ ≤ 1 := by
  set w := ((u⁻¹ : Mˣ) : M)
  have e : w = 1 - V * w := by
    have : (1 + V) * w = 1 := by rw [← hu]; exact u.mul_inv
    rw [add_mul, one_mul] at this
    rw [← this]; abel
  by_contra hlt'
  have hlt : 1 < ‖w‖ := not_le.mp hlt'
  have h1 : ‖w‖ ≤ max ‖(1 : M)‖ ‖V * w‖ := by
    calc ‖w‖ = ‖1 - V * w‖ := by rw [← e]
      _ ≤ _ := norm_sub_le_max_norm _ _
  rw [norm_one] at h1
  have h2 : ‖V * w‖ < ‖w‖ := by
    calc ‖V * w‖ ≤ ‖V‖ * ‖w‖ := norm_mul_le _ _
      _ < 1 * ‖w‖ := by
        apply mul_lt_mul_of_pos_right hV; linarith
      _ = ‖w‖ := one_mul _
  rcases le_max_iff.mp h1 with h | h <;> linarith

theorem unit_descent_step {γ : M ≃+* M} {R : M →+ M} {C₂ C₃ β β' : ℝ}
    (hiso : ∀ x, ‖γ x‖ = ‖x‖) (hR : ∀ x, ‖R x‖ ≤ C₂ * ‖x‖)
    (hV : ∀ x, ∃ V, x - R x = V - γ V ∧ ‖V‖ ≤ C₂ * C₃ * ‖x‖)
    (h2 : 1 ≤ C₂) (h3 : 1 ≤ C₃) (hβ' : 0 ≤ β') (hββ : β' ≤ β)
    (hq : C₂ ^ 2 * C₃ ^ 2 * β < 1) {U₁ U₂ : M} (h₁ : ‖U₁‖ ≤ C₂ * β) (h₂ : ‖U₂‖ ≤ β') :
    ∃ V V₂ : M, ‖V‖ ≤ C₂ * C₃ * β' ∧ IsUnit (1 + V) ∧
      (1 + V) * (1 + (U₁ + R U₂) + V₂) = (1 + U₁ + U₂) * γ (1 + V) ∧
      ‖V₂‖ ≤ (C₂ ^ 2 * C₃ ^ 2 * β) * β' := by
  obtain ⟨V, hVe, hVn⟩ := hV U₂
  have hβ : 0 ≤ β := hβ'.trans hββ
  have hC : 1 ≤ C₂ * C₃ := by nlinarith
  have hVle : ‖V‖ ≤ C₂ * C₃ * β' :=
    hVn.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hVlt : ‖V‖ < 1 := by
    refine lt_of_le_of_lt hVle (lt_of_le_of_lt ?_ hq)
    have : C₂ * C₃ ≤ C₂ ^ 2 * C₃ ^ 2 := by nlinarith
    calc C₂ * C₃ * β' ≤ C₂ * C₃ * β := mul_le_mul_of_nonneg_left hββ (by positivity)
      _ ≤ C₂ ^ 2 * C₃ ^ 2 * β := mul_le_mul_of_nonneg_right this hβ
  have hnV : ‖-V‖ < 1 := by rwa [norm_neg]
  set u : Mˣ := Units.oneSub (-V) hnV with hu_def
  have hu : (u : M) = 1 + V := by
    rw [hu_def]; show 1 - -V = 1 + V; abel
  set Z := (U₁ + U₂) * γ V - V * (U₁ + R U₂) with hZ
  refine ⟨V, ((u⁻¹ : Mˣ) : M) * Z, hVle, ⟨u, hu⟩, ?_, ?_⟩
  · have key : (1 + V) * (((u⁻¹ : Mˣ) : M) * Z) = Z := by
      rw [← mul_assoc, ← hu, Units.mul_inv, one_mul]
    rw [mul_add, key, map_add, map_one, hZ]
    have e0 : (R U₂ + V) - (U₂ + γ V) = 0 := by
      rw [show (R U₂ + V) - (U₂ + γ V) = (V - γ V) - (U₂ - R U₂) by abel, hVe, sub_self]
    rw [← sub_eq_zero]
    rw [← e0]
    noncomm_ring
  · have hinv := norm_unit_inv_le_one_of_eq_one_add u hu hVlt
    have hA : ‖U₁ + U₂‖ ≤ C₂ * β := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁ ?_)
      calc ‖U₂‖ ≤ β' := h₂
        _ ≤ β := hββ
        _ ≤ C₂ * β := le_mul_of_one_le_left hβ h2
    have hB : ‖U₁ + R U₂‖ ≤ C₂ * β := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁ ?_)
      calc ‖R U₂‖ ≤ C₂ * ‖U₂‖ := hR U₂
        _ ≤ C₂ * β := mul_le_mul_of_nonneg_left (h₂.trans hββ) (by linarith)
    have hZn : ‖Z‖ ≤ C₂ * β * (C₂ * C₃ * β') := by
      refine (norm_sub_le_max_norm _ _).trans (max_le ?_ ?_)
      · calc ‖(U₁ + U₂) * γ V‖ ≤ ‖U₁ + U₂‖ * ‖γ V‖ := norm_mul_le _ _
          _ ≤ C₂ * β * (C₂ * C₃ * β') := by
            rw [hiso]
            exact mul_le_mul hA hVle (norm_nonneg _) (by positivity)
      · calc ‖V * (U₁ + R U₂)‖ ≤ ‖V‖ * ‖U₁ + R U₂‖ := norm_mul_le _ _
          _ ≤ (C₂ * C₃ * β') * (C₂ * β) :=
            mul_le_mul hVle hB (norm_nonneg _) (by positivity)
          _ = C₂ * β * (C₂ * C₃ * β') := by ring
    calc ‖((u⁻¹ : Mˣ) : M) * Z‖ ≤ ‖((u⁻¹ : Mˣ) : M)‖ * ‖Z‖ := norm_mul_le _ _
      _ ≤ 1 * (C₂ * β * (C₂ * C₃ * β')) :=
        mul_le_mul hinv hZn (norm_nonneg _) zero_le_one
      _ = C₂ ^ 2 * C₃ * β * β' := by ring
      _ ≤ C₂ ^ 2 * C₃ ^ 2 * β * β' := by
        have : C₂ ^ 2 * C₃ * (β * β') ≤ C₂ ^ 2 * C₃ ^ 2 * (β * β') := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
        linarith [this]

end

theorem unitNearOneDescent_holds : unitNearOneDescent := by
  intro M _ _ _ _ γ Mm R C₂ C₃ β U hiso hMm hRm hR hV h2 h3 hβ hq hU
  set q := C₂ ^ 2 * C₃ ^ 2 * β with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hC : 1 ≤ C₂ * C₃ := by nlinarith
  have hCq : C₂ * C₃ * β ≤ q := by
    have : C₂ * C₃ ≤ C₂ ^ 2 * C₃ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hβ
  let Inv : ℕ → M × M × M → Prop := fun k s =>
    ‖s.1 - 1‖ ≤ C₂ * C₃ * β ∧ s.2.1 ∈ Mm ∧ ‖s.2.1‖ ≤ C₂ * β ∧ ‖s.2.2‖ ≤ β * q ^ k ∧
      s.1 * (1 + s.2.1 + s.2.2) = U * γ s.1
  have step : ∀ (k : ℕ) (s : M × M × M), ∃ s' : M × M × M, Inv k s →
      Inv (k + 1) s' ∧ ‖s'.1 - s.1‖ ≤ C₂ * C₃ * β * q ^ k ∧
        ‖s'.2.1 - s.2.1‖ ≤ C₂ * β * q ^ k := by
    rintro k ⟨P, U₁, U₂⟩
    by_cases hs : Inv k (P, U₁, U₂)
    · obtain ⟨hP, hU1m, hU1, hU2, heq⟩ := hs
      have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0 hq.le
      have hβ' : 0 ≤ β * q ^ k := by positivity
      have hββ : β * q ^ k ≤ β := mul_le_of_le_one_right hβ hqk
      obtain ⟨V, V₂, hVn, hVu, hVe, hV₂⟩ :=
        unit_descent_step hiso hR hV h2 h3 hβ' hββ hq hU1 hU2
      have hPn : ‖P‖ ≤ 1 := by
        have e : P = (P - 1) + 1 := by abel
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_one]))
        linarith
      have hPV : ‖P * V‖ ≤ C₂ * C₃ * β * q ^ k := by
        calc ‖P * V‖ ≤ ‖P‖ * ‖V‖ := norm_mul_le _ _
          _ ≤ 1 * (C₂ * C₃ * (β * q ^ k)) :=
            mul_le_mul hPn hVn (norm_nonneg _) zero_le_one
          _ = C₂ * C₃ * β * q ^ k := by ring
      refine ⟨(P * (1 + V), U₁ + R U₂, V₂), fun _ => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
      · show ‖P * (1 + V) - 1‖ ≤ C₂ * C₃ * β
        have e : P * (1 + V) - 1 = (P - 1) + P * V := by noncomm_ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP (hPV.trans ?_))
        calc C₂ * C₃ * β * q ^ k ≤ C₂ * C₃ * β * 1 :=
              mul_le_mul_of_nonneg_left hqk (by positivity)
          _ = C₂ * C₃ * β := mul_one _
      · exact Subring.add_mem _ hU1m (hRm _)
      · show ‖U₁ + R U₂‖ ≤ C₂ * β
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hU1 ?_)
        calc ‖R U₂‖ ≤ C₂ * ‖U₂‖ := hR U₂
          _ ≤ C₂ * β := mul_le_mul_of_nonneg_left (hU2.trans hββ) (by linarith)
      · show ‖V₂‖ ≤ β * q ^ (k + 1)
        calc ‖V₂‖ ≤ q * (β * q ^ k) := hV₂
          _ = β * q ^ (k + 1) := by ring
      · show P * (1 + V) * (1 + (U₁ + R U₂) + V₂) = U * γ (P * (1 + V))
        rw [mul_assoc, hVe, ← mul_assoc, heq, mul_assoc, map_mul]
      · show ‖P * (1 + V) - P‖ ≤ C₂ * C₃ * β * q ^ k
        have e : P * (1 + V) - P = P * V := by noncomm_ring
        rw [e]; exact hPV
      · show ‖U₁ + R U₂ - U₁‖ ≤ C₂ * β * q ^ k
        rw [add_sub_cancel_left]
        calc ‖R U₂‖ ≤ C₂ * ‖U₂‖ := hR U₂
          _ ≤ C₂ * (β * q ^ k) := mul_le_mul_of_nonneg_left hU2 (by linarith)
          _ = C₂ * β * q ^ k := by ring
    · exact ⟨(P, U₁, U₂), fun h => absurd h hs⟩
  choose F hF using step
  let sq : ℕ → M × M × M := fun k =>
    Nat.rec (motive := fun _ => M × M × M) ((1 : M), (0 : M), U - 1) (fun k s => F k s) k
  have hsq_succ : ∀ k, sq (k + 1) = F k (sq k) := fun k => rfl
  have hInv : ∀ k, Inv k (sq k) := by
    intro k
    induction k with
    | zero =>
      show ‖(1 : M) - 1‖ ≤ C₂ * C₃ * β ∧ (0 : M) ∈ Mm ∧ ‖(0 : M)‖ ≤ C₂ * β ∧
        ‖U - 1‖ ≤ β * q ^ 0 ∧ (1 : M) * (1 + 0 + (U - 1)) = U * γ 1
      refine ⟨by rw [sub_self, norm_zero]; positivity, Subring.zero_mem _,
        by rw [norm_zero]; positivity, by rw [pow_zero, mul_one]; exact hU, ?_⟩
      rw [map_one, one_mul, mul_one]; abel
    | succ k ih => rw [hsq_succ]; exact (hF k _ ih).1
  have hclose : ∀ k, ‖(sq (k + 1)).1 - (sq k).1‖ ≤ C₂ * C₃ * β * q ^ k ∧
      ‖(sq (k + 1)).2.1 - (sq k).2.1‖ ≤ C₂ * β * q ^ k := by
    intro k; rw [hsq_succ]; exact (hF k _ (hInv k)).2
  have hqlt : q < 1 := hq
  have cP : CauchySeq (fun k => (sq k).1) := by
    refine cauchySeq_of_le_geometric q (C₂ * C₃ * β) hqlt fun k => ?_
    rw [dist_comm, dist_eq_norm]
    have := (hclose k).1
    linarith [this]
  have cY : CauchySeq (fun k => (sq k).2.1) := by
    refine cauchySeq_of_le_geometric q (C₂ * β) hqlt fun k => ?_
    rw [dist_comm, dist_eq_norm]
    exact (hclose k).2
  obtain ⟨P, hP⟩ := cauchySeq_tendsto_of_complete cP
  obtain ⟨Y₁, hY⟩ := cauchySeq_tendsto_of_complete cY
  have hZ : Tendsto (fun k => (sq k).2.2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => (hInv k).2.2.2.1) ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hqlt).const_mul β
    simpa using this
  have hγc : Continuous γ :=
    AddMonoidHomClass.continuous_of_bound γ 1 (fun x => by rw [hiso, one_mul])
  have hL : Tendsto (fun k => (sq k).1 * (1 + (sq k).2.1 + (sq k).2.2)) atTop
      (𝓝 (P * (1 + Y₁ + 0))) :=
    hP.mul ((tendsto_const_nhds.add hY).add hZ)
  have hR' : Tendsto (fun k => U * γ (sq k).1) atTop (𝓝 (U * γ P)) :=
    tendsto_const_nhds.mul ((hγc.tendsto P).comp hP)
  have heq : P * (1 + Y₁ + 0) = U * γ P := by
    refine tendsto_nhds_unique hL ?_
    have e : (fun k => (sq k).1 * (1 + (sq k).2.1 + (sq k).2.2)) =
        fun k => U * γ (sq k).1 := funext fun k => (hInv k).2.2.2.2
    rw [e]; exact hR'
  have hPb : ‖P - 1‖ ≤ C₂ * C₃ * β :=
    le_of_tendsto' ((hP.sub_const 1).norm) fun k => (hInv k).1
  have hYb : ‖Y₁‖ ≤ C₂ * β := le_of_tendsto' hY.norm fun k => (hInv k).2.2.1
  have hYm : Y₁ ∈ Mm :=
    hMm.mem_of_tendsto hY (Eventually.of_forall fun k => (hInv k).2.1)
  have hlt : ‖1 - P‖ < 1 := by
    rw [norm_sub_rev]; exact lt_of_le_of_lt hPb (lt_of_le_of_lt hCq hqlt)
  refine ⟨P - 1, hPb, ⟨Units.oneSub (1 - P) hlt, ?_⟩, 1 + Y₁,
    Subring.add_mem _ (Subring.one_mem _) hYm, ?_, ?_⟩
  · show (1 : M) - (1 - P) = 1 + (P - 1); abel
  · rw [show (1 : M) + (P - 1) = P by abel, ← heq, add_zero]
  · rw [add_sub_cancel_left]; exact hYb

end AbsoluteGrothendieck
