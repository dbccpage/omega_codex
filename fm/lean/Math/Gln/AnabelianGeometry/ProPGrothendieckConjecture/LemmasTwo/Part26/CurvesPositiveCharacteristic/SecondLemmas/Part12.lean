import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part11

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}

theorem u3_chart (hv : IsNonarchimedean v) (L L' : IntermediateField (Qb p) F) [IsGalois L F] {y : F} (hy : y ∈ L)
    (h2 : ∀ a ∈ ModelChart L y, ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ ModelChart L y) {f t : F} (hfL : f ∈ L') (htL : t ∈ L') (ht1 : v (t - 1) < 1)
    (N0 : ℕ) (hreg : ∀ W : ValuationSubring F, (∀ r : u3S p y, r.1 ∈ W) → ∀ N, N0 ≤ N → f * t ^ N ∈ W) (hf1 : v f ≤ 1)
    (hg : ∀ σ : F ≃ₐ[L] F, (∀ b ∈ L', v (σ b) = v b) ∨ v (σ t) < 1) (W : ValuationSubring F) (hm : ∀ a, v a < 1 → a ∈ W)
    (hO : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ W) (hyW : y ∈ W) : f ∈ W := by
  have vt : v t = 1 := by
    have := d1_eq hv (a := 1) (b := t) (by rw [map_one, v.map_sub]; exact ht1)
    rw [this, map_one]
  have t0 : t ≠ 0 := fun h => by rw [h, map_zero] at vt; exact zero_ne_one vt
  obtain ⟨N, hN⟩ := u3_mul hv L hy h2 N0 (fun N hN => isIntegral_of_forall_valuationSubring_mem fun W hW => hreg W hW N hN) hf1 vt.le
    (fun σ => (hg σ).imp (fun h => ⟨h f hfL, h t htL⟩) id)
  have hRW : ∀ r : elementSubring p y, (algebraMap _ F r) ∈ W := fun r =>
    (Subring.closure_le (t := W.toSubring)).2 (by
      rintro z (h | ⟨c, hc, rfl⟩)
      · rw [h]; exact hyW
      · exact hO c hc) r.2
  have a1 := mem_valuationSubring_of_isIntegral₆ hN W hRW
  have a2 : t⁻¹ ∈ W := by
    have e : t⁻¹ = 1 + (1 - t) * t⁻¹ := by field_simp; ring
    rw [e]
    refine add_mem (one_mem _) (hm _ ?_)
    rw [map_mul, map_inv₀, vt, inv_one, mul_one, v.map_sub]; exact ht1
  have e : f = f * t ^ N * t⁻¹ ^ N := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ t0, one_pow, mul_one]
  rw [e]; exact mul_mem a1 (pow_mem a2 N)

variable (L' : IntermediateField (Qb p) F)
  [Algebra (RatFunc (Qb p)) L'] [FiniteDimensional (RatFunc (Qb p)) L'] [IsScalarTower (Qb p) (RatFunc (Qb p)) L']

theorem u3_star (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (L : IntermediateField (Qb p) F)
    [IsGalois L F] {x : F} (hxL : x ∈ L) (hxL' : x ∈ L') (hx0 : x ≠ 0)
    (h2 : ∀ y, y = x ∨ y = x⁻¹ → ∀ a ∈ ModelChart L y, ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ ModelChart L y)
    (U0 : Place (Qb p) L') (hxU : U0.1.valuation (⟨x, hxL'⟩ : L') < 1)
    {t0 t1 : F} (ht0 : t0 ∈ ModelChart L' x) (ht1 : t1 ∈ ModelChart L' x⁻¹) (h0U : U0.1.valuation (⟨t0, ht0.1⟩ : L') < 1)
    (h01 : v (t0 - 1) < 1) (h11 : v (t1 - 1) < 1)
    (hg : ∀ σ : F ≃ₐ[L] F, (∀ b ∈ L', v (σ b) = v b) ∨ (v (σ t0) < 1 ∧ v (σ t1) < 1))
    (f : L') (hf : ∀ V : Place (Qb p) L', V ≠ U0 → f ∈ V.1) (hf1 : v f ≤ 1) : ∃ c : Qb p, v (f - algebraMap _ F c) < 1 := by
  by_cases hf0 : f = 0
  · exact ⟨0, by rw [hf0]; simp⟩
  have key : ∀ (y : F) (W' : ValuationSubring F), (∀ r : u3S p y, r.1 ∈ W') → (f : F) ∉ W' →
      ∀ z : L', z ∈ U0.1 ↔ (z : F) ∈ W' := by
    intro y W' hW' hfW
    have htop : W'.comap (algebraMap L' F) ≠ ⊤ := fun h => hfW (by
      have : f ∈ W'.comap (algebraMap L' F) := by rw [h]; trivial
      exact ValuationSubring.mem_comap.1 this)
    have hV : (⟨W'.comap (algebraMap L' F), fun c => ValuationSubring.mem_comap.2
        (hW' ⟨algebraMap _ F c, Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c, rfl⟩)⟩), htop⟩ : Place (Qb p) L') = U0 := by
      by_contra h
      exact hfW (ValuationSubring.mem_comap.1 (hf _ h))
    intro z
    rw [← hV]
    exact ValuationSubring.mem_comap
  have t00 : (⟨t0, ht0.1⟩ : L') ≠ 0 := fun h => by
    have : t0 = 0 := congrArg Subtype.val h
    rw [this, zero_sub, v.map_neg, map_one] at h01
    exact lt_irrefl _ h01
  refine d1_const hv hc hf1 fun W hm hO => ?_
  rcases W.mem_or_inv_mem x with hxW | hxW
  · refine u3_chart hv L L' hxL (h2 x (Or.inl rfl)) f.2 ht0.1 h01 (-ord U0 f).toNat ?_ hf1
      (fun σ => (hg σ).imp id fun h => h.1) W hm hO hxW
    intro W' hW' N hN
    have ht : t0 ∈ W' := mem_valuationSubring_of_isIntegral₆ ht0.2 W' fun r => hW' ⟨r.1, u3_R_S x r.2⟩
    by_cases hfW : (f : F) ∈ W'
    · exact mul_mem hfW (pow_mem ht N)
    · refine (key x W' hW' hfW (f * ⟨t0, ht0.1⟩ ^ N)).1 ?_
      rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_mul U0 hf0 (pow_ne_zero _ t00), AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_pow]
      have h1 : 1 ≤ ord U0 (⟨t0, ht0.1⟩ : L') := ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.val_lt_one_iff U0 _).1 h0U).resolve_left t00
      have h3 : (N : ℤ) ≤ N * ord U0 (⟨t0, ht0.1⟩ : L') := by nlinarith
      have h4 : -ord U0 f ≤ N := by
        have := Int.self_le_toNat (-ord U0 f)
        omega
      omega
  · refine u3_chart hv L L' (L.inv_mem hxL) (h2 x⁻¹ (Or.inr rfl)) f.2 ht1.1 h11 0 ?_ hf1
      (fun σ => (hg σ).imp id fun h => h.2) W hm hO hxW
    intro W' hW' N _
    have ht : t1 ∈ W' := mem_valuationSubring_of_isIntegral₆ ht1.2 W' fun r => hW' ⟨r.1, u3_R_S x⁻¹ r.2⟩
    by_cases hfW : (f : F) ∈ W'
    · exact mul_mem hfW (pow_mem ht N)
    · exfalso
      have h1 : (⟨x, hxL'⟩ : L')⁻¹ ∈ U0.1 := (key x⁻¹ W' hW' hfW _).2 (hW' ⟨x⁻¹, Subring.subset_closure (Set.mem_insert _ _)⟩)
      rcases (u3_lt U0.1 _).1 hxU with h | h
      · exact hx0 (congrArg Subtype.val h)
      · exact h h1
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
