import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}

theorem u3_mul (hv : IsNonarchimedean v) (L : IntermediateField (Qb p) F) [IsGalois L F] {y : F} (hy : y ∈ L)
    (h2 : ∀ a ∈ ModelChart L y, ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ ModelChart L y) {f t : F} (N0 : ℕ)
    (hft : ∀ N, N0 ≤ N → IsIntegral (u3S p y) (f * t ^ N)) (hf : v f ≤ 1) (ht : v t ≤ 1)
    (hg : ∀ σ : F ≃ₐ[L] F, (v (σ f) = v f ∧ v (σ t) = v t) ∨ v (σ t) < 1) : ∃ N, IsIntegral (elementSubring p y) (f * t ^ N) := by
  obtain ⟨B, hB⟩ := ((u3_fin L f).image v).bddAbove
  obtain ⟨θ, h0, h1, hθ⟩ := u3_sup ((v '' (Set.range fun σ : F ≃ₐ[L] F => σ t)) ∩ {s | s < 1})
    (((u3_fin L t).image v).inter_of_left _) (fun s hs => hs.2)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := 1 / (|B| + 1)) (by positivity) h1
  refine ⟨max N0 n, isIntegral_elementSubring_of_abs_conj_le_one hv L hy h2 (hft _ (le_max_left _ _)) fun σ => ?_⟩
  rw [map_mul, map_pow, map_mul, map_pow]
  rcases hg σ with ⟨e1, e2⟩ | h
  · rw [e1, e2]; exact mul_le_one₀ hf (by positivity) (pow_le_one₀ (v.nonneg _) ht)
  · have a1 : v (σ t) ≤ θ := hθ _ ⟨⟨σ t, ⟨σ, rfl⟩, rfl⟩, h⟩
    have a2 : v (σ t) ^ (max N0 n) ≤ θ ^ n :=
      (pow_le_pow_left₀ (v.nonneg _) a1 _).trans (pow_le_pow_of_le_one h0 h1.le (le_max_right _ _))
    have a3 : v (σ f) ≤ |B| + 1 := (hB ⟨σ f, ⟨σ, rfl⟩, rfl⟩).trans (by linarith [le_abs_self B])
    calc v (σ f) * v (σ t) ^ (max N0 n) ≤ (|B| + 1) * θ ^ n := mul_le_mul a3 a2 (by positivity) (by positivity)
      _ ≤ (|B| + 1) * (1 / (|B| + 1)) := by gcongr
      _ = 1 := by field_simp
end
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra (RatFunc (Qb p)) E] [FiniteDimensional (RatFunc (Qb p)) E]
  [Algebra (Qb p) E] [IsScalarTower (Qb p) (RatFunc (Qb p)) E]

theorem u3_vc (U : Place (Qb p) E) {c : Qb p} (hc : c ≠ 0) : U.1.valuation (algebraMap _ E c) = 1 := by
  have h1 := (U.1.valuation_le_one_iff _).2 (U.2.1 c)
  have h2 := (U.1.valuation_le_one_iff _).2 (U.2.1 c⁻¹)
  have h3 : U.1.valuation (algebraMap _ E c) * U.1.valuation (algebraMap _ E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  rw [← h3]
  exact mul_le_of_le_one_right' h2

def placeNormValuationSubring (hu : ∀ c d : Qb p, ‖c + d‖ ≤ max ‖c‖ ‖d‖) (U : Place (Qb p) E) : ValuationSubring E where
  carrier := {a | ∃ c : Qb p, ‖c‖ ≤ 1 ∧ U.1.valuation (a - algebraMap _ E c) < 1}
  mul_mem' := by
    rintro a b ⟨c, hc, h1⟩ ⟨d, hd, h2⟩
    refine ⟨c * d, by rw [norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) hd, ?_⟩
    have hb : U.1.valuation b ≤ 1 := by
      have : b = (b - algebraMap _ E d) + algebraMap _ E d := by ring
      rw [this]
      exact (Valuation.map_add _ _ _).trans (max_le h2.le ((U.1.valuation_le_one_iff _).2 (U.2.1 d)))
    have e : a * b - algebraMap _ E (c * d) = (a - algebraMap _ E c) * b + (b - algebraMap _ E d) * algebraMap _ E c := by
      rw [map_mul]; ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact mul_lt_one_of_lt_of_le h1 hb
    · rw [map_mul]; exact mul_lt_one_of_lt_of_le h2 ((U.1.valuation_le_one_iff _).2 (U.2.1 c))
  one_mem' := ⟨1, norm_one.le, by rw [map_one, sub_self, map_zero]; exact zero_lt_one⟩
  add_mem' := by
    rintro a b ⟨c, hc, h1⟩ ⟨d, hd, h2⟩
    refine ⟨c + d, (hu c d).trans (max_le hc hd), ?_⟩
    have e : a + b - algebraMap _ E (c + d) = (a - algebraMap _ E c) + (b - algebraMap _ E d) := by
      rw [map_add]; ring
    rw [e]; exact Valuation.map_add_lt _ h1 h2
  zero_mem' := ⟨0, by simp, by rw [map_zero, sub_self, map_zero]; exact zero_lt_one⟩
  neg_mem' := by
    rintro a ⟨c, hc, h1⟩
    refine ⟨-c, by rwa [norm_neg], ?_⟩
    have e : -a - algebraMap _ E (-c) = -(a - algebraMap _ E c) := by rw [map_neg]; ring
    rw [e, Valuation.map_neg]; exact h1
  mem_or_inv_mem' := by
    intro a
    by_cases ha : a ∈ U.1
    · obtain ⟨c, hc⟩ := exists_value_thm U ha
      by_cases h1 : ‖c‖ ≤ 1
      · exact Or.inl ⟨c, h1, hc⟩
      · right
        have hc0 : c ≠ 0 := by rintro rfl; simp at h1
        have hvc := u3_vc U hc0
        have hva : U.1.valuation a = 1 := by
          have h5 : U.1.valuation (algebraMap _ E c + (a - algebraMap _ E c)) = U.1.valuation (algebraMap _ E c) :=
            Valuation.map_add_eq_of_lt_left _ (by rw [hvc]; exact hc)
          rw [add_sub_cancel, hvc] at h5
          exact h5
        have ha0 : a ≠ 0 := fun h => by rw [h, map_zero] at hva; exact zero_ne_one hva
        have hC0 : algebraMap (Qb p) E c ≠ 0 := fun h => by rw [h, map_zero] at hvc; exact zero_ne_one hvc
        refine ⟨c⁻¹, by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 h1).le, ?_⟩
        have e : a⁻¹ - algebraMap _ E c⁻¹ = -(a - algebraMap _ E c) * (a⁻¹ * (algebraMap _ E c)⁻¹) := by
          rw [map_inv₀]; field_simp; ring
        rw [e, map_mul, Valuation.map_neg, map_mul, map_inv₀, map_inv₀, hva, hvc]
        simpa using hc
    · right
      refine ⟨0, by simp, ?_⟩
      rw [map_zero, sub_zero, map_inv₀]
      have : 1 < U.1.valuation a := not_le.1 fun h => ha ((U.1.valuation_le_one_iff _).1 h)
      exact inv_lt_one_of_one_lt₀ this

theorem u3_B_val (hu : ∀ c d : Qb p, ‖c + d‖ ≤ max ‖c‖ ‖d‖) (U : Place (Qb p) E) {a : E} (ha : a ∈ placeNormValuationSubring hu U) {c : Qb p}
    (hc : U.1.valuation (a - algebraMap _ E c) < 1) : ‖c‖ ≤ 1 := by
  obtain ⟨d, hd, h1⟩ := ha
  have h2 : U.1.valuation (algebraMap _ E (c - d)) < 1 := by
    have : algebraMap _ E (c - d) = (a - algebraMap _ E d) - (a - algebraMap _ E c) := by rw [map_sub]; ring
    rw [this]; exact Valuation.map_sub_lt _ h1 hc
  by_cases h : c - d = 0
  · rw [sub_eq_zero.1 h]; exact hd
  · rw [u3_vc U h] at h2; exact absurd h2 (lt_irrefl _)
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
