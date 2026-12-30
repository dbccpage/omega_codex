import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFieldStatements

namespace AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas
open AbsoluteGrothendieck.TowerFormsPoints Filter Topology

section
variable {K Ω : Type} [Field K] [NormedField Ω] (φ : ℕ → (K →+* Ω)) (𝒰 : Ultrafilter ℕ)

def isBoundedAlongUltrafilter (a : K) : Prop := ∃ B : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖φ N a‖ ≤ B

theorem isBoundedAlongUltrafilter_add {a b : K} (ha : isBoundedAlongUltrafilter φ 𝒰 a) (hb : isBoundedAlongUltrafilter φ 𝒰 b) : isBoundedAlongUltrafilter φ 𝒰 (a + b) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  refine ⟨A + B, (hA.and hB).mono fun N h => ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add h.1 h.2)

theorem isBoundedAlongUltrafilter_mul {a b : K} (ha : isBoundedAlongUltrafilter φ 𝒰 a) (hb : isBoundedAlongUltrafilter φ 𝒰 b) : isBoundedAlongUltrafilter φ 𝒰 (a * b) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  refine ⟨A * B, (hA.and hB).mono fun N h => ?_⟩
  rw [map_mul, norm_mul]
  exact mul_le_mul h.1 h.2 (norm_nonneg _) ((norm_nonneg _).trans h.1)

theorem isBoundedAlongUltrafilter_neg {a : K} (ha : isBoundedAlongUltrafilter φ 𝒰 a) : isBoundedAlongUltrafilter φ 𝒰 (-a) := by
  obtain ⟨A, hA⟩ := ha
  exact ⟨A, hA.mono fun N h => by rw [map_neg, norm_neg]; exact h⟩

theorem isBoundedAlongUltrafilter_zero : isBoundedAlongUltrafilter φ 𝒰 0 := ⟨0, Eventually.of_forall fun N => by simp⟩

theorem isBoundedAlongUltrafilter_one : isBoundedAlongUltrafilter φ 𝒰 1 := ⟨1, Eventually.of_forall fun N => by simp⟩

theorem bd_or_inv (a : K) : isBoundedAlongUltrafilter φ 𝒰 a ∨ isBoundedAlongUltrafilter φ 𝒰 a⁻¹ := by
  by_cases h : isBoundedAlongUltrafilter φ 𝒰 a
  · exact Or.inl h
  · right
    have e : ∀ᶠ N in (𝒰 : Filter ℕ), ¬ ‖φ N a‖ ≤ 1 := Ultrafilter.eventually_not.2 fun h' => h ⟨1, h'⟩
    refine ⟨1, e.mono fun N hN => ?_⟩
    rw [not_le] at hN
    rw [map_inv₀, norm_inv]
    exact (inv_le_one₀ (by linarith)).2 hN.le

def boundedValuationSubring : ValuationSubring K where
  carrier := {a | isBoundedAlongUltrafilter φ 𝒰 a}
  zero_mem' := isBoundedAlongUltrafilter_zero φ 𝒰
  one_mem' := isBoundedAlongUltrafilter_one φ 𝒰
  add_mem' := fun ha hb => isBoundedAlongUltrafilter_add φ 𝒰 ha hb
  mul_mem' := fun ha hb => isBoundedAlongUltrafilter_mul φ 𝒰 ha hb
  neg_mem' := fun ha => isBoundedAlongUltrafilter_neg φ 𝒰 ha
  mem_or_inv_mem' := bd_or_inv φ 𝒰

theorem mem_boundedValuationSubring (a : K) : a ∈ boundedValuationSubring φ 𝒰 ↔ isBoundedAlongUltrafilter φ 𝒰 a := Iff.rfl

theorem boundedValuationSubring_valuation_lt_one_iff (a : K) (ha : a ≠ 0) : (boundedValuationSubring φ 𝒰).valuation a < 1 ↔ ¬ isBoundedAlongUltrafilter φ 𝒰 a⁻¹ := by
  have h0 : 0 < (boundedValuationSubring φ 𝒰).valuation a := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 ha
  rw [← mem_boundedValuationSubring, ← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0, not_le]

theorem not_isBoundedAlongUltrafilter_inv_iff_tendsto (a : K) (ha : a ≠ 0) :
    ¬ isBoundedAlongUltrafilter φ 𝒰 a⁻¹ ↔ Tendsto (fun N => ‖φ N a‖) 𝒰 (𝓝 0) := by
  have hpos : ∀ N, 0 < ‖φ N a‖ := fun N => norm_pos_iff.2 ((map_ne_zero (φ N)).2 ha)
  constructor
  · intro hn
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun N => hb.trans_le (norm_nonneg _),
      fun b hb => ?_⟩
    have e : ∀ᶠ N in (𝒰 : Filter ℕ), ¬ ‖φ N a⁻¹‖ ≤ b⁻¹ :=
      Ultrafilter.eventually_not.2 fun h' => hn ⟨b⁻¹, h'⟩
    refine e.mono fun N hN => ?_
    rw [map_inv₀, norm_inv, not_le] at hN
    exact (inv_lt_inv₀ hb (hpos N)).1 hN
  · rintro ht ⟨B, hB⟩
    have hc : (0 : ℝ) < (|B| + 1)⁻¹ := by positivity
    have e := (tendsto_order.1 ht).2 _ hc
    obtain ⟨N, h1, h2⟩ := (hB.and e).exists
    rw [map_inv₀, norm_inv] at h1
    have h3 : |B| + 1 < ‖φ N a‖⁻¹ := (lt_inv_comm₀ (hpos N) (by positivity)).1 h2
    linarith [le_abs_self B]

end

theorem limitSetNonemptyStable_proof : LimitProperties := by
  intro K Ω _ _ φ 𝒰
  refine ⟨boundedValuationSubring φ 𝒰, fun a => ⟨Iff.rfl, ?_⟩⟩
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [boundedValuationSubring_valuation_lt_one_iff φ 𝒰 a ha]
    exact not_isBoundedAlongUltrafilter_inv_iff_tendsto φ 𝒰 a ha

end AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas
