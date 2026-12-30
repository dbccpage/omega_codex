import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FunctionFields.ZerosNearPlace.ValuesAtPlaces

namespace AbsoluteGrothendieck.W83.GenusFunctionFields
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsAlgClosed K] {F : Type} [Field F]
  [Algebra (RatFunc K) F] [FiniteDimensional (RatFunc K) F] [Algebra K F] [IsScalarTower K (RatFunc K) F]
  (Q : ℕ → Place K F) (𝒰 : Ultrafilter ℕ)

def ne_Bd (f : F) : Prop :=
  ∃ B : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ∃ c : K, ‖c‖ ≤ B ∧ (Q N).1.valuation (f - algebraMap K F c) < 1

theorem ne_bd_const (c : K) : ne_Bd Q 𝒰 (algebraMap K F c) :=
  ⟨‖c‖, Eventually.of_forall fun N => ⟨c, le_rfl, by simp⟩⟩

theorem ne_bd_add {f g : F} (hf : ne_Bd Q 𝒰 f) (hg : ne_Bd Q 𝒰 g) : ne_Bd Q 𝒰 (f + g) := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  refine ⟨B + C, (hB.and hC).mono fun N ⟨⟨c, h1, h2⟩, ⟨d, h3, h4⟩⟩ => ⟨c + d, ?_, ne_add (Q N) h2 h4⟩⟩
  exact (norm_add_le c d).trans (add_le_add h1 h3)

theorem ne_bd_mul {f g : F} (hf : ne_Bd Q 𝒰 f) (hg : ne_Bd Q 𝒰 g) : ne_Bd Q 𝒰 (f * g) := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  refine ⟨B * C, (hB.and hC).mono fun N ⟨⟨c, h1, h2⟩, ⟨d, h3, h4⟩⟩ => ⟨c * d, ?_, ne_mul (Q N) h2 h4⟩⟩
  rw [norm_mul]
  exact mul_le_mul h1 h3 (norm_nonneg _) ((norm_nonneg _).trans h1)

theorem ne_bd_neg {f : F} (hf : ne_Bd Q 𝒰 f) : ne_Bd Q 𝒰 (-f) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, hB.mono fun N ⟨c, h1, h2⟩ => ⟨-c, by rw [norm_neg]; exact h1, ne_neg (Q N) h2⟩⟩

theorem ne_bd_or_inv (f : F) : ne_Bd Q 𝒰 f ∨ ne_Bd Q 𝒰 f⁻¹ := by
  have key : ∀ N, (∃ c : K, ‖c‖ ≤ 1 ∧ (Q N).1.valuation (f - algebraMap K F c) < 1) ∨
      (∃ c : K, ‖c‖ ≤ 1 ∧ (Q N).1.valuation (f⁻¹ - algebraMap K F c) < 1) := by
    intro N
    by_cases hf : f ∈ (Q N).1
    · obtain ⟨c, hc⟩ := exists_value_thm (Q N) hf
      by_cases h1 : ‖c‖ ≤ 1
      · exact Or.inl ⟨c, h1, hc⟩
      · have hc0 : c ≠ 0 := by rintro rfl; simp at h1
        refine Or.inr ⟨c⁻¹, ?_, ne_inv (Q N) hc0 hc⟩
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (not_le.mp h1).le
    · exact Or.inr ⟨0, by simp, ne_inv_zero (Q N) hf⟩
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall key) with h | h
  · exact Or.inl ⟨1, h⟩
  · exact Or.inr ⟨1, h⟩

def ne_O : ValuationSubring F where
  carrier := {a | ne_Bd Q 𝒰 a}
  zero_mem' := by simpa using ne_bd_const Q 𝒰 0
  one_mem' := by simpa using ne_bd_const Q 𝒰 1
  add_mem' := fun ha hb => ne_bd_add Q 𝒰 ha hb
  mul_mem' := fun ha hb => ne_bd_mul Q 𝒰 ha hb
  neg_mem' := fun ha => ne_bd_neg Q 𝒰 ha
  mem_or_inv_mem' := ne_bd_or_inv Q 𝒰

theorem ne_mem_O (a : F) : a ∈ ne_O Q 𝒰 ↔ ne_Bd Q 𝒰 a := Iff.rfl

end

end AbsoluteGrothendieck.W83.GenusFunctionFields
