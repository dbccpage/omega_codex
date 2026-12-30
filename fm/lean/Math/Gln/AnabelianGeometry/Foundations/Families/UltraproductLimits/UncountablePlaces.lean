import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.LargeSetStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Count

noncomputable section

namespace PadicSections
namespace G
namespace LimitPlacesUncountable

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness UltralimitFunctionField NewPointExtension

open Classical in
theorem limit_places_uncountable : UltralimitUncountable := by
  intro F _ U hU ix D X hX
  have hne : ∀ i, (X i).Nonempty := fun i => by
    rw [← Set.encard_pos]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos i) (hX i)
  have heq : ∀ P Q, D.pl P = D.pl Q ↔ ∀ᶠ i in (U : Filter ℕ), P i = Q i :=
    D.lay.2.2.2.2.2.2.2.2.2.2.2.1
  intro hc
  let x0 : ∀ i, HPlace F.k (F.L (ix i)) := fun i => (hne i).some
  have hx0 : x0 ∈ {x : ∀ i, HPlace F.k (F.L (ix i)) | ∀ i, x i ∈ X i} := fun i => (hne i).some_mem
  obtain ⟨f, hf⟩ := hc.exists_eq_range ⟨_, Set.mem_image_of_mem D.pl hx0⟩
  have hfc : ∀ n, ∃ c : ∀ i, HPlace F.k (F.L (ix i)), (∀ i, c i ∈ X i) ∧ D.pl c = f n := by
    intro n
    have : f n ∈ D.pl '' {x : ∀ i, HPlace F.k (F.L (ix i)) | ∀ i, x i ∈ X i} := by
      rw [hf]; exact Set.mem_range_self n
    obtain ⟨c, hc1, hc2⟩ := this
    exact ⟨c, hc1, hc2⟩
  choose c hcX hcf using hfc
  haveI : ∀ i, Nonempty (HPlace F.k (F.L (ix i))) := fun i => ⟨x0 i⟩
  have hZ : ∀ N : ℕ, ∀ᶠ i in (U : Filter ℕ), (N : ℕ∞) ≤ (X i).encard := by
    intro N
    have h1 : ∀ᶠ i in (Filter.cofinite : Filter ℕ), N ≤ i := by
      rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop N
    filter_upwards [hU h1] with i hi
    exact le_trans (by exact_mod_cast Nat.le_succ_of_le hi) (hX i)
  obtain ⟨z, hzX, hzc⟩ := infiniteSetAvoidance_U8 U hU (fun i => HPlace F.k (F.L (ix i))) X hZ c
  let z' : ∀ i, HPlace F.k (F.L (ix i)) := fun i => if z i ∈ X i then z i else x0 i
  have hz'X : ∀ i, z' i ∈ X i := by
    intro i; by_cases h : z i ∈ X i
    · simp only [z', if_pos h]; exact h
    · simp only [z', if_neg h]; exact hx0 i
  have hzz' : ∀ᶠ i in (U : Filter ℕ), z' i = z i := by
    filter_upwards [hzX] with i hi
    simp only [z', if_pos hi]
  have hmem : D.pl z' ∈ Set.range f := by
    rw [← hf]; exact Set.mem_image_of_mem D.pl hz'X
  obtain ⟨n, hn⟩ := hmem
  have h2 : D.pl z' = D.pl (c n) := by rw [hcf n, hn]
  have h3 := (heq _ _).1 h2
  apply hzc n
  filter_upwards [h3, hzz'] with i h3i hzi
  rw [← hzi, h3i]

end LimitPlacesUncountable
end G
end PadicSections
