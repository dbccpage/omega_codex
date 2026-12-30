import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ResidueMap

noncomputable section

namespace PadicSections
namespace G

theorem combination_eq_const_mul_primitive {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L]
    [Algebra k L] [Field F] [Algebra Om F] [Algebra L F] {O : ValuationSubring Om}
    [Algebra (IsLocalRing.ResidueField O) L]
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (hres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    {M : Subring F} {red : M →+* L} (hO : ConstantsReduceByResidue O M red)
    (hL : ∀ a : L, ∃ h : algebraMap L F a ∈ M, red ⟨_, h⟩ = a)
    {ι : Type} (b : ι → L) (hb : LinearIndependent k b) (s : Finset ι) (c : ι → Om)
    (hne : ∃ i ∈ s, c i ≠ 0) :
    ∃ j ∈ s, c j ≠ 0 ∧ (∀ i ∈ s, c i / c j ∈ O) ∧ ∃ m : M, red m ≠ 0 ∧
      ∑ i ∈ s, algebraMap Om F (c i) * algebraMap L F (b i) = algebraMap Om F (c j) * m := by
  classical
  have hne' : (s.filter (fun i => c i ≠ 0)).Nonempty := by
    obtain ⟨i, hi, h⟩ := hne; exact ⟨i, Finset.mem_filter.2 ⟨hi, h⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ (fun i => O.valuation (c i)) hne'
  obtain ⟨hjs, hj0⟩ := Finset.mem_filter.1 hj
  have hq : ∀ i, i ∈ s → c i / c j ∈ O := by
    intro i hi
    by_cases h0 : c i = 0
    · rw [h0, zero_div]; exact O.zero_mem
    rw [← O.valuation_le_one_iff, map_div₀]
    have hvj : O.valuation (c j) ≠ 0 := by simpa using hj0
    rw [div_le_one₀ (zero_lt_iff.2 hvj)]
    exact hmax i (Finset.mem_filter.2 ⟨hi, h0⟩)
  let a : ι → k := fun i =>
    if h : c i / c j ∈ O then (hsurj (IsLocalRing.residue O ⟨_, h⟩)).choose else 0
  have ha : ∀ i (hi : c i / c j ∈ O), algebraMap (IsLocalRing.ResidueField O) L
      (IsLocalRing.residue O ⟨_, hi⟩) = algebraMap k L (a i) := by
    intro i hi
    simp only [a, dif_pos hi]
    obtain ⟨h1, h2⟩ := (hsurj (IsLocalRing.residue O ⟨_, hi⟩)).choose_spec
    calc _ = algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h1⟩) := by
            rw [h2]
      _ = _ := hres _ h1
  let mM : M := ∑ i ∈ s.attach, (⟨_, (hO ⟨_, hq i.1 i.2⟩).1⟩ : M) * ⟨_, (hL (b i.1)).1⟩
  have hmF : (mM : F) = ∑ i ∈ s, algebraMap Om F (c i / c j) * algebraMap L F (b i) := by
    simp only [mM, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul]
    exact Finset.sum_attach s (fun i => algebraMap Om F (c i / c j) * algebraMap L F (b i))
  have hred : red mM = ∑ i ∈ s, a i • b i := by
    simp only [mM, map_sum, map_mul]
    rw [← Finset.sum_attach s (fun i => a i • b i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(hO ⟨_, hq i.1 i.2⟩).2, (hL (b i.1)).2, ha i.1 (hq i.1 i.2), Algebra.smul_def]
  refine ⟨j, hjs, hj0, hq, mM, ?_, ?_⟩
  · rw [hred]
    intro h0
    have := linearIndependent_iff'.1 hb s a h0 j hjs
    have h1 := ha j (hq j hjs)
    rw [this, map_zero] at h1
    have : (⟨c j / c j, hq j hjs⟩ : O) = 1 := Subtype.ext (div_self hj0)
    rw [this, map_one, map_one] at h1
    exact one_ne_zero h1
  · rw [hmF, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hj0]

end G
end PadicSections
