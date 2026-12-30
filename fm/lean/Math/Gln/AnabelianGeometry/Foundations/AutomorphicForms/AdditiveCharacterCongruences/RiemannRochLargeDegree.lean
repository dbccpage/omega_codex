import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.Statement
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.ClassInvariance

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]
theorem divisor_deg_add₆ (D E : B.HDiv ka K) : (D + E).deg = D.deg + E.deg :=
  (B.degHom ka K).map_add D E

theorem divisor_deg_sub₅ (D E : B.HDiv ka K) : (D - E).deg = D.deg - E.deg :=
  (B.degHom ka K).map_sub D E

theorem divisor_deg_single₄ (x : B.HPlace ka K) (n : ℤ) :
    B.HDiv.deg (Finsupp.single x n : B.HDiv ka K) = n * (x.deg : ℤ) := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem divisor_deg_sum₂ {ι : Type} (s : Finset ι) (f : ι → B.HDiv ka K) :
    (∑ i ∈ s, f i).deg = ∑ i ∈ s, (f i).deg :=
  map_sum (B.degHom ka K) f s

theorem finrank_riemannRochSpace_of_large_degree {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) (hb : FunctionFieldBasicProperties ka K) (D : B.HDiv ka K) (hD : 2 * g - 2 < D.deg) :
    (Module.finrank ka (B.LSp D) : ℤ) = D.deg + 1 - g := by
  have h0 : B.LSp (K0 - D) = ⊥ := hb.2.2.1 _ (by rw [divisor_deg_sub₅, hW.2.1]; omega)
  have h := hW.2.2.2.2.2.2.2 D
  rw [h0, finrank_bot] at h
  simpa using h


theorem exists_mem_LSp_not_mem_sub_single {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) (hb : FunctionFieldBasicProperties ka K) (A : B.HDiv ka K) (x : B.HPlace ka K)
    (hD : 2 * g - 2 < (A - Finsupp.single x 1).deg) :
    ∃ b : K, b ∈ B.LSp A ∧ b ∉ B.LSp (A - Finsupp.single x 1) := by
  by_contra hne
  push Not at hne
  have hle : B.LSp A ≤ B.LSp (A - Finsupp.single x 1) := fun b hb' => hne b hb'
  have := hb.2.1 (A - Finsupp.single x 1)
  have h1 := Submodule.finrank_mono hle
  have hx := (hb.2.2.2.2.2.2.1 x).1
  have e : (A - Finsupp.single x 1).deg = A.deg - x.deg := by
    rw [divisor_deg_sub₅, divisor_deg_single₄, one_mul]
  have r2 := finrank_riemannRochSpace_of_large_degree hW hb _ hD
  have r1 := finrank_riemannRochSpace_of_large_degree hW hb A (by omega)
  rw [e] at r2
  have h1' : (Module.finrank ka (B.LSp A) : ℤ) ≤ Module.finrank ka (B.LSp (A - Finsupp.single x 1)) :=
    Nat.cast_le.2 h1
  omega

theorem valuation_eq_one_of_not_mem_LSp_sub_single (hb : FunctionFieldBasicProperties ka K) {A : B.HDiv ka K} {x : B.HPlace ka K} (hA : A x = 0)
    {b : K} (h1 : b ∈ B.LSp A) (h2 : b ∉ B.LSp (A - Finsupp.single x 1)) :
    x.1.valuation b = 1 := by
  rw [mem_LSp_iff_inL₂] at h1 h2
  obtain ⟨t, ht⟩ := hb.1 x
  have hle : x.1.valuation b ≤ 1 := by
    have := h1 x t ht
    rwa [hA, neg_zero, zpow_zero] at this
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  apply h2
  intro V s hs
  by_cases hV : V = x
  · subst hV
    rw [Finsupp.sub_apply, Finsupp.single_eq_same, hA]
    norm_num
    exact hs.2 b hlt
  · have hz : (Finsupp.single x (1 : ℤ) : B.HDiv ka K) V = 0 := by
      rw [Finsupp.single_apply, if_neg (fun h => hV h.symm)]
    rw [Finsupp.sub_apply, hz, sub_zero]
    exact h1 V s hs

theorem valuation_lt_one_of_mem_LSp (hb : FunctionFieldBasicProperties ka K) {A : B.HDiv ka K} {V : B.HPlace ka K} (hA : A V ≤ -1)
    {b : K} (h1 : b ∈ B.LSp A) : V.1.valuation b < 1 := by
  rw [mem_LSp_iff_inL₂] at h1
  obtain ⟨t, ht⟩ := hb.1 V
  calc V.1.valuation b ≤ V.1.valuation t ^ (-(A V)) := h1 V t ht
    _ ≤ V.1.valuation t ^ (1 : ℤ) :=
        zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1.le (by omega)
    _ < 1 := by rw [zpow_one]; exact ht.1

theorem valuation_pow_card_residue_sub_one_lt_one [Finite ka] (hb : FunctionFieldBasicProperties ka K) (V : B.HPlace ka K) {b : K}
    (hv : V.1.valuation b = 1) :
    V.1.valuation (b ^ (Nat.card (PlaceResidueField ka K V) - 1) - 1) < 1 := by
  have hpos : 0 < Nat.card (PlaceResidueField ka K V) := by
    rw [(hb.2.2.2.2.2.2.1 V).2]; exact pow_pos Nat.card_pos _
  have : Finite (PlaceResidueField ka K V) := Nat.finite_of_card_ne_zero hpos.ne'
  let _ := Fintype.ofFinite (PlaceResidueField ka K V)
  have hbm : b ∈ V.1 := (V.1.valuation_le_one_iff b).1 hv.le
  let bb : V.1 := ⟨b, hbm⟩
  have hunit : IsUnit bb := (V.1.valuation_eq_one_iff bb).2 hv
  have hr : IsLocalRing.residue V.1 bb ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff]
    exact fun h => h hunit
  have hq := FiniteField.pow_card_sub_one_eq_one _ hr
  rw [Fintype.card_eq_nat_card] at hq
  have h0 : IsLocalRing.residue V.1 (bb ^ (Nat.card (PlaceResidueField ka K V) - 1) - 1) = 0 := by
    rw [map_sub, map_pow, hq, map_one, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff] at h0
  have h3 := (V.1.valuation_lt_one_iff _).1 h0
  simpa using h3

end FunctionFieldLFunctionRoots
end G
end PadicSections
