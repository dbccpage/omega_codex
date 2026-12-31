import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.ChoiceOfNet
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem divisor_algebraMap_eq_zero [IsAlgClosed k] (hF : IsFunField k F) {c : k} {D : HDiv k F}
    (hD : IsDivOf k F (algebraMap k F c) D) : D = 0 := by
  ext V
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
  have h := hD V t ht
  have ht0 := Voc_unif_ne_zero V ht
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, Valuation.map_zero] at h
    exact absurd h.symm (zpow_ne_zero _ ht0)
  · have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
    have h3 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    have h4 : V.1.valuation (algebraMap k F c) = 1 := by
      apply le_antisymm h1
      by_contra hlt
      push Not at hlt
      have := mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt h2
      rw [h3] at this
      exact lt_irrefl _ this
    rw [h4, ← zpow_zero (V.1.valuation t)] at h
    have := zpow_right_injective₀ (zero_lt_iff.2 ht0) ht.1.ne h
    simpa using this.symm

theorem poleDivisor_sub_of_disjoint {Z B : HDiv k F} (hZ : 0 ≤ Z) (hB : 0 ≤ B) (hZB : ∀ V, Z V = 0 ∨ B V = 0) :
    PadicSections.O.DivisorPolePart₂ (Z - B) = B := by
  ext V
  simp only [PadicSections.O.DivisorPolePart₂, Finsupp.mapRange_apply, Finsupp.sub_apply]
  have h1 := Finsupp.le_def.1 hZ V
  have h2 := Finsupp.le_def.1 hB V
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h1 h2
  rcases hZB V with h | h <;> rw [h] <;> omega

theorem transcendental_of_pole_divisor_ne_zero [IsAlgClosed k] (hF : IsFunField k F) {f : F} {Z B : HDiv k F}
    (hf : IsDivOf k F f (Z - B)) (hZB : ∀ V, Z V = 0 ∨ B V = 0) (hB : B ≠ 0) :
    Transcendental k f := by
  intro ha
  obtain ⟨c, rfl⟩ := hF.2.2 f ha
  have h0 := divisor_algebraMap_eq_zero hF hf
  apply hB
  ext V
  have := congrArg (fun D : HDiv k F => D V) h0
  simp only [Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at this
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  rcases hZB V with h | h <;> omega

theorem finrank_dvd_deg_pole_divisor [IsAlgClosed k] (hF : IsFunField k F) {f : F} {Z B : HDiv k F}
    (hf : IsDivOf k F f (Z - B)) (hZ : 0 ≤ Z) (hB : 0 ≤ B) (hZB : ∀ V, Z V = 0 ∨ B V = 0)
    (hB0 : B ≠ 0) (L : IntermediateField k F) (hL : f ∈ L) :
    (Module.finrank L F : ℤ) ∣ HDiv.deg B := by
  have hT := transcendental_of_pole_divisor_ne_zero hF hf hZB hB0
  obtain ⟨-, h2⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds k F hF f hT
  obtain ⟨-, h3⟩ := h2 _ hf
  rw [poleDivisor_sub_of_disjoint hZ hB hZB] at h3
  rw [← h3]
  have hle : IntermediateField.adjoin k {f} ≤ L := IntermediateField.adjoin_simple_le_iff.2 hL
  exact Int.natCast_dvd_natCast.2 (IntermediateField.finrank_dvd_of_le_left hle)

theorem netGeneratesField_holds (p : ℕ) : NetGeneratesField k F p := by
  intro y g Z B0 W H G
  obtain ⟨hFF, hk, -, -, -, hy, hZ, hZB, hB0, hB0ne⟩ := H
  obtain ⟨hW, hWne, -, hgcd, ⟨Zg, hg, hZg, hZgW⟩, -⟩ := G
  have := hk
  have hyL : y ∈ IntermediateField.adjoin k ({y, g} : Set F) :=
    IntermediateField.subset_adjoin _ _ (by simp)
  have hgL : g ∈ IntermediateField.adjoin k ({y, g} : Set F) :=
    IntermediateField.subset_adjoin _ _ (by simp)
  have h1 := finrank_dvd_deg_pole_divisor hFF hy hZ hB0.1 hZB hB0ne _ hyL
  have h2 := finrank_dvd_deg_pole_divisor hFF hg hZg hW.1 hZgW hWne _ hgL
  have h3 := Int.dvd_gcd h2 h1
  rw [hgcd] at h3
  have h4 : Module.finrank (IntermediateField.adjoin k ({y, g} : Set F)) F = 1 :=
    Nat.dvd_one.1 (by exact_mod_cast h3)
  exact IntermediateField.finrank_eq_one_iff_eq_top.1 h4

end G
end PadicSections
