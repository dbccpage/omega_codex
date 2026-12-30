import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.Defs

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

section
variable {E F : Type} [Field E] [Field F] [Algebra E F]

theorem dlog_mul_of_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    PadicSections.O.dlog (k := E) (a * b) = PadicSections.O.dlog (k := E) a + PadicSections.O.dlog (k := E) b := by
  unfold PadicSections.O.dlog PadicSections.O.dd
  rw [Derivation.leibniz, smul_add, smul_smul, smul_smul, add_comm]
  congr 1
  · congr 1; field_simp
  · congr 1; field_simp

theorem dlog_one_eq : PadicSections.O.dlog (k := E) (1 : F) = 0 := by
  unfold PadicSections.O.dlog PadicSections.O.dd
  simp

theorem dlog_pow_of_ne_zero {a : F} (ha : a ≠ 0) (n : ℕ) :
    PadicSections.O.dlog (k := E) (a ^ n) = n • PadicSections.O.dlog (k := E) a := by
  induction n with
  | zero => simp [dlog_one_eq]
  | succ n ih =>
    rw [pow_succ, dlog_mul_of_ne_zero (pow_ne_zero _ ha) ha, ih, succ_nsmul]

theorem dlog_const (c : E) :
    PadicSections.O.dlog (k := E) (algebraMap E F c) = 0 := by
  unfold PadicSections.O.dlog PadicSections.O.dd
  rw [Derivation.map_algebraMap, smul_zero]

theorem place_valuation_algebraMap_eq_one₂₂ (V : HPlace E F) {c : E} (hc : c ≠ 0) :
    V.1.valuation (algebraMap E F c) = 1 := by
  have h1 : V.1.valuation (algebraMap E F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap E F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.1.valuation (algebraMap E F c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem isDivOf_mul₁₃ {f g : F} {D D' : HDiv E F} (hf : IsDivOf E F f D)
    (hg : IsDivOf E F g D') : IsDivOf E F (f * g) (D + D') := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv₁₅ {f : F} {D : HDiv E F} (hf : IsDivOf E F f D) :
    IsDivOf E F f⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_pow₁₁ {f : F} {D : HDiv E F} (hf : IsDivOf E F f D) (n : ℕ) :
    IsDivOf E F (f ^ n) ((n : ℤ) • D) := by
  intro V t ht
  rw [map_pow, hf V t ht, Finsupp.smul_apply, smul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

theorem isDivOf_algebraMap₂ {c : E} (hc : c ≠ 0) : IsDivOf E F (algebraMap E F c) 0 := by
  intro V t _
  rw [place_valuation_algebraMap_eq_one₂₂ V hc]
  simp

end

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem goodRed_mem_and_inv_mem_of_valuation_eq_one (G : V.GoodRed E O F Fb) {f : F} (hf : G.A.valuation f = 1) :
    f ∈ G.A ∧ f⁻¹ ∈ G.A := by
  refine ⟨(G.A.valuation_le_one_iff _).1 hf.le, (G.A.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, hf, inv_one]

theorem goodRed_exists_valuation_mul_inv_eq_one (G : V.GoodRed E O F Fb) {f : F} (hf : f ≠ 0) :
    ∃ c : E, c ≠ 0 ∧ G.A.valuation (f * algebraMap E F c⁻¹) = 1 := by
  obtain ⟨c, hc⟩ := G.val_surj f
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact hf hc
  refine ⟨c, hc0, ?_⟩
  have h0 : G.A.valuation (algebraMap E F c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc0
  rw [map_mul, map_inv₀, map_inv₀, hc, mul_inv_cancel₀ h0]

end

end K
end PadicSections
