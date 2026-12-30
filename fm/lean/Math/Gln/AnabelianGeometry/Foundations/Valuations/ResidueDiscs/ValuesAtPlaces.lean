import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B

variable {Om F : Type} [Field Om] [Field F] [Algebra Om F]

theorem place_valuation_algebraMap_le_one₃ (P : HPlace Om F) (c : Om) :
    P.1.valuation (algebraMap Om F c) ≤ 1 :=
  (P.1.valuation_le_one_iff _).2 (P.2.1 c)

theorem place_valuation_algebraMap_eq_one₁₁ (P : HPlace Om F) {c : Om} (hc : c ≠ 0) :
    P.1.valuation (algebraMap Om F c) = 1 := by
  have h1 := place_valuation_algebraMap_le_one₃ P c
  have h2 := place_valuation_algebraMap_le_one₃ P c⁻¹
  rw [map_inv₀, map_inv₀] at h2
  have hpos : 0 < P.1.valuation (algebraMap Om F c) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem value_unique_of_valuation_sub_lt_one (P : HPlace Om F) {f : F} {a b : Om}
    (ha : P.1.valuation (f - algebraMap Om F a) < 1)
    (hb : P.1.valuation (f - algebraMap Om F b) < 1) : a = b := by
  by_contra hab
  have e : algebraMap Om F (a - b) = (f - algebraMap Om F b) - (f - algebraMap Om F a) := by
    rw [map_sub]; ring
  have h := place_valuation_algebraMap_eq_one₁₁ P (sub_ne_zero.2 hab)
  rw [e] at h
  have := Valuation.map_sub P.1.valuation (f - algebraMap Om F b) (f - algebraMap Om F a)
  rw [h] at this
  exact absurd (this.trans_lt (max_lt hb ha)) (lt_irrefl _)

theorem valuation_le_one_of_valuation_sub_lt_one (P : HPlace Om F) {f : F} {a : Om}
    (ha : P.1.valuation (f - algebraMap Om F a) < 1) : P.1.valuation f ≤ 1 := by
  have e : f = (f - algebraMap Om F a) + algebraMap Om F a := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le ha.le (place_valuation_algebraMap_le_one₃ P a))

theorem valuation_mul_sub_mul_lt_one₆ (P : HPlace Om F) {f f' : F} {a b : Om}
    (ha : P.1.valuation (f - algebraMap Om F a) < 1)
    (hb : P.1.valuation (f' - algebraMap Om F b) < 1) :
    P.1.valuation (f * f' - algebraMap Om F (a * b)) < 1 := by
  have e : f * f' - algebraMap Om F (a * b) =
      f * (f' - algebraMap Om F b) + algebraMap Om F b * (f - algebraMap Om F a) := by
    rw [map_mul]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_le_one_of_valuation_sub_lt_one P ha)) hb
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_valuation_algebraMap_le_one₃ P b)) ha

theorem valuation_eq_one_of_valuation_sub_lt_one (P : HPlace Om F) {f : F} {a : Om} (h0 : a ≠ 0)
    (ha : P.1.valuation (f - algebraMap Om F a) < 1) : P.1.valuation f = 1 := by
  rw [← place_valuation_algebraMap_eq_one₁₁ P h0]
  exact Valuation.map_eq_of_sub_lt _ (by rw [place_valuation_algebraMap_eq_one₁₁ P h0]; exact ha)

theorem valuation_inv_sub_inv_lt_one₃ (P : HPlace Om F) {f : F} {a : Om} (h0 : a ≠ 0)
    (ha : P.1.valuation (f - algebraMap Om F a) < 1) :
    P.1.valuation (f⁻¹ - algebraMap Om F a⁻¹) < 1 := by
  have hf1 := valuation_eq_one_of_valuation_sub_lt_one P h0 ha
  have hf0 : f ≠ 0 := by
    intro h; rw [h, map_zero] at hf1; exact zero_ne_one hf1
  have ha0 : algebraMap Om F a ≠ 0 := (map_ne_zero _).2 h0
  have e : f⁻¹ - algebraMap Om F a⁻¹ = -(f - algebraMap Om F a) * f⁻¹ * (algebraMap Om F a)⁻¹ := by
    rw [map_inv₀]; field_simp; ring
  rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀, map_inv₀, hf1,
    place_valuation_algebraMap_eq_one₁₁ P h0]
  simpa using ha

end FrobeniusTraceConstantExtension
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B

variable {Om F : Type} [Field Om] [Field F] [Algebra Om F]

theorem valuation_aut_sub_lt_one_of_push_eq (σ : ConstantPreservingAut₃ Om F) (ρ : Om → Om)
    (hσ : ∀ x : Om, σ.σ (algebraMap Om F x) = algebraMap Om F (ρ x)) (P : HPlace Om F)
    (hP : HPlace.push σ P = P) {f : F} {a : Om}
    (ha : P.1.valuation (f - algebraMap Om F a) < 1) :
    P.1.valuation (σ.σ f - algebraMap Om F (ρ a)) < 1 := by
  have e : σ.σ f - algebraMap Om F (ρ a) = σ.σ (f - algebraMap Om F a) := by
    rw [map_sub, hσ]
  have h := (HPlace.push_lt_iff σ P (σ.σ (f - algebraMap Om F a)) 1).2 (by simpa using ha)
  rw [hP, map_one] at h
  rw [e]; exact h

theorem isDivOf_aut_push (s : ConstantPreservingAut₃ Om F) {f : F} {D : HDiv Om F} (h : IsDivOf Om F f D) :
    IsDivOf Om F (s.σ f) (HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact h V _ (IsUnif.of_push s V ht)

theorem isDivOf_mul_add₈ {f g : F} {D D' : HDiv Om F} (hf : IsDivOf Om F f D)
    (hg : IsDivOf Om F g D') : IsDivOf Om F (f * g) (D + D') := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv_neg₅ {f : F} {D : HDiv Om F} (hf : IsDivOf Om F f D) :
    IsDivOf Om F f⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_pow_smul {f : F} {D : HDiv Om F} (hf : IsDivOf Om F f D) (n : ℕ) :
    IsDivOf Om F (f ^ n) ((n : ℤ) • D) := by
  intro V t ht
  rw [map_pow, hf V t ht, Finsupp.smul_apply, smul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

theorem valuation_eq_one_of_isDivOf_of_exists_isUnif {f : F} {D : HDiv Om F} (hf : IsDivOf Om F f D) (P : HPlace Om F)
    (hU : ∃ t : F, IsUnif P t) (hP : D P = 0) : P.1.valuation f = 1 := by
  obtain ⟨t, ht⟩ := hU
  rw [hf P t ht, hP, zpow_zero]

theorem valuation_eq_of_isDivOf_apply_eq {f g : F} {D D' : HDiv Om F} (hf : IsDivOf Om F f D)
    (hg : IsDivOf Om F g D') (P : HPlace Om F) (hU : ∃ t : F, IsUnif P t) (hP : D P = D' P) :
    P.1.valuation f = P.1.valuation g := by
  obtain ⟨t, ht⟩ := hU
  rw [hf P t ht, hg P t ht, hP]

theorem hDiv_push_single_of_push_eq (s : ConstantPreservingAut₃ Om F) (P : HPlace Om F) (hP : HPlace.push s P = P)
    (m : ℤ) : HDiv.push s (Finsupp.single P m) = Finsupp.single P m := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hP]

theorem hDiv_push_apply_eq_inv (s : ConstantPreservingAut₃ Om F) (D : HDiv Om F) (P : HPlace Om F) :
    HDiv.push s D P = D (HPlace.push s.inv P) := by
  conv_lhs => rw [← HPlace.push_inv s P]
  exact HDiv.push_apply s D _

end FrobeniusTraceConstantExtension
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem goodRed_red_mul₅ (G : GoodRed E O F Fb) {f g : F} (hf : f ∈ G.A) (hg : g ∈ G.A) :
    G.red (f * g) = G.red f * G.red g := by
  rw [Defs_red_mem G hf, Defs_red_mem G hg, Defs_red_mem G (mul_mem hf hg), ← map_mul]
  rfl

theorem goodRed_red_sub₃ (G : GoodRed E O F Fb) {f g : F} (hf : f ∈ G.A) (hg : g ∈ G.A) :
    G.red (f - g) = G.red f - G.red g := by
  rw [Defs_red_mem G hf, Defs_red_mem G hg, Defs_red_mem G (sub_mem hf hg), ← map_sub]
  rfl

theorem goodRed_red_one₂ (G : GoodRed E O F Fb) : G.red 1 = 1 := by
  rw [Defs_red_mem G (one_mem G.A), ← map_one G.res]
  rfl

theorem goodRed_red_pow (G : GoodRed E O F Fb) {f : F} (hf : f ∈ G.A) (n : ℕ) :
    G.red (f ^ n) = G.red f ^ n := by
  induction n with
  | zero => simpa using goodRed_red_one₂ G
  | succ m ih => rw [pow_succ, goodRed_red_mul₅ G (pow_mem hf m) hf, ih, pow_succ]

theorem goodRed_red_eq_of_valuation_sub_lt_one (G : GoodRed E O F Fb) {f g : F} (hf : f ∈ G.A) (hg : g ∈ G.A)
    (h : G.A.valuation (f - g) < 1) : G.red f = G.red g := by
  have h0 : G.red (f - g) = 0 := by
    rw [Defs_red_mem G (sub_mem hf hg)]
    exact (G.res_eq_zero ⟨f - g, sub_mem hf hg⟩).2 h
  rw [goodRed_red_sub₃ G hf hg] at h0
  exact sub_eq_zero.1 h0

end FrobeniusTraceConstantExtension
end G
end PadicSections
