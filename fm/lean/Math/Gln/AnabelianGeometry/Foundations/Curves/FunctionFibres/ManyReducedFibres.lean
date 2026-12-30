import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.MoebiusIdentities

namespace PadicSections
namespace G

open PadicSections.B

def HasManyReducedFibres (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (g : L) : Prop :=
  ∀ S : Finset k, ∃ a b : k, a ∉ S ∧ b ∉ S ∧ a ≠ b ∧ ∃ Ea Eb : HDiv k L,
    IsDivOf k L (g - algebraMap k L a) Ea ∧ IsDivOf k L (g - algebraMap k L b) Eb ∧
      IsReducedDivisor (Ea - Eb)

variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']

theorem sub_algebraMap_ne_zero_of_nonconstant {g : L} (hg : IsNonconstantFunction k g) (x : k) : g - algebraMap k L x ≠ 0 := by
  intro h
  exact hg ⟨x, (sub_eq_zero.1 h).symm⟩

theorem divisor_sub_const_ne_zero_of_nonconstant (hB : FunctionFieldDivisorFacts k L) {g : L} (hg : IsNonconstantFunction k g) (x : k) {F : HDiv k L}
    (hF : IsDivOf k L (g - algebraMap k L x) F) : F ≠ 0 := by
  rintro rfl
  obtain ⟨c, hc⟩ := hB.cst _ hF
  exact hg ⟨c + x, by rw [map_add, ← hc]; ring⟩

theorem exists_isDivOf_sub_const_pushforward_of_reducedFibres (hB : FunctionFieldDivisorFacts k L) (hB' : FunctionFieldDivisorFacts k' L') (be : HPlace k L ≃ HPlace k' L')
    (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
    (hR : ∀ (h : L) (E : HDiv k L), IsNonconstantFunction k h → IsDivOf k L h E → IsReducedDivisor E → E ≠ 0 →
      ∀ h' : L', IsDivOf k' L' h' (DivisorPushforward be E) → FibrePropertyOf be h h')
    {g : L} (hg : IsNonconstantFunction k g) (hgood : HasManyReducedFibres k g) {Eg : HDiv k L} (hEg : IsDivOf k L g Eg)
    {g' : L'} (hg' : IsDivOf k' L' g' (DivisorPushforward be Eg)) (c : k) :
    ∃ c' : k', ∀ F : HDiv k L, IsDivOf k L (g - algebraMap k L c) F →
      IsDivOf k' L' (g' - algebraMap k' L' c') (DivisorPushforward be F) := by
  classical
  obtain ⟨a, b, ha, hb, hab, Ea, Eb, hEa, hEb, hred⟩ := hgood {0, c}
  have hb0 : b ≠ 0 := fun h => hb (by simp [h])
  have hbc : b ≠ c := fun h => hb (by simp [h])
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  set u := (g - algebraMap k L a) * (g - algebraMap k L b)⁻¹ with hu_def
  have hu : IsDivOf k L u (Ea - Eb) := by
    rw [sub_eq_add_neg]; exact isDivOf_mul_add₇ hEa (isDivOf_inv₄ hEb)
  have hun : IsNonconstantFunction k u := by
    by_contra h
    exact not_isNonconstantFunction_of_moebius hab (sub_algebraMap_ne_zero_of_nonconstant hg b) hu_def h hg
  have hu0 : u ≠ 0 := ne_zero_of_isDivOf_of_nonempty hB.ne hB.unif hu
  have hE0 : Ea - Eb ≠ 0 := by
    intro h
    rw [h] at hu
    obtain ⟨x, hx⟩ := hB.cst _ hu
    exact hun ⟨x, hx.symm⟩
  obtain ⟨u', hu'0, hu'⟩ := (hprin _).1 ⟨u, hu0, hu⟩
  have exists_place_above₆ := hR u _ hun hu hred hE0 u' hu'
  obtain ⟨t1, h1⟩ := exists_place_above₆ 1
  obtain ⟨t0, h0⟩ := exists_place_above₆ ((a - 0) / (b - 0))
  obtain ⟨tc, hc⟩ := exists_place_above₆ ((a - c) / (b - c))
  have hA := h1 (-Eb) (by
    rw [moebius_sub_one (sub_algebraMap_ne_zero_of_nonconstant hg b)]
    exact isDivOf_const_mul hba (isDivOf_inv₄ hEb))
  have hZ := h0 (Eg - Eb) (by
    rw [moebius_sub_const_eq (sub_algebraMap_ne_zero_of_nonconstant hg b) (sub_ne_zero.1 (by simpa using hb0) : b ≠ 0), sub_eq_add_neg Eg]
    refine isDivOf_const_mul (div_ne_zero hba (by simpa using hb0)) (isDivOf_mul_add₇ ?_ (isDivOf_inv₄ hEb))
    simpa using hEg)
  have hA0 : u' - algebraMap k' L' t1 ≠ 0 := ne_zero_of_isDivOf_of_nonempty hB'.ne hB'.unif hA
  have hf0 : IsDivOf k' L' ((u' - algebraMap k' L' t0) * (u' - algebraMap k' L' t1)⁻¹)
      (DivisorPushforward be Eg) := by
    have e : DivisorPushforward be Eg = DivisorPushforward be (Eg - Eb) + -DivisorPushforward be (-Eb) := by
      simp [map_sub, map_neg]
    rw [e]
    exact isDivOf_mul_add₇ hZ (isDivOf_inv₄ hA)
  have hf00 := ne_zero_of_isDivOf_of_nonempty hB'.ne hB'.unif hf0
  have hg'0 := ne_zero_of_isDivOf_of_nonempty hB'.ne hB'.unif hg'
  obtain ⟨la, hla⟩ := hB'.cst (g' * ((u' - algebraMap k' L' t0) * (u' - algebraMap k' L' t1)⁻¹)⁻¹)
    (by simpa using isDivOf_mul_add₇ hg' (isDivOf_inv₄ hf0))
  have hgeq : g' = algebraMap k' L' la *
      ((u' - algebraMap k' L' t0) * (u' - algebraMap k' L' t1)⁻¹) := by
    rw [← hla, inv_mul_cancel_right₀ hf00]
  have hla0 : la ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hgeq
    exact hg'0 hgeq
  have hEg0 : Eg ≠ 0 := by simpa using divisor_sub_const_ne_zero_of_nonconstant hB hg 0 (by simpa using hEg)
  have h10 : t1 ≠ t0 := by
    intro e
    rw [← e, mul_inv_cancel₀ hA0, mul_one] at hgeq
    have h2 : IsDivOf k' L' g' 0 := by rw [hgeq]; exact isDivOf_const_zero hla0
    have h3 := eq_of_isDivOf_of_isDivOf hB'.unif hg' h2
    exact hEg0 (divisorPushforward_injective be (h3.trans (map_zero _).symm))
  have hsh : ∀ F : HDiv k L, IsDivOf k L (g - algebraMap k L c) F →
      IsDivOf k' L' (u' - algebraMap k' L' tc) (DivisorPushforward be (F - Eb)) := by
    intro F hF
    refine hc (F - Eb) ?_
    rw [moebius_sub_const_eq (sub_algebraMap_ne_zero_of_nonconstant hg b) hbc, sub_eq_add_neg F]
    exact isDivOf_const_mul (div_ne_zero hba (sub_ne_zero.2 hbc)) (isDivOf_mul_add₇ hF (isDivOf_inv₄ hEb))
  by_cases h1c : t1 = tc
  · refine ⟨0, fun F hF => absurd ?_ (divisor_sub_const_ne_zero_of_nonconstant hB hg c hF)⟩
    have hC := hsh F hF
    rw [← h1c] at hC
    have h3 := divisorPushforward_injective be (eq_of_isDivOf_of_isDivOf hB'.unif hC hA)
    have h4 := congrArg (· + Eb) h3
    simpa using h4
  · refine ⟨la - la * (t1 - t0) / (t1 - tc), fun F hF => ?_⟩
    have hC := hsh F hF
    rw [moebius_inverse_sub_const_eq h1c hA0 hgeq]
    have hmu : la * (t1 - t0) / (t1 - tc) ≠ 0 :=
      div_ne_zero (mul_ne_zero hla0 (sub_ne_zero.2 h10)) (sub_ne_zero.2 h1c)
    have e : DivisorPushforward be F = DivisorPushforward be (F - Eb) + -DivisorPushforward be (-Eb) := by
      simp [map_sub, map_neg]
    rw [e]
    exact isDivOf_const_mul hmu (isDivOf_mul_add₇ hC (isDivOf_inv₄ hA))

end G
end PadicSections
