import Mathlib

namespace PadicSections.G.DivisibleUnitQuotient

theorem hdiv {Ω : Type} [Field Ω] [IsAlgClosed Ω] (H : Subgroup Ωˣ) (d : Additive (Ωˣ ⧸ H)) (n : ℤ)
    (hn : n ≠ 0) : ∃ e : Additive (Ωˣ ⧸ H), n • e = d := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul d)
  have hd : d = Additive.ofMul (QuotientGroup.mk u : Ωˣ ⧸ H) := by rw [hu]; rfl
  subst hd
  have hk : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (u : Ω) hk
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hk.ne'] at hw
    exact u.ne_zero hw.symm
  have hW : Units.mk0 w hw0 ^ n.natAbs = u := Units.ext (by simp [hw])
  have e0 : n.natAbs • Additive.ofMul (QuotientGroup.mk (Units.mk0 w hw0) : Ωˣ ⧸ H) =
      Additive.ofMul (QuotientGroup.mk u : Ωˣ ⧸ H) := by
    rw [← ofMul_pow, ← QuotientGroup.mk_pow, hW]
  rcases Int.natAbs_eq n with h | h
  · refine ⟨Additive.ofMul (QuotientGroup.mk (Units.mk0 w hw0) : Ωˣ ⧸ H), ?_⟩
    rw [h, natCast_zsmul, e0]
  · refine ⟨-Additive.ofMul (QuotientGroup.mk (Units.mk0 w hw0) : Ωˣ ⧸ H), ?_⟩
    rw [h, neg_smul, smul_neg, neg_neg, natCast_zsmul, e0]

noncomputable def divisibleByUnitsQuotient {Ω : Type} [Field Ω] [IsAlgClosed Ω] (H : Subgroup Ωˣ) :
    DivisibleBy (Additive (Ωˣ ⧸ H)) ℤ where
  div d n := if h : n = 0 then 0 else Classical.choose (hdiv H d n h)
  div_zero d := by simp
  div_cancel {n} d hn := by
    simp only [dif_neg hn]
    exact Classical.choose_spec (hdiv H d n hn)

end PadicSections.G.DivisibleUnitQuotient
