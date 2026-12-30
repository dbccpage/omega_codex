import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantSymmetry.ProductIdentity
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantSymmetry.ProductRationality

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem ev_of (hJ3c : J3c) (hJh : PlaceDivisorSeventhStatement) (hJL : CurveWithFormSecondStatement) (hAv : PlaceDivisorSixthStatement) (hPv : PlaceDivisorSecondStatement) (hPc : GaloisActionFirstClause) : GaloisActionSecondClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Φ d hΦ hd
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨u, a, hJ⟩ := hJ3c p K k Ω hp hU C hC Φ d hd
  have hJ' : ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 →
      d (2 • C.κ - D) * (UnitDivisorProduct u D : Ω) = a * d D := hJ
  have dκ : B.degHom Ω C.F C.κ = (C.g : ℤ) - 1 := hC.1.2.2.2.2.2.2.2.2.2.1
  have dD0 : B.degHom Ω C.F Φ.D₀ = (C.g : ℤ) - 1 := Φ.hdeg
  obtain ⟨h0, -, -⟩ := hJh p K k Ω hp hU C hC.1 Φ d hd
  have d2 : (2 • C.κ - Φ.D₀).deg = (C.g : ℤ) - 1 := by
    change B.degHom Ω C.F _ = _
    rw [map_sub, map_nsmul, dκ, dD0]; ring
  have hs := mul_inv_unitDivisorProduct_mul_self_eq_one u a d C.κ Φ.D₀ (hJ' _ Φ.hdeg) (hJ' _ d2) h0
  have hr : ∀ V, ∃ r : Ωˣ, r * r = (u V)⁻¹ := fun V => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (((u V)⁻¹ : Ωˣ) : Ω) (n := 2) (by norm_num)
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact Units.ne_zero _ (by rw [← hz]; ring)
    refine ⟨Units.mk0 z hz0, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mk0, ← hz]; ring
  choose r hr using hr
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ((ε : ℤ) : Ω) = ((a * (UnitDivisorProduct u C.κ)⁻¹ : Ωˣ) : Ω) := by
    rcases mul_self_eq_one_iff.1 hs with he | he
    · exact ⟨1, by rw [he]; simp⟩
    · exact ⟨-1, by rw [he]; simp⟩
  refine ⟨UnitProductHomDegreeZero r, ε, ?_, ?_⟩
  · intro L X hL hFx
    have : IsAlgClosed L := hL.1
    rw [unitProductHomDegreeZero_apply]
    apply mem_of_sq_mem_of_isAlgClosed L
    have hm := unitDivisorProduct_mem_of_fixed hJh hJL hAv hPv hPc hp hU C hC.1 Φ d hΦ hd u a hJ' hs L hL
      (X : C.Dv) X.2 hFx
    have e : UnitDivisorProduct r (X : C.Dv) * UnitDivisorProduct r (X : C.Dv) = (UnitDivisorProduct u (X : C.Dv))⁻¹ :=
      eq_inv_of_mul_eq_one_left (unitDivisorProduct_sq u r hr _)
    rw [sq, ← Units.val_mul, e, Units.val_inv_eq_inv_val]
    exact inv_mem hm
  · intro X
    rw [unitProductHomDegreeZero_apply, unitProductHomDegreeZero_apply, hε]
    have hdp : (C.κ + (X : C.Dv)).deg = (C.g : ℤ) - 1 := by
      change B.degHom Ω C.F _ = _
      rw [map_add, dκ, show B.degHom Ω C.F (X : C.Dv) = 0 from X.2, add_zero]
    have h := unitDivisorProduct_neg_mul_eq u r hr a d C.κ (X : C.Dv) (hJ' _ hdp)
    simpa only [AddSubgroup.coe_neg] using h

end PadicSections.G.ThetaVarieties
