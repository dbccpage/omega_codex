import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.LatticeShift

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem deriv_mem_riemannRochSpace_add_canonical (hCf : CurveWithFormSecondClause) (hDe2 : DerivationStatementTwo) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (D : C.Dv) (f : C.F) (hf : f ∈ B.LSp (p • D)) :
    Δ.dr f ∈ B.LSp (p • D + Δ.K₀) := by
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  rw [mem_riemannRochSpace_iff₄] at hf ⊢
  intro V t ht
  have hcf := hCf p K k Ω hp hU C hC V t ht
  have hde := (hDe2 p K k Ω hp hU C hC Δ).2.2.1 V t
  have hvt : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  have hdt : V.1.valuation (Δ.dr t) = V.1.valuation t ^ (-(Δ.K₀ V)) := Δ.hK V t ht
  have hdt0 : Δ.dr t ≠ 0 := by
    intro h0; rw [h0, map_zero] at hdt; exact (zpow_ne_zero _ hvt) hdt.symm
  set m : ℤ := (p • D) V with hm
  have hfm := hf V t ht
  have hcoef : ∀ j, m < j → C.cf V t j f = 0 := (hcf.2.2.1 f m).1 hfm
  have hpm : ((m : ℤ) : Ω) = 0 := by
    rw [hm, Finsupp.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  set g := Δ.dr f / Δ.dr t with hg
  have hgc : ∀ j, m < j → C.cf V t j g = 0 := by
    intro j hj
    have e := hde (j - 1) f ht
    rw [sub_add_cancel] at e
    rw [hg, e]
    rcases lt_or_eq_of_le (Int.le_sub_one_of_lt hj) with h | h
    · rw [hcoef _ h, mul_zero]
    · rw [← h, hpm, neg_zero, zero_mul]
  have hgv : V.1.valuation g ≤ V.1.valuation t ^ (-m) := (hcf.2.2.1 g m).2 hgc
  have hfe : Δ.dr f = g * Δ.dr t := by rw [hg, div_mul_cancel₀ _ hdt0]
  rw [hfe, map_mul, hdt, Finsupp.add_apply, neg_add, zpow_add₀ hvt]
  gcongr

end PadicSections.G.Mv
