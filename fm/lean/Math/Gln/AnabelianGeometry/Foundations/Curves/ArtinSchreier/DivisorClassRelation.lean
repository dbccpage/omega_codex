import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.FiniteOrder
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierPicard.DivisorClassRelation
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard PadicSections.G.ArtinSchreierPicard.ArtinSchreierCoordinateIntegral PadicSections.G.ArtinSchreierPicard.ArtinSchreierValuations PadicSections.G.ArtinSchreierPicard.FiniteUniformizer PadicSections.G.ArtinSchreierPicard.ArtinSchreierPoleOrder
  PadicSections.G.ArtinSchreierPicard.OrderAtFinitePlace

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem fin_b0 {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (a : k) (hab : (0 : k) ^ 2 = a ^ l - a)
    (P P' U : HPlace k F) (hP : Val P Y 0 ∧ Val P w a)
    (hP' : Val P' Y ((-1 : k) ^ ((l + 1) / 2) * ((0 : k) ^ l) ^ l) ∧ Val P' w ((a ^ l) ^ l))
    (hYU : Y ∈ U.1) (π : F) (hπ : IsUnif U π) :
    U.1.valuation (fF l Y w a 0) =
      U.1.valuation π ^ ((if P = U then (l : ℤ) else 0) + (if P' = U then 1 else 0)) := by
  have ho := odd_l hA
  have hl0 : l ≠ 0 := hA.1.ne_zero
  have ha : a ^ l = a := by
    have := hab; rw [zero_pow two_ne_zero] at this; exact (sub_eq_zero.1 this.symm)
  have hP'1 : Val P' Y 0 := by
    have := hP'.1; rwa [zero_pow hl0, zero_pow hl0, mul_zero] at this
  have hP'2 : Val P' w a := by
    have := hP'.2; rwa [ha, ha] at this
  have uP := (sp hA P 0 a hP.1 hP.2).2
  have hPP : P' = P := uP P' hP'1 hP'2
  subst hPP
  have hf : fF l Y w a 0 = -(algebraMap k F a - w) ^ ((l + 1) / 2) := by
    simp only [fF, zero_pow hl0, map_zero, mul_zero, zero_sub, ha]
  have hw := wmem hA U hYU
  by_cases hPU : P' = U
  · subst hPU
    rw [hf, Valuation.map_neg, map_pow P'.1.valuation, Valuation.map_sub_swap,
      vpt hA P' a ha hP.1 hP.2 π hπ, if_pos rfl, if_pos rfl, ← pow_mul, ← zpow_natCast]
    congr 1
    push_cast
    omega
  · have h1 : U.1.valuation (w - algebraMap k F a) = 1 :=
      artinSchreier_valuation_off hA U a ha hw (fun h => hPU (uP U h.1 h.2).symm)
    rw [hf, Valuation.map_neg, map_pow U.1.valuation, Valuation.map_sub_swap, h1, one_pow,
      if_neg hPU, if_neg hPU, add_zero, zpow_zero]

theorem key {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (a b : k) (hab : b ^ 2 = a ^ l - a)
    (P P' Q : HPlace k F) (hP : Val P Y b ∧ Val P w a)
    (hP' : Val P' Y ((-1 : k) ^ ((l + 1) / 2) * (b ^ l) ^ l) ∧ Val P' w ((a ^ l) ^ l))
    (hQ : Y ∉ Q.1) :
    Finsupp.single P (l : ℤ) + Finsupp.single P' 1 - Finsupp.single Q ((l : ℤ) + 1) ∈ Prin k F := by
  refine ⟨fF l Y w a b, fF_ne_of_artinSchreier hA a b hab, fun U π hπ => ?_⟩
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
  by_cases hYU : Y ∈ U.1
  · have hQU : Q ≠ U := fun e => hQ (e ▸ hYU)
    rw [if_neg hQU, sub_zero]
    by_cases hb : b = 0
    · subst hb
      exact fin_b0 hA a hab P P' U hP hP' hYU π hπ
    · exact order_at_finite_place_of_coeff_ne_zero hA a b hab hb P P' U hP hP' hYU π hπ
  · obtain ⟨V0, -, hu⟩ := FunctionFieldMap.artinSchreier_model_po_holds l k F Y w hA
    have hQU : Q = U := (hu Q hQ).trans (hu U hYU).symm
    have hPU : P ≠ U := fun e => hYU (e ▸ v_mem hP.1)
    have hP'U : P' ≠ U := fun e => hYU (e ▸ v_mem hP'.1)
    rw [if_neg hPU, if_neg hP'U, if_pos hQU, zero_add, zero_sub]
    exact inf_f hA a b U hYU π hπ
end PadicSections.G.ArtinSchreierPicard.DivisorClassRelation
