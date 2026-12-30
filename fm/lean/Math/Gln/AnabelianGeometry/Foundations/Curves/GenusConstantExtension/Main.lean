import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Defectless
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.NoPolesConstant
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.DimensionAscent
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.DimensionDescent

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem genusInvariantUnderConstantExtension_main : GenusInvariantUnderConstantExtension := by
  intro k Om _ _ _ _ _ L _ _ F _ _ _ hc hli htop hL g hg
  classical
  let _ : Algebra k F := ((algebraMap Om F).comp (algebraMap k Om)).toAlgebra
  have : IsScalarTower k Om F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower k L F := IsScalarTower.of_algebraMap_eq (fun c => hc c)
  obtain ⟨x, hx, hfunF, -, -⟩ := constantExtension_isFunField_finrank_eq hc hli htop hL
  obtain ⟨-, hunifL, hdivL, -, -, hdeg1L, -⟩ := CBaseT_base k L hL
  obtain ⟨⟨g', hg'⟩, hunifF, hdivF, -, -, hdeg1F, -⟩ := CBaseT_base Om F hfunF
  have hx0 : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  have hxF : algebraMap L F x ≠ 0 := (map_ne_zero _).2 hx0
  obtain ⟨DL, hDL⟩ := hdivL x hx0
  obtain ⟨DF, hDF⟩ := hdivF _ hxF
  have hNL : PoleDivisorPart DL ≠ 0 := by
    intro h0
    obtain ⟨c, hc'⟩ := exists_const_of_poleDivisorPart_eq_zero hL hDL h0
    exact hx (hc' ▸ isAlgebraic_algebraMap c)
  have hNF : PoleDivisorPart DF ≠ 0 := by
    intro h0
    obtain ⟨c, hc'⟩ := exists_const_of_poleDivisorPart_eq_zero hfunF hDF h0
    have hind : LinearIndependent k ![(1 : L), x] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases ht : t = 0
      · subst ht; simp only [zero_smul, add_zero] at hst
        exact ⟨(smul_eq_zero.1 hst).resolve_right one_ne_zero, rfl⟩
      · exfalso
        apply hx
        have : x = algebraMap k L (-(s / t)) := by
          rw [Algebra.algebraMap_eq_smul_one]
          have h2 : t • x = -(s • (1 : L)) := eq_neg_of_add_eq_zero_right hst
          calc x = t⁻¹ • (t • x) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
            _ = -(s / t) • (1 : L) := by rw [h2, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
        rw [this]; exact isAlgebraic_algebraMap _
    have h2 := hli _ _ hind
    have h3 : LinearIndependent Om ![algebraMap L F 1, algebraMap L F x] := by
      convert h2 using 1; ext i; fin_cases i <;> rfl
    have := (LinearIndependent.pair_iff.1 h3) c (-1) (by
      rw [map_one, ← hc', Algebra.algebraMap_eq_smul_one, neg_one_smul, add_neg_cancel])
    exact one_ne_zero (neg_eq_zero.1 this.2)
  have hfinL : ∀ m : ℕ, FiniteDimensional k (LSp ((m : ℤ) • PoleDivisorPart DL)) :=
    fun m => (hg.1 _).1
  have hfinF : ∀ m : ℕ, FiniteDimensional Om (LSp ((m : ℤ) • PoleDivisorPart DF)) :=
    fun m => (hg'.1 _).1
  have hl : ∀ m : ℕ, (Module.finrank k (LSp ((m : ℤ) • PoleDivisorPart DL)) : ℤ) =
      Module.finrank Om (LSp ((m : ℤ) • PoleDivisorPart DF)) := by
    intro m
    have := hfinL m; have := hfinF m
    exact_mod_cast le_antisymm (finrank_riemannRochSpace_ascent hc hli hunifL hunifF hx0 hDL hDF m)
      (finrank_riemannRochSpace_descent hli htop hunifL hunifF hx0 hDL hDF m)
  set dL := HDiv.deg (PoleDivisorPart DL)
  set dF := HDiv.deg (PoleDivisorPart DF)
  have hdL : 0 < dL := divisor_deg_pos_of_nonneg_of_ne_zero hdeg1L _ (pole_nonneg DL) hNL
  have hdF : 0 < dF := divisor_deg_pos_of_nonneg_of_ne_zero hdeg1F _ (pole_nonneg DF) hNF
  set M : ℕ := (2 * g).natAbs + (2 * (g' : ℤ)).natAbs + 1
  have hM : (2 * g - 1 : ℤ) ≤ M := by
    simp only [M]; push_cast
    have h1 := le_abs_self (2 * g); have h2 := abs_nonneg (2 * (g' : ℤ)); linarith
  have hM' : (2 * (g' : ℤ) - 1 : ℤ) ≤ M := by
    simp only [M]; push_cast
    have h1 := le_abs_self (2 * (g' : ℤ)); have h2 := abs_nonneg (2 * g); linarith
  have key : ∀ m : ℕ, M ≤ m → (m : ℤ) * dL + 1 - g = (m : ℤ) * dF + 1 - g' := by
    intro m hm
    have hmz : (M : ℤ) ≤ m := by exact_mod_cast hm
    have e1 := finrank_LSp_eq_deg_add_one_sub_genus hL hg ((m : ℤ) • PoleDivisorPart DL) (by
      rw [divisor_deg_natCast_smul]; nlinarith)
    have e2 := finrank_LSp_eq_deg_add_one_sub_genus hfunF hg' ((m : ℤ) • PoleDivisorPart DF) (by
      rw [divisor_deg_natCast_smul]; nlinarith)
    rw [divisor_deg_natCast_smul] at e1 e2
    rw [← e1, ← e2, hl m]
  have k1 := key M le_rfl
  have k2 := key (M + 1) (Nat.le_succ M)
  push_cast at k2
  have hd : dL = dF := by linear_combination k2 - k1
  have hgg : g = (g' : ℤ) := by rw [hd] at k1; linarith
  rw [hgg]; exact hg'

end G
end PadicSections
