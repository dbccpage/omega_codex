import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.Statement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ConstantsNormOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Of
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_valuation_eq_uniformizer_pow (hF : IsFunField k F) (W0 : HPlace k F) {t : F} (ht : IsUnif W0 t) {y : F} (hy0 : y ≠ 0)
    (hy : W0.1.valuation y < 1) : ∃ n : ℕ, 0 < n ∧ W0.1.valuation y = W0.1.valuation t ^ n := by
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base k F hF).2.2.1 y hy0
  have e := hD W0 t ht
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (D W0)
  · rw [hm, zpow_natCast] at e
    refine ⟨m, Nat.pos_of_ne_zero fun h0 => ?_, e⟩
    rw [h0, pow_zero] at e; rw [e] at hy; exact lt_irrefl _ hy
  · exfalso
    rw [hm, zpow_neg, zpow_natCast] at e
    have h1 : W0.1.valuation t ^ m ≤ 1 := pow_le_one' ht.1.le m
    have h2 : W0.1.valuation t ^ m ≠ 0 := pow_ne_zero _ (Voc_unif_ne_zero W0 ht)
    have h3 := mul_lt_one_of_lt_of_le hy h1
    rw [e, inv_mul_cancel₀ h2] at h3
    exact lt_irrefl _ h3

omit [IsAlgClosed k] in
theorem valuation_inv_lt_one_of_not_mem₂ {V : HPlace k F} {y : F} (hy : y ∉ V.1) : V.1.valuation y⁻¹ < 1 := by
  rw [map_inv₀]
  have : 1 < V.1.valuation y := by
    by_contra hle; push Not at hle; exact hy ((V.1.valuation_le_one_iff _).1 hle)
  exact inv_lt_one_of_one_lt₀ this

theorem place_eq_of_le₄ (hF : IsFunField k F) (W0 W : HPlace k F) (h : W0.1 ≤ W.1) : W = W0 := by
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k F hF).2.1 W0
  have ht0 : t ≠ 0 := fun h0 => Voc_unif_ne_zero W0 ht (by rw [h0, map_zero])
  have hA : W.1.valuation t < 1 := by
    obtain ⟨y, hy⟩ : ∃ y, y ∉ W.1 := by
      by_contra hc; push Not at hc; exact W.2.2 (eq_top_iff.2 fun y _ => hc y)
    have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ W.1.zero_mem)
    obtain ⟨n, hn, hvn⟩ := exists_valuation_eq_uniformizer_pow hF W0 ht (inv_ne_zero hy0) (valuation_inv_lt_one_of_not_mem₂ fun h' => hy (h h'))
    have hu : W0.1.valuation (t ^ n / y⁻¹) = 1 := by
      rw [map_div₀, map_pow, hvn, div_self (pow_ne_zero _ (Voc_unif_ne_zero W0 ht))]
    have huW : t ^ n / y⁻¹ ∈ W.1 := h ((W0.1.valuation_le_one_iff _).1 hu.le)
    have htn : t ^ n = t ^ n / y⁻¹ * y⁻¹ := (div_mul_cancel₀ _ (inv_ne_zero hy0)).symm
    have h1 : W.1.valuation t ^ n < 1 := by
      rw [← map_pow, htn, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.1.valuation_le_one_iff _).2 huW)) (valuation_inv_lt_one_of_not_mem₂ hy)
    by_contra hge; push Not at hge
    exact absurd h1 (not_lt.2 (one_le_pow_of_one_le' hge n))
  have hB : W.1 ≤ W0.1 := by
    intro x hx
    by_contra hx0
    have hx00 : x ≠ 0 := fun h0 => hx0 (h0 ▸ W0.1.zero_mem)
    obtain ⟨m, hm, hvm⟩ := exists_valuation_eq_uniformizer_pow hF W0 ht (inv_ne_zero hx00) (valuation_inv_lt_one_of_not_mem₂ hx0)
    have hu : W0.1.valuation (x⁻¹ / t ^ m) = 1 := by
      rw [map_div₀, map_pow, hvm, div_self (pow_ne_zero _ (Voc_unif_ne_zero W0 ht))]
    have huW : x⁻¹ / t ^ m ∈ W.1 := h ((W0.1.valuation_le_one_iff _).1 hu.le)
    have hinv : (t ^ m)⁻¹ = x * (x⁻¹ / t ^ m) := by field_simp
    have hmem : (t ^ m)⁻¹ ∈ W.1 := hinv ▸ W.1.mul_mem _ _ hx huW
    have hle := (W.1.valuation_le_one_iff _).2 hmem
    rw [map_inv₀, map_pow] at hle
    have ha : W.1.valuation t ^ m < 1 := pow_lt_one' hA hm.ne'
    have hne : W.1.valuation t ^ m ≠ 0 := pow_ne_zero _ (by rw [ne_eq, map_eq_zero]; exact ht0)
    have := mul_lt_one_of_lt_of_le ha hle
    rw [mul_inv_cancel₀ hne] at this
    exact lt_irrefl _ this
  exact Subtype.ext (le_antisymm hB h)
end Of

theorem disc_point_not_over_bad_holds : DiscPointNotOverBad := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U j z hz W hW hcomap
  obtain ⟨-, -, hκac, -, -, hFf, -, -, -⟩ := U.xt.1 (X.w j).1
  have : IsAlgClosed κ := hκac
  have hle : (X.w j).2.1 ≤ W.1 := by
    intro y hy
    rw [← hcomap, ValuationSubring.mem_comap]
    obtain ⟨⟨x, hx⟩, rfl⟩ := (M.rd (X.w j).1).2.2.1 y
    have hred : M.red (X.w j).1 x = M.R (X.w j).1 ⟨x, hx⟩ := by simp [GaussModel.red, hx]
    rw [← hred] at hy ⊢
    obtain ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hFf (X.w j).2 hy
    obtain ⟨c0, rfl⟩ := b.ok.2.1 c
    have hneg := ((((X.xp.2.2 x).2.2.2 j).2.2 hx c0).1 hc).2
    have hv := (U.pt j z hz).2 x hx hneg
    exact (ValuationSubring.valuation_le_one_iff _ _).1 (val_valuation_le_one hv)
  have heq := place_eq_of_le₄ hFf (X.w j).2 W hle
  apply hW
  rw [heq]
  exact (X.pl.2.2.2.2 j).1
end PadicSections.G.LocalCurveModels
