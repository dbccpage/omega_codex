import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.NoPolesConstant
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.EffectiveDivisors
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.GrowthPoles
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RiemannRochBound

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open PadicSections.B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem pow_inRiemannRoch_smul {f : F} {D : HDiv K F} (hf : InL D f) :
    ∀ i : ℕ, InL ((i : ℤ) • D) (f ^ i)
  | 0 => fun V t ht => by simp
  | i + 1 => by
    rw [pow_succ']
    refine inRiemannRoch_mono_divisor (fun V => le_of_eq ?_) (PadicSections.V.CPMove_mul_mem hf (pow_inRiemannRoch_smul hf i))
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; push_cast; ring

theorem aeval_mem_riemannRochSpace_smul {f : F} {D : HDiv K F} (hD : ∀ V, 0 ≤ D V) (hf : InL D f) (N : ℕ)
    (P : Polynomial K) (hP : P ∈ Polynomial.degreeLT K (N + 1)) :
    Polynomial.aeval f P ∈ LSp ((N : ℤ) • D) := by
  by_cases h0 : P = 0
  · rw [h0, map_zero]; exact zero_mem _
  have hn : P.natDegree < N + 1 := by
    rw [Polynomial.natDegree_lt_iff_degree_lt h0]; exact Polynomial.mem_degreeLT.1 hP
  rw [Polynomial.aeval_eq_sum_range' hn]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  rw [PadicSections.V.CPMove_mem]
  have hi' : i ≤ N := by rw [Finset.mem_range] at hi; omega
  refine inRiemannRoch_mono_divisor (fun V => ?_) (pow_inRiemannRoch_smul hf i)
  simp only [Finsupp.smul_apply, smul_eq_mul]
  have := hD V
  have : (i : ℤ) ≤ N := by exact_mod_cast hi'
  nlinarith

theorem const_of_alg {f : F} {Ef : HDiv K F} (hF : IsFunField K F) (hEf : IsDivOf K F f Ef)
    (hunif : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) (ha : IsAlgebraic K f) :
    ∀ V, poleDiv Ef V = 0 := by
  obtain ⟨c, rfl⟩ := hF.2.2 _ ha
  intro V
  obtain ⟨t, ht⟩ := hunif V
  have h1 : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  rw [hEf V t ht, ← zpow_zero (V.1.valuation t),
    zpow_le_zpow_iff_ge_of_lt_one (Voc_unif_ne_zero V ht) ht.1] at h1
  rw [poleDiv_apply_eq_max_zero_neg]
  exact max_eq_left (by omega)

theorem degreeGrowth_U3b (g : ℤ) : U3b K F g := by
  classical
  intro hK hF hg f D hf hP hd _hdg x E N hx hPx hEN
  obtain ⟨-, hunif, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base K F hF
  have RR : ∀ X : HDiv K F, 2 * g - 1 ≤ X.deg →
      (Module.finrank K (LSp X) : ℤ) = X.deg + 1 - g := fun X hX => finrank_LSp_eq_deg_add_one_sub_genus hF hg X hX
  have hfL := inL_poles hP
  have hxL := inL_poles hPx
  obtain ⟨Ef, hEf, rfl⟩ := hP
  obtain ⟨Ex, hEx, rfl⟩ := hPx
  have hD0 := poleDiv_nonneg Ef
  have hE0 := poleDiv_nonneg Ex
  have htr : ∀ Q : Polynomial K, Polynomial.aeval f Q = 0 → Q = 0 := by
    intro Q hQ
    by_contra hne
    have hz := const_of_alg hF hEf hunif ⟨Q, hne, hQ⟩
    have := divisor_deg_mono₂ (Y := poleDiv Ef) (Z := 0) (fun V => by simp [hz V])
    rw [PadicSections.V.CPMove_deg_zero] at this
    omega
  set M : ℕ := N + (2 * g - 1).toNat with hMdef
  have hM1 : 2 * g - 1 ≤ (M : ℤ) := by rw [hMdef]; push_cast; omega
  have hMN : (N : ℤ) ≤ M := by rw [hMdef]; push_cast; omega
  have hMd : (M : ℤ) ≤ (M : ℤ) * (poleDiv Ef).deg := by nlinarith
  set G : HDiv K F := Finsupp.filter (fun V => poleDiv Ef V = 0) (poleDiv Ex) with hGdef
  have hGa : ∀ V, G V = if poleDiv Ef V = 0 then poleDiv Ex V else 0 := fun V => by
    rw [hGdef, Finsupp.filter_apply]
  have hG0 : ∀ V, 0 ≤ G V := fun V => by rw [hGa]; split_ifs <;> simp [hE0 V]
  have hGE : ∀ V, G V ≤ poleDiv Ex V := fun V => by rw [hGa]; split_ifs <;> simp [hE0 V]
  have hdG := divisor_deg_mono₂ hGE
  have hdE0 := deg_nonneg_of_effective₄ hE0
  set Big : HDiv K F := (M : ℤ) • poleDiv Ef + poleDiv Ex with hBig
  set Sm : HDiv K F := Big - G with hSm
  have hdBig : Big.deg = (M : ℤ) * (poleDiv Ef).deg + (poleDiv Ex).deg := by
    rw [hBig, PadicSections.V.CPMove_deg_add, divisor_deg_zsmul₇]
  have hdSm : Sm.deg = (M : ℤ) * (poleDiv Ef).deg + (poleDiv Ex).deg - G.deg := by
    rw [hSm, PadicSections.V.CPMove_deg_sub, hdBig]
  have rB := RR Big (by rw [hdBig]; linarith)
  have rS := RR Sm (by rw [hdSm]; linarith)
  let φ : Polynomial.degreeLT K (N + 1) →ₗ[K] F := (LinearMap.mulRight K x) ∘ₗ
    (Polynomial.aeval f).toLinearMap ∘ₗ (Polynomial.degreeLT K (N + 1)).subtype
  have hφ : ∀ Q, φ Q = Polynomial.aeval f Q.1 * x := fun Q => rfl
  have hinj : Function.Injective φ := by
    intro a b hab
    rw [hφ, hφ] at hab
    have h1 := mul_right_cancel₀ hx hab
    rw [← sub_eq_zero, ← map_sub] at h1
    exact Subtype.ext (sub_eq_zero.1 (htr _ h1))
  have hW : LinearMap.range φ ≤ LSp ((N : ℤ) • poleDiv Ef + poleDiv Ex) := by
    rintro _ ⟨Q, rfl⟩
    rw [hφ, PadicSections.V.CPMove_mem]
    have h1 := (PadicSections.V.CPMove_mem _ _).1 (aeval_mem_riemannRochSpace_smul hD0 hfL N Q.1 Q.2)
    exact inRiemannRoch_mono_divisor (fun V => by simp only [Finsupp.add_apply]; omega)
      (PadicSections.V.CPMove_mul_mem h1 hxL)
  have hNB : LSp ((N : ℤ) • poleDiv Ef + poleDiv Ex) ≤ LSp Big := riemannRochSpace_mono_divisor fun V => by
    simp only [hBig, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; nlinarith [hD0 V]
  have hSB : LSp Sm ≤ LSp Big := riemannRochSpace_mono_divisor fun V => by
    simp only [hSm, Finsupp.sub_apply]; linarith [hG0 V]
  have : FiniteDimensional K (LSp Big) := (hg.1 _).1
  have : FiniteDimensional K (LSp Sm) := (hg.1 _).1
  have : FiniteDimensional K (LinearMap.range φ) := Submodule.finiteDimensional_of_le (hW.trans hNB)
  have hdimW : Module.finrank K (LinearMap.range φ) = N + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, (Polynomial.degreeLTEquiv K (N + 1)).finrank_eq,
      Module.finrank_fin_fun]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range φ) (LSp Sm)
  have hsup := Submodule.finrank_mono (sup_le (hW.trans hNB) hSB)
  have hpos : 0 < Module.finrank K ↥(LinearMap.range φ ⊓ LSp Sm) := by
    zify at hsum hsup hdimW ⊢
    linarith
  have hne : LinearMap.range φ ⊓ LSp Sm ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hpos; omega
  obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨Q, rfl⟩, hyS⟩ := hyI
  refine ⟨Q.1, fun h => hy0 (by rw [hφ, h, map_zero, zero_mul]), ?_, ?_⟩
  · by_cases h0 : Q.1 = 0
    · rw [h0]; simp
    have := Polynomial.mem_degreeLT.1 Q.2
    rw [← Polynomial.natDegree_lt_iff_degree_lt h0] at this
    omega
  · have hyW := (PadicSections.V.CPMove_mem _ _).1 (hW ⟨Q, rfl⟩)
    have hyS' := (PadicSections.V.CPMove_mem _ _).1 hyS
    rw [PadicSections.V.CPMove_mem]
    intro V t ht
    have a0 := Voc_unif_ne_zero V ht
    by_cases hDV : poleDiv Ef V = 0
    · have h1 := hyS' V t ht
      have hSV : Sm V = 0 := by
        rw [hSm, Finsupp.sub_apply, hGa V, if_pos hDV, hBig, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul, hDV]; ring
      rw [hSV, neg_zero, zpow_zero] at h1
      rw [Finsupp.smul_apply, smul_eq_mul, hDV, mul_zero, neg_zero, zpow_zero]
      exact h1
    · have hD1 : 1 ≤ poleDiv Ef V := by have := hD0 V; omega
      have hEV := coeff_le_deg_of_effective₂ hdeg1 hE0 V
      refine (hyW V t ht).trans (zpow_le_zpow_of_lt_one_of_ge a0 ht.1 ?_)
      simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
      nlinarith

end UltralimitFunctionField
end G
end PadicSections
