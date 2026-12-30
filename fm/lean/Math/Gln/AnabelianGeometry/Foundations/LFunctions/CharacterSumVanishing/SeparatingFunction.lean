import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance

noncomputable section

namespace PadicSections
namespace G
namespace DivisorDegreeSum

open B V

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

theorem deg_single (hdeg : ∀ V : HPlace kb F, V.deg = 1) (W : HPlace kb F) (n : ℤ) :
    HDiv.deg (Finsupp.single W n) = n := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hdeg W]
  simp

theorem deg_nonneg (hdeg : ∀ V : HPlace kb F, V.deg = 1) {E : HDiv kb F} (hE : 0 ≤ E) :
    0 ≤ HDiv.deg E := by
  unfold HDiv.deg
  exact Finsupp.sum_nonneg fun V _ => by rw [hdeg V]; simpa using hE V

theorem deg_add (D E : HDiv kb F) : HDiv.deg (D + E) = HDiv.deg D + HDiv.deg E :=
  (degHom kb F).map_add D E

theorem deg_sub (D E : HDiv kb F) : HDiv.deg (D - E) = HDiv.deg D - HDiv.deg E :=
  (degHom kb F).map_sub D E

theorem finrank_riemannRochSpace_eq_zero_of_deg_neg [IsAlgClosed kb] (hF : IsFunField kb F) {E : HDiv kb F} (hE : HDiv.deg E < 0) :
    Module.finrank kb (LSp E) = 0 := by
  obtain ⟨-, hu, hdiv, -, -, hdeg, -⟩ := CBaseT_base kb F hF
  have hDP := principal_degree_zero_of_riemannRoch CBaseT_base PadicSections.K.riemannRoch_by_repartitions kb F hF
  have hbot : LSp E = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    by_contra h0
    obtain ⟨P, hP⟩ := hdiv f h0
    have h1 := le_of_InL hu hP (inL_of_mem_LSp₂ hf)
    have h2 := deg_nonneg hdeg h1
    rw [deg_add, hDP P ⟨f, h0, hP⟩] at h2
    omega
  rw [hbot, finrank_bot]

theorem deg_canon [IsAlgClosed kb] (hF : IsFunField kb F) (g : ℕ) {K : HDiv kb F}
    (hK : ∀ D : HDiv kb F,
      (Module.finrank kb (LSp D) : ℤ) - Module.finrank kb (LSp (K - D)) = HDiv.deg D + 1 - g) :
    HDiv.deg K = 2 * (g : ℤ) - 2 := by
  obtain ⟨-, -, -, hL0, -, -, -⟩ := CBaseT_base kb F hF
  have h0 := hK 0
  have h1 := hK K
  rw [sub_zero] at h0
  rw [sub_self] at h1
  rw [hL0] at h0 h1
  have : HDiv.deg (0 : HDiv kb F) = 0 := by simp [HDiv.deg]
  rw [this] at h0
  push_cast at h0 h1
  omega

theorem finrank_riemannRochSpace_of_lt_deg [IsAlgClosed kb] (hF : IsFunField kb F) (g : ℕ) (hg : IsGenus kb F g) {E : HDiv kb F}
    (hE : 2 * (g : ℤ) - 2 < HDiv.deg E) :
    (Module.finrank kb (LSp E) : ℤ) = HDiv.deg E + 1 - g := by
  obtain ⟨K, hK⟩ := PadicSections.K.riemannRoch_by_repartitions kb F hF g hg
  have hKd := deg_canon hF g hK
  have h := hK E
  rw [finrank_riemannRochSpace_eq_zero_of_deg_neg hF (E := K - E) (by rw [deg_sub]; omega)] at h
  simpa using h

end DivisorDegreeSum
end G
end PadicSections

namespace PadicSections
namespace G
namespace DivisorDegreeSum

open B V

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

open Classical in
theorem sum_single_one_apply_eq_ite₂ (T : Finset (HPlace kb F)) (V : HPlace kb F) :
    (∑ W ∈ T, Finsupp.single W (1 : ℤ)) V = if V ∈ T then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem deg_sum_single_one_eq_card₅ (hdeg : ∀ V : HPlace kb F, V.deg = 1) (T : Finset (HPlace kb F)) :
    HDiv.deg (∑ W ∈ T, Finsupp.single W (1 : ℤ)) = T.card := by
  change degHom kb F _ = _
  rw [map_sum]
  change ∑ W ∈ T, HDiv.deg (Finsupp.single W (1 : ℤ)) = _
  simp [deg_single hdeg]

theorem h_exists [IsAlgClosed kb] (hF : IsFunField kb F) (g : ℕ) (hg : IsGenus kb F g)
    (T : Finset (HPlace kb F)) {W0 : HPlace kb F} (hW0 : W0 ∈ T) (D0 : HDiv kb F)
    (hD0 : ∀ W ∈ T, D0 W = 0) (hd : 2 * (g : ℤ) - 2 + T.card < HDiv.deg D0) :
    ∃ h : F, InL D0 h ∧ IsValueAtPlace W0 h 1 ∧ ∀ W ∈ T, W ≠ W0 → IsValueAtPlace W h 0 := by
  classical
  obtain ⟨-, hu, hdiv, -, -, hdg, -⟩ := CBaseT_base kb F hF
  set ST : HDiv kb F := ∑ W ∈ T, Finsupp.single W (1 : ℤ) with hSTdef
  have hST : ∀ V, ST V = if V ∈ T then 1 else 0 := sum_single_one_apply_eq_ite₂ T
  have hdST : HDiv.deg ST = T.card := deg_sum_single_one_eq_card₅ hdg T
  set E0 : HDiv kb F := D0 - ST with hE0
  set E1 : HDiv kb F := E0 + Finsupp.single W0 1 with hE1
  have hd0 : HDiv.deg E0 = HDiv.deg D0 - T.card := by rw [hE0, deg_sub, hdST]
  have hd1 : HDiv.deg E1 = HDiv.deg E0 + 1 := by rw [hE1, deg_add, deg_single hdg]
  have hl0 := finrank_riemannRochSpace_of_lt_deg hF g hg (E := E0) (by omega)
  have hl1 := finrank_riemannRochSpace_of_lt_deg hF g hg (E := E1) (by omega)
  have hle : ¬ (LSp E1 ≤ LSp E0) := by
    intro hle
    have := (hg.1 E0).1
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨h, h1, h0⟩ := SetLike.not_le_iff_exists.1 hle
  have hne : h ≠ 0 := fun e => h0 (e ▸ (LSp E0).zero_mem)
  obtain ⟨P, hP⟩ := hdiv h hne
  have hP1 : 0 ≤ P + E1 := le_of_InL hu hP (inL_of_mem_LSp₂ h1)
  have hP0 : ¬ 0 ≤ P + E0 := fun hle => h0 (mem_of_InL (InL_of_le hP hle))
  have hE1v : ∀ V, E1 V = D0 V - ST V + (if W0 = V then 1 else 0) := by
    intro V
    simp only [hE1, hE0, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
  have hPW0 : P W0 = 0 := by
    rw [Finsupp.le_def] at hP0
    push Not at hP0
    obtain ⟨V, hV⟩ := hP0
    have h1V := hP1 V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply] at hV h1V
    rw [hE1v] at h1V
    simp only [hE0, Finsupp.sub_apply] at hV
    by_cases hVW : W0 = V
    · subst hVW
      rw [hST, if_pos hW0, hD0 W0 hW0] at hV h1V
      simp at h1V
      omega
    · rw [if_neg hVW] at h1V
      omega
  have hv1 : W0.1.valuation h = 1 := valuation_eq_one_of_isDivOf_apply_zero hu hP hPW0
  set c := UnitValueAtPlace W0 h with hcdef
  have hc : IsValueAtPlace W0 h c := isValue_unitValueAtPlace W0 (hdg W0) hv1
  have hc0 : c ≠ 0 := unitValueAtPlace_ne_zero W0 h
  have hInL : InL D0 h := by
    refine InL_of_le hP ?_
    intro V
    have := hP1 V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply] at this ⊢
    rw [hE1v, hST] at this
    by_cases hVW : W0 = V
    · subst hVW; rw [if_pos hW0] at this; simp at this; omega
    · rw [if_neg hVW] at this
      split_ifs at this <;> omega
  refine ⟨c⁻¹ • h, inL_smul₂ D0 c⁻¹ hInL, ?_, ?_⟩
  · unfold IsValueAtPlace at hc ⊢
    have e : c⁻¹ • h - algebraMap kb F 1 = algebraMap kb F c⁻¹ * (h - algebraMap kb F c) := by
      rw [Algebra.smul_def, mul_sub, ← map_mul, inv_mul_cancel₀ hc0]
    rw [e, map_mul, place_valuation_nonzero_const W0 (inv_ne_zero hc0), one_mul]
    exact hc
  · intro W hW hWW0
    unfold IsValueAtPlace
    rw [map_zero, sub_zero, Algebra.smul_def, map_mul, place_valuation_nonzero_const W (inv_ne_zero hc0), one_mul]
    obtain ⟨t, ht⟩ := hu W
    have h1W := hP1 W
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply] at h1W
    rw [hE1v, hST, if_pos hW, hD0 W hW, if_neg (Ne.symm hWW0)] at h1W
    rw [hP W t ht]
    have h2 := (valuation_uniformizer_zpow_le_iff₃ W ht (P W) 1).2 (by omega)
    rw [zpow_one] at h2
    exact lt_of_le_of_lt h2 ht.1

end DivisorDegreeSum
end G
end PadicSections
