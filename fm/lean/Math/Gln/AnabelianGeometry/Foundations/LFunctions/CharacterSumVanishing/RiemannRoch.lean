import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Basic

noncomputable section

namespace PadicSections
namespace G
namespace RiemannRochInterpolation

open B V

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

theorem deg_add (A C : HDiv kb F) : HDiv.deg (A + C) = HDiv.deg A + HDiv.deg C := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem deg_neg (A : HDiv kb F) : HDiv.deg (-A) = -HDiv.deg A := by
  have h := deg_add A (-A)
  rw [add_neg_cancel] at h
  have h0 : HDiv.deg (0 : HDiv kb F) = 0 := by simp [HDiv.deg]
  linarith

theorem deg_sub (A C : HDiv kb F) : HDiv.deg (A - C) = HDiv.deg A - HDiv.deg C := by
  rw [sub_eq_add_neg, deg_add, deg_neg]; ring

theorem deg_single (V : HPlace kb F) (m : ℤ) : HDiv.deg (Finsupp.single V m) = m * V.deg := by
  unfold HDiv.deg; simp

theorem deg_nonneg (hdeg : ∀ V : HPlace kb F, V.deg = 1) {X : HDiv kb F} (hX : 0 ≤ X) :
    0 ≤ HDiv.deg X := by
  unfold HDiv.deg Finsupp.sum
  exact Finset.sum_nonneg fun V _ => by
    show 0 ≤ X V * (V.deg : ℤ); rw [hdeg V]; simpa using hX V

theorem inL_mono {X Y : HDiv kb F} (hXY : X ≤ Y) {f : F} (hf : InL X f) : InL Y f := by
  intro V t ht
  exact (hf V t ht).trans ((ResidueValueDivisor.zpow_unif_le_iff ht _ _).2 (by simpa using hXY V))

variable [IsAlgClosed kb]

theorem eq_zero_of_inL_of_deg_neg₂ (hF : IsFunField kb F) {X : HDiv kb F} (hX : HDiv.deg X < 0) {f : F}
    (hf : InL X f) : f = 0 := by
  obtain ⟨-, hu, hdiv, -, -, hdeg, -⟩ := CBaseT_base kb F hF
  by_contra h0
  obtain ⟨D, hD⟩ := hdiv f h0
  have hp : HDiv.deg D = 0 := principal_degree_zero_of_riemannRoch CBaseT_base K.riemannRoch_by_repartitions kb F hF D ⟨f, h0, hD⟩
  have hle := (ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hD X).1 hf
  have : 0 ≤ HDiv.deg (D + X) := deg_nonneg hdeg fun V => by
    have := hle V; simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]; omega
  rw [deg_add] at this
  omega

theorem finrank_zero (hF : IsFunField kb F) {X : HDiv kb F} (hX : HDiv.deg X < 0) :
    Module.finrank kb (LSp X) = 0 := by
  have : LSp X = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    exact eq_zero_of_inL_of_deg_neg₂ hF hX ((K.mem_riemannRochSpace_iff_inL₇ X f).1 hf)
  rw [this, finrank_bot]

theorem canon (hF : IsFunField kb F) {g : ℕ} (hg : IsGenus kb F g) :
    ∃ Kc : HDiv kb F, HDiv.deg Kc = 2 * (g : ℤ) - 2 ∧ ∀ D : HDiv kb F,
      (Module.finrank kb (LSp D) : ℤ) - Module.finrank kb (LSp (Kc - D)) = HDiv.deg D + 1 - g := by
  obtain ⟨Kc, hK⟩ := K.riemannRoch_by_repartitions kb F hF g hg
  obtain ⟨-, -, -, hL0, -, -, -⟩ := CBaseT_base kb F hF
  have h0 := hK 0
  have h1 := hK Kc
  rw [sub_zero] at h0
  rw [sub_self] at h1
  have hd0 : HDiv.deg (0 : HDiv kb F) = 0 := by simp [HDiv.deg]
  rw [hL0, hd0] at h0
  rw [hL0] at h1
  exact ⟨Kc, by push_cast at h0 h1 ⊢; linarith, hK⟩

theorem riemannRoch_of_two_mul_genus_sub_two_lt_deg (hF : IsFunField kb F) {g : ℕ} (hg : IsGenus kb F g) {X : HDiv kb F}
    (hX : 2 * (g : ℤ) - 2 < HDiv.deg X) :
    (Module.finrank kb (LSp X) : ℤ) = HDiv.deg X + 1 - g := by
  obtain ⟨Kc, hKd, hK⟩ := canon hF hg
  have h := hK X
  rw [finrank_zero hF (X := Kc - X) (by rw [deg_sub]; linarith), Nat.cast_zero, sub_zero] at h
  exact h

def degHom : HDiv kb F →+ ℤ where
  toFun := HDiv.deg
  map_zero' := by simp [HDiv.deg]
  map_add' := deg_add

theorem riemannRochSpace_mono {X Y : HDiv kb F} (h : X ≤ Y) : LSp X ≤ LSp Y := by
  intro f hf
  rw [K.mem_riemannRochSpace_iff_inL₇] at hf ⊢
  exact inL_mono h hf

theorem h_exists (hF : IsFunField kb F) {g : ℕ} (hg : IsGenus kb F g) (T : Finset (HPlace kb F))
    {W0 : HPlace kb F} (hW0 : W0 ∈ T) (D0 : HDiv kb F) (hD0T : ∀ W ∈ T, D0 W = 0)
    (hdeg : 2 * (g : ℤ) - 2 < HDiv.deg D0 - T.card) :
    ∃ h : F, InL D0 h ∧ IsValueAtPlace W0 h 1 ∧ ∀ W ∈ T, W ≠ W0 → W.1.valuation h < 1 := by
  classical
  obtain ⟨-, hu, -, -, -, hdg, -⟩ := CBaseT_base kb F hF
  set R : HDiv kb F := ∑ W ∈ T.erase W0, Finsupp.single W 1 with hRdef
  have hR : ∀ V, R V = if V ∈ T.erase W0 then 1 else 0 := by
    intro V
    rw [hRdef, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hRd : HDiv.deg R = (T.erase W0).card := by
    have : HDiv.deg R = degHom R := rfl
    rw [this, hRdef, map_sum]
    have h1 : ∀ x : HPlace kb F, degHom (Finsupp.single x (1 : ℤ)) = 1 := fun x => by
      show HDiv.deg _ = _; rw [deg_single, hdg]; simp
    simp only [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨X1, hX1⟩ : ∃ X : HDiv kb F, X = D0 - R := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X : HDiv kb F, X = X1 - Finsupp.single W0 1 := ⟨_, rfl⟩
  have hc := Finset.card_erase_of_mem hW0
  have hT1 : 1 ≤ T.card := Finset.card_pos.2 ⟨W0, hW0⟩
  have hd2 : HDiv.deg X2 = HDiv.deg D0 - T.card := by
    rw [hX2, hX1, deg_sub, deg_sub, hRd, deg_single, hdg, hc]
    push_cast [Nat.cast_sub hT1]; ring
  have hd1 : HDiv.deg X1 = HDiv.deg X2 + 1 := by
    rw [hX2, deg_sub, deg_single, hdg]; ring
  have hl1 := riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg (X := X1) (by omega)
  have hl2 := riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg (X := X2) (by omega)
  have hsub : LSp X2 ≤ LSp X1 := riemannRochSpace_mono (by
    intro V; rw [hX2, Finsupp.sub_apply]
    have : 0 ≤ (Finsupp.single W0 (1 : ℤ)) V := by
      rw [Finsupp.single_apply]; split_ifs <;> omega
    omega)
  obtain ⟨h1, h1m, h1n⟩ : ∃ h1 ∈ LSp X1, h1 ∉ LSp X2 := by
    by_contra hcon
    push Not at hcon
    have hle : LSp X1 ≤ LSp X2 := fun f hf => hcon f hf
    have := (hg.1 X2).1
    have := Submodule.finrank_mono hle
    omega
  rw [K.mem_riemannRochSpace_iff_inL₇] at h1m h1n
  have hX1W0 : X1 W0 = 0 := by
    rw [hX1, Finsupp.sub_apply, hR, hD0T W0 hW0]; simp
  have hX1W : ∀ W ∈ T, W ≠ W0 → X1 W = -1 := by
    intro W hW hne
    rw [hX1, Finsupp.sub_apply, hR, hD0T W hW, if_pos (Finset.mem_erase.2 ⟨hne, hW⟩)]; rfl
  have hle1 : W0.1.valuation h1 ≤ 1 := by
    obtain ⟨t, ht⟩ := hu W0
    have := h1m W0 t ht
    rwa [hX1W0, neg_zero, zpow_zero] at this
  have hnlt : ¬ W0.1.valuation h1 < 1 := by
    intro hlt
    apply h1n
    intro V t ht
    by_cases hV : V = W0
    · subst hV
      rw [hX2, Finsupp.sub_apply, hX1W0, Finsupp.single_eq_same]
      simpa using ht.2 h1 hlt
    · rw [hX2, Finsupp.sub_apply, Finsupp.single_apply, if_neg (fun h => hV h.symm), sub_zero]
      exact h1m V t ht
  have hv : W0.1.valuation h1 = 1 := le_antisymm hle1 (not_lt.1 hnlt)
  have hc := isValue_unitValueAtPlace W0 (hdg W0) hv
  have hc0 := unitValueAtPlace_ne_zero W0 h1
  refine ⟨algebraMap kb F (UnitValueAtPlace W0 h1)⁻¹ * h1, ?_, ?_, ?_⟩
  · have hm : h1 ∈ LSp D0 := riemannRochSpace_mono (X := X1) (by
      intro V; rw [hX1, Finsupp.sub_apply, hR]; split_ifs <;> omega)
      ((K.mem_riemannRochSpace_iff_inL₇ X1 h1).2 h1m)
    have := (LSp D0).smul_mem (UnitValueAtPlace W0 h1)⁻¹ hm
    rw [Algebra.smul_def] at this
    exact (K.mem_riemannRochSpace_iff_inL₇ D0 _).1 this
  · have := ResidueValueDivisor.isval_mul (ResidueValueDivisor.isVal_algebraMap W0 (UnitValueAtPlace W0 h1)⁻¹) hc
    rwa [inv_mul_cancel₀ hc0] at this
  · intro W hW hne
    obtain ⟨t, ht⟩ := hu W
    have h2 := h1m W t ht
    rw [hX1W W hW hne, neg_neg, zpow_one] at h2
    rw [map_mul, place_valuation_nonzero_const W (inv_ne_zero hc0), one_mul]
    exact lt_of_le_of_lt h2 ht.1

end RiemannRochInterpolation
end G
end PadicSections
