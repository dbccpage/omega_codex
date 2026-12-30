import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.UniformizerPowers

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def FrameSignExponent (Φ : C.Frm) (V : C.CurvePlace₂) : C.Dv →+ ℤ where
  toFun Z := Z.sum fun W n => if Φ.lt W V then n else 0
  map_zero' := by simp
  map_add' A B := Finsupp.sum_add_index' (fun _ => by simp) (fun W a b => by split_ifs <;> simp)

theorem sg_eq_neg_one_pow_frameSignExponent (Φ : C.Frm) (Z : C.Dv) (V : C.CurvePlace₂) :
    sg Φ Z V = (-1 : Ω) ^ (FrameSignExponent Φ V Z) := by
  unfold sg FrameSignExponent
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum]
  rw [Finset.sum_filter]

theorem frameSignExponent_pnt (Φ : C.Frm) (V W : C.CurvePlace₂) :
    FrameSignExponent Φ V (C.pnt W) = if Φ.lt W V then 1 else 0 := by
  show (Finsupp.single W (1 : ℤ)).sum (fun W n => if Φ.lt W V then n else 0) = _
  rw [Finsupp.sum_single_index (by simp)]

theorem frameSign_mul_complement_eq_neg (Φ : C.Frm) (W Z : C.Dv) {V V' : C.CurvePlace₂} (hne : V ≠ V') :
    sg Φ Z V * sg Φ (W - Z + C.pnt V + C.pnt V') V *
        (sg Φ Z V' * sg Φ (W - Z + C.pnt V + C.pnt V') V') =
      -(sg Φ W V * sg Φ W V') := by
  have := Φ.strictTotalOrder
  have h1 : (-1 : Ω) ≠ 0 := neg_ne_zero.2 one_ne_zero
  simp only [sg_eq_neg_one_pow_frameSignExponent]
  rw [← zpow_add₀ h1, ← zpow_add₀ h1, ← zpow_add₀ h1, ← zpow_add₀ h1]
  have h0 := frameSignExponent_pnt Φ V V
  have h0' := frameSignExponent_pnt Φ V' V'
  have hb := frameSignExponent_pnt Φ V V'
  have hb' := frameSignExponent_pnt Φ V' V
  rw [if_neg (irrefl V)] at h0
  rw [if_neg (irrefl V')] at h0'
  have hs : FrameSignExponent Φ V Z + FrameSignExponent Φ V (W - Z + C.pnt V + C.pnt V') +
      (FrameSignExponent Φ V' Z + FrameSignExponent Φ V' (W - Z + C.pnt V + C.pnt V')) =
      (FrameSignExponent Φ V W + FrameSignExponent Φ V' W) + 1 := by
    simp only [map_add, map_sub]
    rcases trichotomous_of Φ.lt V V' with h | h | h
    · rw [if_neg (asymm h)] at hb
      rw [if_pos h] at hb'
      omega
    · exact absurd h hne
    · rw [if_pos h] at hb
      rw [if_neg (asymm h)] at hb'
      omega
  rw [hs, zpow_add₀ h1, zpow_one]
  ring

theorem mul_mem_riemannRochSpace_add₂ {A B' : C.Dv} {f h : C.F} (hf : f ∈ B.LSp A) (hh : h ∈ B.LSp B') :
    f * h ∈ B.LSp (A + B') := by
  rw [RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅] at hf hh ⊢
  intro V t ht
  have h0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ h0]
  exact mul_le_mul' (hf V t ht) (hh V t ht)

end Cv

end PadicSections.G.ThetaVarieties
