import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.LiftDegreeSeparability
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.EffectiveDivisorLift
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.RegularFunctionIntegral

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem lifts_of_residueField_choices : LiftingChoicesFromResidueData := by
  classical
  intro E _ O F _ _ Fb _ _ hset hall G hnd h l hl hlk D hD gb hgb hgbD γ hγ m N s W' tb Zt W ta
    Bb ψb fb hK
  obtain ⟨hs, hm, hmc, hN, hW', htb, hZ, hZW, hta, hunW, hL1, hψ0, hψdiv, hBb, hBfib, hli, hfbL,
    hfb0, -⟩ := hK
  have : IsAlgClosed E := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨-, hunifE, -, -, -, -, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨-, hunifB, -, -, -, -, -⟩ := CBaseT_base _ Fb G.isFunField_reduction
  obtain ⟨P', t, Dt, hP', hPinj, htA, htr, hDt, hpole, hiff⟩ :=
    exists_lift_function_simple_poles hset hall G hnd h γ hγ m hm W' hW' tb Zt htb hZ hZW
  subst htr
  obtain ⟨htrB, hfdE, hsepE, hfdB, hsepB, hrk⟩ :=
    transcendental_red_and_finiteDimensional_adjoin hset G m (by omega) hmc W' hW' Zt t htb hZ hZW P' hPinj Dt hDt hpole
  obtain ⟨Q, B, hQ, hB0, hBr, hprin, hdegG0⟩ :=
    exists_lift_effective_divisor hset hall G hnd h γ hγ l m N hN D hD W' P' hP' W Bb ψb hψ0 hψdiv hBb
  have hG0r : G.redDiv2 h (N • ∑ j, Finsupp.single (P' j) (1 : ℤ) - B) =
      N • ∑ j, Finsupp.single (W' j) (1 : ℤ) - Bb := by
    rw [map_sub, map_nsmul, redDiv2_sum_single_one G h hall, hBr]
    simp only [hP']
  have hl2 := hl.two_le
  have hphex : ∀ r, ∃ f ∈ LSp (N • ∑ j, Finsupp.single (P' j) (1 : ℤ) - B), f ∈ G.A ∧
      G.red f = fb r := fun r =>
    exists_mem_lSp_red_eq hset hall G hnd h γ hγ _
      (by rw [hdegG0]; have : (2 : ℤ) ≤ l := by exact_mod_cast hl2
          nlinarith) (fb r) (by rw [hG0r]; exact hfbL r)
  choose ph hphL hphA hphr using hphex
  have hnotW : ∀ j, G.red t ∉ (W' j).1 := fun j => by
    rw [mem_place_iff_div_nonneg hunifB htb, not_le, Finsupp.sub_apply, hZW,
      PadicSections.G.V.sum_single_one_apply_self_of_injective W' j hW']
    norm_num
  have hoffP : ∀ V : HPlace E F, t ∈ V.1 → (∑ j, Finsupp.single (P' j) (1 : ℤ)) V = 0 :=
    fun V htV => PadicSections.G.V.sum_single_one_apply_eq_zero₂ P' V fun j hj => (hiff V).2 ⟨j, hj.symm⟩ htV
  refine ⟨t, N • ∑ j, Finsupp.single (P' j) (1 : ℤ) - B, ph, Q, hs, htA, htrB, hfdE, hsepE, hfdB,
    hsepB, hrk, hta, hunW, ?_, ?_, ?_, hdegG0, ?_, ?_, ?_, ?_, hL1, hQ, hprin⟩
  · intro i V hv
    have hW0 : (∑ j, Finsupp.single (W' j) (1 : ℤ)) V = 0 := by
      refine PadicSections.G.V.sum_single_one_apply_eq_zero₂ W' V fun j hj => ?_
      subst hj
      apply hnotW j
      have h1 : G.red t - algebraMap (IsLocalRing.ResidueField O) Fb (ta i) ∈ (W' j).1 :=
        ((W' j).1.valuation_le_one_iff _).1 (le_of_lt hv)
      have h2 := (W' j).1.add_mem _ _ h1 ((W' j).2.1 (ta i))
      rwa [sub_add_cancel] at h2
    rw [hG0r, Finsupp.sub_apply, Finsupp.smul_apply, hW0, hBfib i V hv]
    simp
  · intro V hV
    obtain ⟨j, rfl⟩ := (hiff V).1 hV
    rw [hP' j]
    exact hnotW j
  · intro V htV hG0 i hv
    rw [Finsupp.sub_apply, Finsupp.smul_apply, hoffP V htV] at hG0
    have hBV : 0 < B V := by
      have := hB0 V
      simp at hG0
      omega
    have hle := apply_le_redDiv2_apply_redPt2 G h hall B hB0 V
    rw [hBr, hBfib i _ hv] at hle
    omega
  · intro r
    refine ⟨hphA r, hphL r, PadicSections.K.SpanA_int t (ph r) fun P htP => ?_⟩
    obtain ⟨π, hπ⟩ := hunifE P
    have h1 := PadicSections.G.V.valuation_pos_and_lt_one_of_isUnif hπ
    have hin := mem_riemannRochSpace_iff_inL₃.1 (hphL r) P π hπ
    rw [Finsupp.sub_apply, Finsupp.smul_apply, hoffP P htP] at hin
    simp only [smul_zero, zero_sub, neg_neg] at hin
    rw [← P.1.valuation_le_one_iff]
    refine hin.trans ?_
    rw [← zpow_zero (P.1.valuation π)]
    exact (zpow_le_zpow_iff_right_of_lt_one₀ h1.1 h1.2).2 (hB0 P)
  · intro r
    rw [hphr r, hG0r]
    exact hfbL r
  · have e : (fun r => G.red (ph r)) = fb := funext hphr
    rw [e]
    exact hli
  · rw [hphr 0, hG0r]
    exact hfb0

end G
end PadicSections
