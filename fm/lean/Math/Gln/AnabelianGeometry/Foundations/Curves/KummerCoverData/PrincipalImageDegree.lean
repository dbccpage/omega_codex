import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.MobiusGenerator
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.OneSide

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem mobiusDivisorImageDegree_holds : MobiusDivisorImageDegree := by
  intro k E k' E' _ _ _ _ _ _ _ _ hE hE' β₁ y Z B₀ m hy hZ hZB hB hdeg hm c c' hcc D hD hP
  obtain ⟨-, hU, -, hL0, -, hd1, -⟩ := PadicSections.V.CBaseT_base k E hE
  obtain ⟨-, -, -, -, -, hd1', -⟩ := PadicSections.V.CBaseT_base k' E' hE'
  have hDP : V.PrincipalDivisorDegreeZero₄.{0} := V.principalDegreeZeroOfBaseFacts_holds V.CBaseT_base K.riemannRoch_algClosed
  have hB0 : B₀ ≠ 0 := by
    rintro rfl
    have : (0 : HDiv k E).deg = 0 := by simp [HDiv.deg]
    omega
  have hnc : ∀ b : k, y ≠ algebraMap k E b := by
    intro b hyb
    obtain ⟨V, hV⟩ := Finsupp.ne_iff.1 hB0
    have hZV : Z V = 0 := (hZB V).resolve_right hV
    obtain ⟨t, ht⟩ := hU V
    by_cases hb : b = 0
    · have h0 := hy V t ht
      rw [hyb, hb, map_zero, map_zero] at h0
      exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) h0.symm
    · have e := isDivOf_unique_of_uniformizers hU hy (hyb ▸ isDivOf_algebraMap_zero b hb)
      have := congrArg (fun X => X V) e
      simp [hZV] at this
      exact hV this
  set w := (y - algebraMap k E c) / (y - algebraMap k E c') with hwdef
  have hyc : y - algebraMap k E c' ≠ 0 := sub_ne_zero.2 (hnc c')
  have hfy : FunctionFieldElementDegree k E y = m :=
    degreeEqPoleDegree_holds k E hE y Z B₀ m hZ hB hZB hdeg hm hy
  have hfw : FunctionFieldElementDegree k E w = m := by
    unfold FunctionFieldElementDegree
    rw [hwdef, adjoin_mobius_quotient_eq_adjoin y hnc c c' hcc]
    exact hfy
  set Dp : HDiv k E := D.mapRange (fun n => max n 0) (by simp) with hDp
  set Dn : HDiv k E := D.mapRange (fun n => max (-n) 0) (by simp) with hDn
  have hDe : D = Dp - Dn := by
    ext V
    simp only [hDp, hDn, Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply]
    omega
  have hp0 : 0 ≤ Dp := fun V => by simp [hDp]
  have hn0 : 0 ≤ Dn := fun V => by simp [hDn]
  have hpn : ∀ V, Dp V = 0 ∨ Dn V = 0 := fun V => by
    simp only [hDp, hDn, Finsupp.mapRange_apply]
    omega
  have hw0 : w ≠ 0 := ne_zero_of_isDivOf hE hD
  have hdegD : D.deg = 0 := hDP k E hE D ⟨w, hw0, hD⟩
  have hDn1 : 1 ≤ Dn.deg := by
    by_contra hlt
    push Not at hlt
    have hDn0 : Dn = 0 := by
      ext V
      have h1 := coeff_le_deg_of_effective hd1 hn0 V
      have h2 := hn0 V
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h2 ⊢
      omega
    have hdp : Dp.deg = 0 := by
      have e : D.deg = Dp.deg - Dn.deg := by
        rw [hDe]
        exact map_sub (degHom k E) Dp Dn
      have h00 : (0 : HDiv k E).deg = 0 := by simp [HDiv.deg]
      rw [hDn0, h00, sub_zero] at e
      omega
    have hDp0 : Dp = 0 := by
      ext V
      have h1 := coeff_le_deg_of_effective hd1 hp0 V
      have h2 := hp0 V
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h2 ⊢
      omega
    have hD0 : D = 0 := by rw [hDe, hDp0, hDn0, sub_zero]
    obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_isDivOf_zero hL0 (hD0 ▸ hD)
    by_cases ha1 : a = 1
    · apply hcc
      have : w = 1 := by rw [← ha, ha1, map_one]
      rw [hwdef, div_eq_one_iff_eq hyc] at this
      exact (algebraMap k E).injective (sub_right_injective this)
    · apply hnc ((a * c' - c) / (a - 1))
      have ha1' : algebraMap k E a - 1 ≠ 0 := by
        rw [← map_one (algebraMap k E), ← map_sub]
        exact (map_ne_zero _).2 (sub_ne_zero.2 ha1)
      rw [map_div₀, map_sub, map_sub, map_mul, map_one, eq_div_iff ha1']
      have e2 : algebraMap k E a * (y - algebraMap k E c') = y - algebraMap k E c := by
        rw [ha, hwdef, div_mul_cancel₀ _ hyc]
      linear_combination e2
  have hfw' : FunctionFieldElementDegree k E w = Dn.deg.toNat :=
    degreeEqPoleDegree_holds k E hE w Dp Dn Dn.deg.toNat hp0 hn0 hpn (by omega) (by omega)
      (hDe ▸ hD)
  have hDnm : Dn.deg = m := by omega
  obtain ⟨z₁, hz₁0, hz₁⟩ := hP
  refine ⟨z₁, degreeEqPoleDegree_holds k' E' hE' z₁ (divisorEquivOfPlaceEquiv β₁ Dp) (divisorEquivOfPlaceEquiv β₁ Dn) m ?_ ?_ ?_ ?_ hm ?_⟩
  · intro V
    show 0 ≤ Dp (β₁.symm V)
    exact hp0 _
  · intro V
    show 0 ≤ Dn (β₁.symm V)
    exact hn0 _
  · intro V
    exact hpn (β₁.symm V)
  · rw [deg_transport_eq_of_place_deg_one hd1 hd1', hDnm]
  · rw [← map_sub, ← hDe]
    exact hz₁

end G
end PadicSections

end
