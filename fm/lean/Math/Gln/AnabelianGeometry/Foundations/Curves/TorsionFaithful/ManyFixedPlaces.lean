import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.FixedPlacesBound
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Statement

namespace PadicSections
namespace G
open PadicSections.B PadicSections.V PadicSections.O

theorem autFixingManyPlacesEqId_of_principalDivisorDegreeZero (hB : CurveBasicProperties.{0}) (hdp : PrincipalDivisorDegreeZero₄.{0}) : AutFixingManyPlacesEqId := by
  classical
  intro k F _ _ _ _ g hF hg β hβ S hSc hS
  obtain ⟨-, hu, hdiv, hL0, hinf, -, -⟩ := hB k F hF
  have hg2 : 0 ≤ g := by
    have h := (hg.1 0).2
    rw [hL0] at h
    have e : HDiv.deg (0 : HDiv k F) = 0 := by simp [HDiv.deg]
    rw [e] at h
    omega
  have hdeg : ∀ V : HPlace k F, V.deg = 1 := CPDeg1_all k F hF
  by_cases hall : ∀ V, HPlace.push β V = V
  · exact aut_eq_id_of_fixes_all_places hF hu hdiv hinf β hβ hall
  exfalso
  push Not at hall
  obtain ⟨P, hP⟩ := hall
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = g + 1 := ⟨(g + 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨D0, hD0⟩ : ∃ D0 : HDiv k F, D0 = Finsupp.single P (n : ℤ) := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D1 : HDiv k F, D1 = Finsupp.single (HPlace.push β P) (n : ℤ) := ⟨_, rfl⟩
  have hD0n : 0 ≤ D0 := by
    intro V; rw [hD0]
    simp only [Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  have hD1n : 0 ≤ D1 := by
    intro V; rw [hD1]
    simp only [Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  have hdegD0 : HDiv.deg D0 = n := by rw [hD0, divisor_deg_single_eq_mul, hdeg]; simp
  have hdegD1 : HDiv.deg D1 = n := by rw [hD1, divisor_deg_single_eq_mul, hdeg]; simp
  have hrk : 2 ≤ (Module.finrank k (LSp D0) : ℤ) := by
    have := (hg.1 D0).2; rw [hdegD0] at this; omega
  have hsub : LSp (0 : HDiv k F) ≤ LSp D0 :=
    Submodule.span_mono fun f hf => inL_mono_divisor₄ hD0n hf
  have hne' : LSp (0 : HDiv k F) ≠ LSp D0 := by
    intro h; rw [← h, hL0] at hrk; omega
  obtain ⟨f, hfD0, hf0L⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hsub hne')
  have hfIn : InL D0 f := inL_of_mem_LSp₂ hfD0
  have hf0 : f ≠ 0 := by rintro rfl; exact hf0L (Submodule.zero_mem _)
  obtain ⟨X, hX⟩ := hdiv f hf0
  have hXD := le_of_InL hu hX hfIn
  have hXoff : ∀ V, V ≠ P → 0 ≤ X V := by
    intro V hV
    have h1 := hXD V
    have h2 : D0 V = 0 := by rw [hD0]; simp [Ne.symm hV]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at h1
    omega
  have hXβ : IsDivOf k F (β.σ f) (HDiv.push β X) := isDivOf_push₆ β hX
  have hnefix : β.σ f - f ≠ 0 := by
    intro h
    have e : β.σ f = f := sub_eq_zero.1 h
    rw [e] at hXβ
    have h1 := isDivOf_unique_of_exists_uniformizer hu hXβ hX
    have h2 := HDiv.push_apply β X P
    rw [h1] at h2
    have := hXoff _ hP
    have hXP : X P < 0 := by
      by_contra hc
      push Not at hc
      have h0X : 0 ≤ X + (0 : HDiv k F) := by
        intro V
        simp only [add_zero, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hV : V = P
        · rw [hV]; exact hc
        · exact hXoff V hV
      exact hf0L (mem_of_InL (InL_of_le hX h0X))
    omega
  obtain ⟨H, hH⟩ := hdiv _ hnefix
  have hpushD0 : HDiv.push β D0 = D1 := by rw [hD0, hD1]; exact divisor_push_single_eq β P n
  have hβIn : InL D1 (β.σ f) := by
    apply InL_of_le hXβ
    rw [← hpushD0, ← map_add]
    intro W
    obtain ⟨V, rfl⟩ : ∃ V, HPlace.push β V = W := ⟨_, HPlace.push_inv β W⟩
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    rw [HDiv.push_apply]
    simpa using hXD V
  have hle0 : D0 ≤ D0 + D1 := fun V => by
    have := hD1n V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at this ⊢
    omega
  have hle1 : D1 ≤ D0 + D1 := fun V => by
    have := hD0n V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at this ⊢
    omega
  have hhIn : InL (D0 + D1) (β.σ f - f) := by
    have a := inL_mono_divisor₄ hle1 hβIn
    have b := inL_mono_divisor₄ hle0 hfIn
    have c := inL_smul₂ (D0 + D1) (-1 : k) b
    rw [neg_one_smul] at c
    rw [sub_eq_add_neg]
    exact inL_add₅ _ a c
  have hHD := le_of_InL hu hH hhIn
  obtain ⟨G, hG⟩ : ∃ G : HDiv k F, G = H + (D0 + D1) := ⟨_, rfl⟩
  rw [← hG] at hHD
  have hS1 : ∀ Q ∈ S, 1 ≤ G Q := by
    intro Q hQ
    have hQf := hS Q hQ
    have hQP : Q ≠ P := by rintro rfl; exact hP hQf
    have hfQ : f ∈ Q.1 := mem_place_of_isDivOf_nonneg hu hX (hXoff Q hQP)
    have h1 := one_le_divisor_of_valuation_lt_one₂ hu hH (valuation_map_sub_lt_one_of_push_eq hF β hβ Q hQf hfQ)
    have h2 := hD0n Q
    have h3 := hD1n Q
    rw [hG]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at h2 h3 ⊢
    omega
  have hsumdeg : ∀ E : HDiv k F, HDiv.deg E = E.sum (fun _ a => a) := by
    intro E
    unfold HDiv.deg
    exact Finsupp.sum_congr fun V _ => by rw [hdeg V]; simp
  have hdegG : HDiv.deg G = 2 * n := by
    have e : HDiv.deg G = degHom k F G := rfl
    rw [e, hG, map_add, map_add]
    change HDiv.deg H + (HDiv.deg D0 + HDiv.deg D1) = _
    rw [hdp k F hF H ⟨_, hnefix, hH⟩, hdegD0, hdegD1]
    ring
  have hU : ∑ V ∈ G.support ∪ S, G V = G.sum (fun _ a => a) :=
    (Finsupp.sum_of_support_subset G Finset.subset_union_left (fun _ a => a)
      (fun _ _ => rfl)).symm
  have hle : ∑ V ∈ S, G V ≤ ∑ V ∈ G.support ∪ S, G V :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      (fun V _ _ => by simpa using hHD V)
  have hgeS : (S.card : ℤ) ≤ ∑ V ∈ S, G V := by
    have := Finset.card_nsmul_le_sum S G 1 hS1
    simpa using this
  rw [hsumdeg] at hdegG
  omega


theorem autFixingManyPlacesEqId_holds : AutFixingManyPlacesEqId :=
  autFixingManyPlacesEqId_of_principalDivisorDegreeZero CBaseT_base (principalDegreeZeroOfBaseFacts_holds CBaseT_base K.riemannRoch_algClosed)

end G
end PadicSections
