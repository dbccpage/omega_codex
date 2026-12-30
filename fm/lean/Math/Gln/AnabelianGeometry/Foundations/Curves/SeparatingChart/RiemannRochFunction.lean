import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace ComponentReductionValues
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem deg_sum_single_eq_mul_card (T : Finset (HPlace K L)) (m : ℤ) (hd : ∀ x : HPlace K L, x.deg = 1) :
    HDiv.deg (∑ x ∈ T, Finsupp.single x m : HDiv K L) = m * T.card := by
  induction T using Finset.induction_on with
  | empty => simp [HDiv.deg]
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, divisor_deg_add₄, divisor_deg_single₃, ih, hd, Finset.card_insert_of_notMem ha]
    push_cast; ring

theorem exists_isUnif_single_pole_vanishing [IsAlgClosed K] (hF : IsFunField K L) (a0 p : HPlace K L) (T : Finset (HPlace K L))
    (hp : p ∉ T) (ha0 : a0 ∉ T) (hpa : p ≠ a0) (m : ℕ) :
    ∃ f : L, (∀ x, x ≠ a0 → f ∈ x.1) ∧ (∀ x ∈ T, ∀ π, IsUnif x π → x.1.valuation f ≤ x.1.valuation π ^ m) ∧
      IsUnif p f := by
  obtain ⟨g, -, h2⟩ := riemannRoch_exists_section_basePointFree (K := K) (F := L) hF
  obtain ⟨-, hu, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base K L hF
  set N : ℤ := 2 * g + m * T.card + 1 with hN
  set D : HDiv K L := Finsupp.single a0 N - (∑ x ∈ T, Finsupp.single x (m : ℤ)) - Finsupp.single p 1 with hDdef
  have hdeg : HDiv.deg D = 2 * g := by
    rw [hDdef, divisor_deg_sub₄, divisor_deg_sub₄, divisor_deg_single₃, divisor_deg_single₃, deg_sum_single_eq_mul_card T _ hdeg1,
      hdeg1, hdeg1, hN]
    push_cast; ring
  obtain ⟨f, E, hD, hE, hEp⟩ := h2 D (le_of_eq hdeg.symm) p
  have hsum : ∀ x, (∑ y ∈ T, Finsupp.single y (m : ℤ) : HDiv K L) x = if x ∈ T then (m : ℤ) else 0 := by
    intro x
    rw [Finsupp.finsetSum_apply]
    split_ifs with hx
    · rw [Finset.sum_eq_single x (fun y _ hyx => Finsupp.single_eq_of_ne (Ne.symm hyx)) (fun h => absurd hx h)]
      simp
    · exact Finset.sum_eq_zero fun y hy => Finsupp.single_eq_of_ne (fun h => hx (h ▸ hy))
  have hDx : ∀ x, D x = (if x = a0 then N else 0) - (if x ∈ T then (m : ℤ) else 0) - (if x = p then 1 else 0) := by
    intro x
    simp only [hDdef, Finsupp.coe_sub, Pi.sub_apply, hsum, Finsupp.single_apply]
    congr 1; congr 1 <;> simp [eq_comm]
    simp [eq_comm]
  have hEx : ∀ x, 0 ≤ E x + D x := fun x => by simpa using hE x
  refine ⟨f, fun x hx => ?_, fun x hx π hπ => ?_, ?_⟩
  · obtain ⟨π, hπ⟩ := hu x
    have h0 : 0 ≤ E x := by
      have := hEx x; rw [hDx x, if_neg hx] at this; split_ifs at this <;> omega
    apply (x.1.valuation_le_one_iff f).1
    rw [hD.2 x π hπ]
    have := (valuation_zpow_le_zpow_iff_of_isUnif₂ hπ (E x) 0).2 h0
    simpa using this
  · have hxa : x ≠ a0 := fun h => ha0 (h ▸ hx)
    have hxp : x ≠ p := fun h => hp (h ▸ hx)
    have hm : (m : ℤ) ≤ E x := by
      have := hEx x; rw [hDx x, if_neg hxa, if_pos hx, if_neg hxp] at this; omega
    rw [hD.2 x π hπ]
    have := (valuation_zpow_le_zpow_iff_of_isUnif₂ hπ (E x) m).2 hm
    simpa using this
  · obtain ⟨π, hπ⟩ := hu p
    have h1 : E p = 1 := by
      have := hEp; simp only [Finsupp.coe_add, Pi.add_apply] at this
      rw [hDx p, if_neg hpa, if_neg hp, if_pos rfl] at this; omega
    have hv : p.1.valuation f = p.1.valuation π := by rw [hD.2 p π hπ, h1, zpow_one]
    exact ⟨hv ▸ hπ.1, fun a ha => hv ▸ hπ.2 a ha⟩

end ComponentReductionValues
end PadicSections.G.LocalCurveModels
