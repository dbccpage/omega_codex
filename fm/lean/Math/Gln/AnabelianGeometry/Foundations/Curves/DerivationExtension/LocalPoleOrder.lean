import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.LocalEquations
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.LocalDuality

noncomputable section

open Classical

namespace PadicSections.G.DerivationLocalRegularity

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem reg (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (hGn : PlaceDivisorTowerClause)
    (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F)
    (hK4 : ∀ (δ : C.F → C.F) (t : C.F) (V : C.CurvePlace₂) (a : Ω), IsDerivationLiftToFunctions C L D δ → t ∈ C.FunctionSubfieldOver L →
      B.IsUnif V (t - algebraMap Ω C.F a) → δ t ∈ V.1 → ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → δ f ∈ V.1)
    (hL : IsDerivationLiftToFunctions C L D δ) (h0 : ∀ f ∈ C.F₀, δ f = 0) :
    ∀ V : C.CurvePlace₂, ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → δ f ∈ V.1 := by
  intro V
  obtain ⟨t, ht0, -, hunif⟩ := (hGn p K k Ω hp hU C hC).1 V
  exact hK4 δ t V _ hL (Subfield.subset_closure (Or.inl ht0)) hunif
    (by rw [h0 t ht0]; exact V.1.zero_mem)

theorem phi (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (hRs : ResidueStatement)
    (δ : C.F → C.F) (X : C.Dv) (γ : C.CurvePlace₂ → C.F)
    (hunif : ∀ V : C.CurvePlace₂, ∃ π : C.F, B.IsUnif V π)
    (hav : ∀ h ∈ Δ.FormsWithBoundedPoles 0, Δ.av δ 0 X γ h = 0) :
    ∃ φ : C.F, ∀ V : C.CurvePlace₂, (if V ∈ X.support then δ (γ V) / γ V else 0) - φ ∈ V.1 := by
  set g : C.CurvePlace₂ → C.F := fun V => if V ∈ X.support then δ (γ V) / γ V else 0 with hg
  let ξ : C.CurvePlace₂ →₀ C.F := Finsupp.onFinset X.support g (fun V hV => by
    by_contra hn; exact hV (by rw [hg]; simp only [if_neg hn]))
  have hpr : ∀ h ∈ Δ.FormsWithBoundedPoles (-0), Δ.pr ξ h = 0 := by
    intro h hh
    rw [neg_zero] at hh
    rw [← hav h hh]
    unfold CoordinateDerivation₂.pr CoordinateDerivation₂.av
    rw [Finsupp.onFinset_sum _ (fun V => by rw [zero_mul]; exact residue_at_place_zero hp hU hC Δ V)]
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [hg]
    simp only [if_pos hV, Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply, zero_mul, sub_zero]
  obtain ⟨φ, hφ⟩ := ((hRs p K k Ω hp hU C hC Δ).2.2.2 0).1 ξ |>.2 hpr
  refine ⟨φ, fun V => ?_⟩
  obtain ⟨π, hπ⟩ := hunif V
  have h1 := hφ V π hπ
  rw [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at h1
  have h2 : ξ V = g V := rfl
  rw [h2] at h1
  exact (V.1.valuation_le_one_iff _).1 h1

theorem loc (C : Cv K Ω) (L : IntermediateField K Ω) (δ : C.F → C.F) (hδ : DerOn (C.FunctionSubfieldOver L) δ)
    (V : C.CurvePlace₂) (hreg : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → δ f ∈ V.1) (e ψ a τ : C.F) (m : ℤ)
    (he : e ∈ C.FunctionSubfieldOver L) (he0 : e ≠ 0) (ha : a ∈ C.FunctionSubfieldOver L) (hτ0 : V.1.valuation τ ≠ 0)
    (hev : V.1.valuation e = V.1.valuation τ ^ m) (hψ : δ e / e - ψ ∈ V.1)
    (hav : V.1.valuation a ≤ V.1.valuation τ ^ (-m)) :
    V.1.valuation (δ a + ψ * a) ≤ V.1.valuation τ ^ (-m) := by
  have hae : a * e ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_mul, hev]
    calc V.1.valuation a * V.1.valuation τ ^ m ≤ V.1.valuation τ ^ (-m) * V.1.valuation τ ^ m :=
          mul_le_mul' hav le_rfl
      _ = 1 := by rw [← zpow_add₀ hτ0, neg_add_cancel, zpow_zero]
  have hd := hreg (a * e) (mul_mem ha he) hae
  have hL := (hδ a ha e he).2.2
  have heq : δ a + ψ * a = δ (a * e) / e - a * (δ e / e - ψ) := by
    rw [hL]; field_simp; ring
  rw [heq]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_div₀, hev, zpow_neg, div_eq_mul_inv]
    have := (V.1.valuation_le_one_iff _).2 hd
    calc V.1.valuation (δ (a * e)) * (V.1.valuation τ ^ m)⁻¹ ≤ 1 * (V.1.valuation τ ^ m)⁻¹ :=
          mul_le_mul' this le_rfl
      _ = _ := one_mul _
  · rw [map_mul]
    have := (V.1.valuation_le_one_iff _).2 hψ
    calc V.1.valuation a * V.1.valuation (δ e / e - ψ) ≤ V.1.valuation τ ^ (-m) * 1 :=
          mul_le_mul' hav this
      _ = _ := mul_one _

end PadicSections.G.DerivationLocalRegularity
