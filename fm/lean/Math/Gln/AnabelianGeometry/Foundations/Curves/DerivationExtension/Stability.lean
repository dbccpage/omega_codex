import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.RiemannRochSpaceStable
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.Descent
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.CommonCoordinates
import Gln.AnabelianGeometry.Foundations.Curves.CartierDescent.Main

noncomputable section

open Classical

open scoped Pointwise

namespace PadicSections.G.DerivationStability

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem drK (hKa0 : KodairaSpencerStatement) (hRs : ResidueStatement) : PadicSections.G.DerivationDescentParts.DrK := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L D δ X γ hD hL h0 hX hX0 hγ hav f hfU hfL
  have hF := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨-, hunif, -, -⟩ := PadicSections.V.CBaseT_base Ω C.F hF
  have hK4 := (hKa0 p K k Ω hp hU C hC Δ L D hD).2.2.2.1
  have hreg := PadicSections.G.DerivationLocalRegularity.reg hp hU C hC gn_holds₃ L D δ hK4 hL h0
  obtain ⟨φ, hφ⟩ := PadicSections.G.DerivationLocalRegularity.phi hp hU C hC Δ hRs δ X γ hunif hav
  have hγ0 : ∀ V, γ V ≠ 0 := by
    intro V h0'
    obtain ⟨τ, hτ⟩ := hunif V
    have := (hγ V).2 τ hτ
    rw [h0', map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero V hτ) this.symm
  have hδ1 : δ 1 = 0 := h0 1 (one_mem _)
  have hφall : ∀ V : C.CurvePlace₂, δ (γ V) / γ V - φ ∈ V.1 := by
    intro V
    by_cases hV : V ∈ X.support
    · have := hφ V; rwa [if_pos hV] at this
    · have h1 := hφ V
      rw [if_neg hV, zero_sub, neg_mem_iff] at h1
      have hX0V : X V = 0 := Finsupp.notMem_support_iff.1 hV
      obtain ⟨τ, hτ⟩ := hunif V
      have hv : V.1.valuation (γ V) = 1 := by rw [(hγ V).2 τ hτ, hX0V, zpow_zero]
      have hg1 : γ V ∈ V.1 := (V.1.valuation_le_one_iff _).1 hv.le
      have hg2 : (γ V)⁻¹ ∈ V.1 := (V.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hv, inv_one])
      have hd := hreg V (γ V) (hγ V).1 hg1
      rw [div_eq_mul_inv]
      exact sub_mem (mul_mem hd hg2) h1
  obtain ⟨t, htb, htu⟩ := hC.2.2.2.2.2.2.2.1.1
  have ht0 : t ∈ C.F₀ := functionsOver_bot_le_baseFunctionField C hC htb
  have htL : t ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl ht0)
  set P := B.LSp (X + C.nInf (C.rX X)) with hPdef
  set Q := B.LSp (C.nInf (3 * (C.g : ℤ) - C.rX X) - X) with hQdef
  have hPs := PadicSections.G.DerivationDescentOneSide.side C L δ hL.1 hreg t htL (h0 t ht0) htu γ X hγ φ hφall (C.rX X)
  have hγi : ∀ V : C.CurvePlace₂, (γ V)⁻¹ ∈ C.FunctionSubfieldOver L ∧ ∀ τ : C.F, B.IsUnif V τ →
      V.1.valuation ((γ V)⁻¹) = V.1.valuation τ ^ ((-X) V) := by
    intro V
    refine ⟨inv_mem (hγ V).1, fun τ hτ => ?_⟩
    rw [map_inv₀, (hγ V).2 τ hτ, Finsupp.neg_apply, zpow_neg]
  have hψi : ∀ V : C.CurvePlace₂, δ ((γ V)⁻¹) / (γ V)⁻¹ - -φ ∈ V.1 := by
    intro V
    have hl := (hL.1 _ (hγ V).1 _ (inv_mem (hγ V).1)).2.2
    rw [mul_inv_cancel₀ (hγ0 V), hδ1] at hl
    have heq : δ ((γ V)⁻¹) / (γ V)⁻¹ - -φ = -(δ (γ V) / γ V - φ) := by
      have hdg : δ ((γ V)⁻¹) * γ V = -(δ (γ V) / γ V) := by
        rw [div_eq_inv_mul]; linear_combination -hl
      rw [div_inv_eq_mul, hdg]; ring
    rw [heq]; exact neg_mem (hφall V)
  have hQs := PadicSections.G.DerivationDescentOneSide.side C L δ hL.1 hreg t htL (h0 t ht0) htu (fun V => (γ V)⁻¹) (-X)
    hγi (-φ) hψi (3 * (C.g : ℤ) - C.rX X)
  have hQeq : Q = B.LSp (-X + C.nInf (3 * (C.g : ℤ) - C.rX X)) := by
    rw [hQdef, sub_eq_neg_add]
  have hOP : C.IsSpannedOverSubfield L P := hX (C.rX X)
  have hOQ : C.IsSpannedOverSubfield L Q := by
    rw [hQeq]; exact PadicSections.G.LogDerivInverseDivisor.gl_neg p K k Ω hp hU C hC L X hX _
  set S : Set C.F := ((P : Set C.F) ∩ C.FunctionSubfieldOver L) * ((Q : Set C.F) ∩ C.FunctionSubfieldOver L) with hSdef
  have hUX : C.RiemannRochProductSpace X = Submodule.span Ω S := by
    unfold Cv.RiemannRochProductSpace
    rw [← hPdef, ← hQdef]
    conv_lhs => rw [hOP, hOQ]
    exact Submodule.span_mul_span _ _ _
  have hSL : S ⊆ C.FunctionSubfieldOver L := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact mul_mem ha.2 hb.2
  have hSU : S ⊆ C.RiemannRochProductSpace X := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact Submodule.mul_mem_mul ha.1 hb.1
  have hδS : ∀ y ∈ S, δ y ∈ C.RiemannRochProductSpace X := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hab := (hL.1 a ha.2 b hb.2).2.2
    have hpa := hPs a ha.1 ha.2
    have hqb := hQs b (by rw [← hQeq]; exact hb.1) hb.2
    rw [← hQeq] at hqb
    have heq : δ (a * b) = (δ a + φ * a) * b + a * (δ b + -φ * b) := by rw [hab]; ring
    rw [heq]
    exact add_mem (Submodule.mul_mem_mul hpa hb.1) (Submodule.mul_mem_mul ha.1 hqb)
  exact PadicSections.G.SumMembershipDescent.desc hp hU C hC L D δ hL (C.RiemannRochProductSpace X) S hSL hSU hδS f (hUX ▸ hfU) hfL

end PadicSections.G.DerivationStability
