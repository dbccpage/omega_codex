import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.LocalPoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.KernelSubfield
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.MembershipCriterion

noncomputable section

open Classical

namespace PadicSections.G.DerivationDescentOneSide

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem side (C : Cv K Ω) (L : IntermediateField K Ω) (δ : C.F → C.F) (hδ : DerOn (C.FunctionSubfieldOver L) δ)
    (hreg : ∀ V : C.CurvePlace₂, ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → δ f ∈ V.1) (t : C.F) (htL : t ∈ C.FunctionSubfieldOver L)
    (ht0 : δ t = 0) (htu : B.IsUnif C.inf t) (γ' : C.CurvePlace₂ → C.F) (Y : C.Dv)
    (hγ : ∀ V : C.CurvePlace₂, γ' V ∈ C.FunctionSubfieldOver L ∧ ∀ τ : C.F, B.IsUnif V τ →
      V.1.valuation (γ' V) = V.1.valuation τ ^ (Y V))
    (ψ : C.F) (hψ : ∀ V : C.CurvePlace₂, δ (γ' V) / γ' V - ψ ∈ V.1) (N : ℤ) :
    ∀ a ∈ B.LSp (Y + C.nInf N), a ∈ C.FunctionSubfieldOver L → δ a + ψ * a ∈ B.LSp (Y + C.nInf N) := by
  intro a haL haF
  apply Submodule.subset_span
  intro V τ hτ
  have hτ0 : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
  set n : ℤ := C.nInf N V with hn
  have htv : V.1.valuation t ^ n = V.1.valuation τ ^ n := by
    by_cases hV : V = C.inf
    · subst hV; rw [le_antisymm (hτ.2 t htu.1) (htu.2 τ hτ.1)]
    · have : n = 0 := by
        rw [hn]; unfold Cv.nInf
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hV, smul_zero]
      rw [this, zpow_zero, zpow_zero]
  have hkt : t ∈ DerivationKernelSubfield (C.FunctionSubfieldOver L) δ hδ := ⟨htL, ht0⟩
  have hks : t ^ n ∈ DerivationKernelSubfield (C.FunctionSubfieldOver L) δ hδ := zpow_mem hkt n
  have hγ0 : γ' V ≠ 0 := by
    intro h0; have := (hγ V).2 τ hτ; rw [h0, map_zero] at this
    exact zpow_ne_zero _ hτ0 this.symm
  have ht00 : t ≠ 0 := by
    intro h0; have := B.Voc_unif_ne_zero C.inf htu; rw [h0, map_zero] at this; exact this rfl
  have hs0 : t ^ n ≠ 0 := zpow_ne_zero _ ht00
  set e := γ' V * t ^ n with he
  have heL : e ∈ C.FunctionSubfieldOver L := mul_mem (hγ V).1 hks.1
  have he0 : e ≠ 0 := mul_ne_zero hγ0 hs0
  have hev : V.1.valuation e = V.1.valuation τ ^ (Y V + n) := by
    rw [he, map_mul, map_zpow₀, htv, (hγ V).2 τ hτ, zpow_add₀ hτ0]
  have hde : δ e / e - ψ = δ (γ' V) / γ' V - ψ := by
    rw [he, ((hδ _ (hγ V).1 _ hks.1)).2.2, hks.2]
    field_simp
    ring
  have hla := PadicSections.G.DerivationLocalRegularity.loc C L δ hδ V (hreg V) e ψ a τ (Y V + n) heL he0 haF hτ0 hev
    (by rw [hde]; exact hψ V) (by
      have := Cv.curveDivisor_inL_of_mem_riemannRochSpace haL V τ hτ
      rwa [Finsupp.add_apply] at this)
  rw [Finsupp.add_apply]
  exact hla

end PadicSections.G.DerivationDescentOneSide
