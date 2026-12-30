import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.PrincipalInvariance
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.SeventhCondition
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.StableSubspace
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.DivisorFromSpace

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem divisorClassFieldFourthClause_of_Ac (hAc : PlaceDivisorThirdStatement) : DivisorClassFieldFourthClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC X hX σ
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F C.g := hC.2.1
  obtain ⟨-, -, hAσ⟩ := hAc p K k Ω hp hU C hC
  obtain ⟨hL, -, -⟩ := hAσ σ
  set τ := (C.lift σ).σ with hτdef
  have hτ : ∀ (a : Ω) (x : C.F), τ (a • x) = σ.toEquiv a • τ x := lift_algEquiv_smul C hC σ
  have hF0 : ∀ f ∈ C.F₀, τ f = f := (hC.2.2.2.2.2.2.1 σ).2
  have himg := functionSpace_galois_smul_eq_image hAc hp hU C hC σ X
  have hX' : C.gs σ X ∈ B.DegreeZeroDivisors Ω C.F := by
    have h0 : X.deg = 0 := hX
    show (C.gs σ X).deg = 0
    rw [(hL X).1, h0]
  have hfl : ∀ Y : C.Dv, Y ∈ B.DegreeZeroDivisors Ω C.F → ∀ L : IntermediateField K Ω,
      (C.fl Y ≤ L ↔ C.RiemannRochProductSpace Y = Submodule.span Ω ((C.RiemannRochProductSpace Y : Set C.F) ∩ C.RationalRiemannRochSpan L)) :=
    fun Y hY L => (curveWithFormSixthStatement_holds p K k Ω hp hU C hC L Y hY).2
  constructor
  · intro hpr
    have hgs : C.gs σ X = X + (C.gs σ X - X) := by abel
    have hUXe : C.RiemannRochProductSpace (C.gs σ X) = C.RiemannRochProductSpace X := by rw [hgs]; exact FieldOfClassZero.UX_add_principal C hpr X
    rw [hUXe] at himg
    obtain ⟨s, hs, hb, hsp⟩ := RationalBasisExistence.basis_exists C hC
    haveI : FiniteDimensional Ω (C.RiemannRochProductSpace X) := by
      haveI := ((hC.2.1).1 (C.nInf (3 * C.g))).1
      exact Submodule.finiteDimensional_of_le (RationalBasisExistence.UX_le_riemannRochSpace C X)
    have hUb : C.RiemannRochProductSpace X ≤ Submodule.span Ω (Set.range ((↑) : s → C.F)) := by
      rw [hsp]; exact RationalBasisExistence.UX_le_riemannRochSpace C X
    have hst : ∀ x ∈ C.RiemannRochProductSpace X, τ.toAddMonoidHom x ∈ C.RiemannRochProductSpace X := by
      intro x hx
      have : τ x ∈ (C.RiemannRochProductSpace X : Set C.F) := by rw [himg]; exact ⟨x, hx, rfl⟩
      exact this
    have hcond := FixedFieldStableSpan.stable_spanned hb (C.RiemannRochProductSpace X) hUb σ τ.toAddMonoidHom hτ
      (fun i => hF0 _ (hs i.2).2) hst
    rw [← RationalBasisExistence.Fb_eq_FbG C hC hs hb hsp] at hcond
    have hle := (hfl X hX _).2 hcond
    intro a ha
    exact (FixedFieldStableSpan.mem_fixF σ a).1 (hle ha)
  · intro hfix
    have hFb : ∀ x ∈ C.RationalRiemannRochSpan (C.fl X), τ x = x := by
      rintro x ⟨n, a, b, ha, hb, rfl⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hτ, hF0 _ (hb i).1]
      show σ (a i) • b i = a i • b i
      rw [hfix _ (ha i)]
    have hsp := (hfl X hX (C.fl X)).1 le_rfl
    have hUXe : C.RiemannRochProductSpace (C.gs σ X) = C.RiemannRochProductSpace X := by
      apply SetLike.ext'
      rw [himg]
      conv_lhs => rw [hsp]
      rw [SpanImage.img_span σ.toEquiv τ hτ]
      have : τ '' ((C.RiemannRochProductSpace X : Set C.F) ∩ C.RationalRiemannRochSpan (C.fl X)) = (C.RiemannRochProductSpace X : Set C.F) ∩ C.RationalRiemannRochSpan (C.fl X) :=
        Set.EqOn.image_eq_self fun x hx => hFb x hx.2
      rw [this, ← hsp]
    obtain ⟨y₁, hy₁, E, r, hE, hEd, hr, hXy, hU1⟩ := supportRationality_riemannRochSpace_holds p K k Ω hp hU C hC X hX
    obtain ⟨y₂, hy₂, E', r', hE', hEd', hr', hXy', hU2⟩ := supportRationality_riemannRochSpace_holds p K k Ω hp hU C hC _ hX'
    rw [hUXe, hU1] at hU2
    have hdeg : ∀ (E : C.Dv) (r : ℕ), E.deg = r → r ≤ C.g →
        2 * (C.g : ℤ) ≤ (C.nInf (3 * (C.g : ℤ)) - E).deg := by
      intro E r hEd hr
      rw [DivisorDegreeRank.divisor_deg_sub₁₀, deg_multiple_infinity C hF, hEd]
      omega
    have hEE := DivisorFromRiemannRochSpace.det hF hg (hdeg E r hEd hr) (hdeg E' r' hEd' hr') hU2
    have hEE' : E = E' := by
      have := congrArg (fun D => C.nInf (3 * (C.g : ℤ)) - D) hEE
      simpa using hEE
    have hrr : r = r' := by
      have : (r : ℤ) = r' := by rw [← hEd, ← hEd', hEE']
      exact_mod_cast this
    have : C.gs σ X - X = y₁ - y₂ := by
      have h1 : X = E - C.nInf r - y₁ := by rw [← hXy]; abel
      have h2 : C.gs σ X = E' - C.nInf r' - y₂ := by rw [← hXy']; abel
      rw [h2, h1, hEE', hrr]; abel
    rw [this]
    exact sub_mem hy₁ hy₂

end PadicSections.G.ThetaVarieties
