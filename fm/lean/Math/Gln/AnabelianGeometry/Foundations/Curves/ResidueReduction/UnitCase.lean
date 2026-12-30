import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.Induction
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles

noncomputable section

open Classical

namespace PadicSections.G.ReductionUnitCase

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FunctionReductionAdditive PadicSections.G.ReductionLinearCombination PadicSections.G.PlaceValuationUnits PadicSections.G.SumOfResidues PadicSections.G.SpecializationRingOperations

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
  (p : ℕ) (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
  (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) {rp : C.CurvePlace₂ → C.CurvePlace₂} {y : C.CurvePlace₂} {t : C.F}
  (hF : ∀ x, rp x = y → t ∈ x.1 ∧ B.IsUnif x (t - algebraMap Ω C.F (C.vl x t)) ∧
    ∀ x', rp x' = y → C.vl x' t = C.vl x t → x' = x)
  {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F}
  (hloc : IsLocalHom rd)
  (hc : ∀ (a : Ω) (h : a ∈ s.w), ∃ h' : algebraMap Ω C.F a ∈ u,
      rd ⟨_, h'⟩ = algebraMap Ω C.F (s.ρ ⟨a, h⟩))
  (hV : ∀ (f : u) (y : C.CurvePlace₂), (∀ x, rp x = y → (f : C.F) ∈ x.1) →
      rd f ∈ y.1 ∧ ∀ x, rp x = y → s.SpecializesTo₂ (C.vl x f) (C.vl y (rd f)))
  (hw : ∀ x, rp x = y → ∃ h : C.vl x t ∈ s.w, s.ρ ⟨_, h⟩ = C.vl y t)
  (hty : B.IsUnif y (t - algebraMap Ω C.F (C.vl y t)))
  (htr : Red rd t t)

include hp hU hC hF hloc hc hV hw hty htr


theorem reduction_linearFactorProduct (A : Multiset Ω) (hA : ∀ b ∈ A, ∃ h : b ∈ s.w, s.ρ ⟨b, h⟩ = C.vl y t) :
    Red rd (LinearFactorProduct₄ t A) ((t - algebraMap Ω C.F (C.vl y t)) ^ Multiset.card A) := by
  induction A using Multiset.induction_on with
  | empty => simp only [LinearFactorProduct₄, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]; exact red_one
  | cons b A ih =>
    obtain ⟨hb, hρ⟩ := hA b (Multiset.mem_cons_self b A)
    have h1 := red_sub htr (red_const hc b hb)
    rw [hρ] at h1
    have h2 := red_mul h1 (ih fun c hc' => hA c (Multiset.mem_cons_of_mem hc'))
    simp only [LinearFactorProduct₄, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ'] at h2 ⊢
    exact h2

theorem core_unit (ψ : u) (hψ : rd ψ ≠ 0) :
    s.SpecializesTo₂ (∑ᶠ x, ResiduesOverPlace rp y t ψ x) (C.cf y (t - algebraMap Ω C.F (C.vl y t)) 1 (rd ψ)) := by
  have : IsLocalHom rd := hloc
  set τ := t - algebraMap Ω C.F (C.vl y t) with hτ
  have hτ0 : τ ≠ 0 := by
    intro h0
    have := B.Voc_unif_ne_zero y hty
    rw [h0, map_zero] at this
    exact this rfl
  have hψ0 : (ψ : C.F) ≠ 0 := by
    intro h0; apply hψ
    have : ψ = 0 := Subtype.ext h0
    rw [this, map_zero]
  obtain ⟨Dψ, hDψ⟩ := PadicSections.G.CapCntZ.div_exists hC.1 hψ0
  set P := Dψ.support.filter (fun x => rp x = y ∧ Dψ x < 0) with hPdef
  set A : Multiset Ω := ∑ x ∈ P, Multiset.replicate (Dψ x).natAbs (C.vl x t) with hAdef
  have hA : ∀ b ∈ A, ∃ x, rp x = y ∧ C.vl x t = b := by
    intro b hb
    obtain ⟨x, hx, hbx⟩ := Multiset.mem_sum.1 hb
    exact ⟨x, (Finset.mem_filter.1 hx).2.1, (Multiset.eq_of_mem_replicate hbx).symm⟩
  have hAw : ∀ b ∈ A, ∃ h : b ∈ s.w, s.ρ ⟨b, h⟩ = C.vl y t := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := hA b hb
    exact hw x hx
  have hcount : ∀ x', rp x' = y →
      A.count (C.vl x' t) = if x' ∈ P then (Dψ x').natAbs else 0 := by
    intro x' hx'
    rw [hAdef, Multiset.count_sum']
    simp only [Multiset.count_replicate]
    rw [Finset.sum_congr rfl (g := fun x => if x' = x then (Dψ x).natAbs else 0)]
    · rw [Finset.sum_ite_eq]
    · intro x hx
      have hxf := (Finset.mem_filter.1 hx).2.1
      by_cases h : x' = x
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro h'
        exact h ((hF x hxf).2.2 x' hx' h'.symm)
  have hPm := reduction_linearFactorProduct p k hp hU hC hF hloc hc hV hw hty htr A hAw
  have hHomologyReduction := red_mul (⟨ψ.2, rfl⟩ : Red rd (ψ : C.F) (rd ψ)) hPm
  obtain ⟨hHu, hHv⟩ := hHomologyReduction
  have hreg : ∀ x', rp x' = y → (ψ : C.F) * LinearFactorProduct₄ t A ∈ x'.1 := by
    intro x' hx'
    have hu' := (hF x' hx').2.1
    rw [← x'.1.valuation_le_one_iff, map_mul, hDψ x' _ hu', val_prod p k hp hU hC hF x' hx' A,
      hcount x' hx', ← zpow_natCast, ← zpow_add₀ (B.Voc_unif_ne_zero x' hu')]
    refine (zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero x' hu')) hu'.1).2 ?_
    split_ifs with hP
    · have := (Finset.mem_filter.1 hP).2.2
      omega
    · by_cases hs : x' ∈ Dψ.support
      · have : ¬ (rp x' = y ∧ Dψ x' < 0) := fun h => hP (Finset.mem_filter.2 ⟨hs, h⟩)
        push Not at this
        have := this hx'
        simp; omega
      · rw [Finsupp.notMem_support_iff.1 hs]; simp
  have hPne := linearFactorProduct_ne_zero p k hp hU hC hF A hA
  have hci := core_ind p k hp hU hC hF hloc hc hV hw hty htr A hA ⟨_, hHu⟩ hreg
  have e1 : (ψ : C.F) * LinearFactorProduct₄ t A * (LinearFactorProduct₄ t A)⁻¹ = ψ := by field_simp
  have e2 : rd ⟨_, hHu⟩ * (τ ^ Multiset.card A)⁻¹ = rd ψ := by
    rw [hHv]; exact mul_inv_cancel_right₀ (pow_ne_zero _ hτ0) _
  simp only at hci
  rw [e1, e2] at hci
  exact hci

end PadicSections.G.ReductionUnitCase
