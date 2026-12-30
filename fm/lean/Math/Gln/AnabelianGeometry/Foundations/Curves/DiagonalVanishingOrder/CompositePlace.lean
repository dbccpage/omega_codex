import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.GenericValuesInjective
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.CompositeReduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.GenericComponents
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.DivisionPoints
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition PadicSections.G.ThetaVarieties.GenericPairOverField

theorem red_comp_sub_red_red_mem_lattice {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ} {k : Type} [Field k]
    [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}
    (hPs : ThetaFunctionFourthStatement) (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (sa sb : Sp Ω) (ha : sa.IsSpecializationOver (k0 K k Ω)) (hb : sb.IsSpecializationOver (k0 K k Ω)) (P0 : T.M) :
    T.red (comp sa sb) P0 - T.red sb (T.red sa P0) ∈ T.Λ := by
  obtain ⟨m, hm, hpm, hm2⟩ := SpecializationChain.exists_m hp
  obtain ⟨N, ψ, hψ, -, hinj⟩ := hPs p K k Ω hp hU h T hT m hm hpm
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  set P1 := T.red sa P0
  set P2 := T.red sb P1
  set s := comp sa sb
  set Q := T.red s P0
  have hs : s.IsSpecializationOver (k0 K k Ω) := specializationOver_comp ha hb
  obtain ⟨-, -, -, c4⟩ := hS0a p K k Ω hp hU h T hT (k0 K k Ω) hk0
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hm2' : 2 ≤ m ^ 2 := le_trans hm2 (Nat.le_self_pow (by norm_num) m)
  obtain ⟨B, hBf, hBs, hBnz⟩ := c4 (m ^ 2) 0 {P1, P2, Q} hm2' h0
  have d1 : T.ThetaTranslateProduct B P1 ≠ 0 := hBnz P1 (by simp)
  have d2 : T.ThetaTranslateProduct B P2 ≠ 0 := hBnz P2 (by simp)
  have dQ : T.ThetaTranslateProduct B Q ≠ 0 := hBnz Q (by simp)
  have key : ∀ j, ψ j Q = (T.ThetaTranslateProduct B Q / T.ThetaTranslateProduct B P2) * ψ j P2 := by
    intro j
    have hR := (hψ j B hBf hBs).2
    have t1 := hR sa P0 ha d1
    have t2 := hR sb P1 hb d2
    have tQ := hR s P0 hs dQ
    have e := to_unique s tQ (to_comp t1 t2)
    change ψ j Q / T.ThetaTranslateProduct B Q = ψ j P2 / T.ThetaTranslateProduct B P2 at e
    rw [div_eq_div_iff dQ d2] at e
    rw [div_mul_eq_mul_div, eq_div_iff d2]
    linear_combination e
  exact hinj P2 Q _ key

theorem compositeCentredOnDiagonal_of (hPs : ThetaFunctionFourthStatement) (hS0a : S0a) : CompositeCentredOnDiagonal := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V hD hP s₂ hs₂ hct
  have hGp : C.IsGenericPointOver (k0 K k Ω) S.P₂ := hS.2.2.2.2.2.1.1
  have hpm : ¬ p ∣ S.m := hS.2.2.2.2.1
  have c0 := c0_of p K k Ω hp hU
  have hk : ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L := fun L hL => (c0.2.1 L hL).1
  obtain ⟨-, ⟨hs₁, hc1, hc2, hr⟩⟩ := hD
  refine ⟨comp s₁ s₂, ⟨specializationOver_comp hs₁ hs₂, ?_, ?_, ?_⟩, ?_, fun a b c h1 h2 => to_comp h1 h2⟩
  · intro f hf hfV
    exact to_comp (hc1 f hf (mem_place_of_genericPoint C _ S.P₂ hGp f hf)) (hct f hf hfV)
  · intro f hf hfV
    exact to_comp (hc2 f hf (mem_place_of_genericPoint C _ S.P₂ hGp f hf)) (hct f hf hfV)
  · have e1 := red_comp_sub_red_red_mem_lattice hPs hS0a hp hU T hT s₁ s₂ hs₁ hs₂ (S.rep x)
    have e2 := red_shift T hT s₂ hs₂ hr
    have e3 := red_fix T hT hk (k0 K k Ω) c0.1 s₂ hs₂ x₀ ((thetaFunctionSecondStatement_of c0_of p K k Ω hp hU h T hT S.m hpm).2.2 x₀ hx₀)
    exact lam_trans T (lam_trans T e1 e2) e3
  · intro a
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨_, ⟨ha, rfl⟩, hb⟩
    · rintro ⟨b, ⟨ha, rfl⟩, hb⟩
      exact ⟨ha, hb⟩

end PadicSections.G
