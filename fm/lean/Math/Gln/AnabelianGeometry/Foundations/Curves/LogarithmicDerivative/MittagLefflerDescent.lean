import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.AutomorphismAdditive
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ReductionData
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def MittagLefflerDescent : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ ζ : C.CurvePlace₂ →₀ C.F, (∀ U, ζ U ∈ C.FunctionSubfieldOver (k0 K k Ω)) → (∀ U ∈ ζ.support, C.IsRationalPointOver (k0 K k Ω) U) →
    ∀ φ : C.F, IsCongruentModAdeles C 0 ζ φ → ∃ φ₀ ∈ C.FunctionSubfieldOver (k0 K k Ω), IsCongruentModAdeles C 0 ζ φ₀

def MemBaseOfMemAllSpecializations : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], IsUniversalDomain p K k Ω →
  ∀ x : Ω, (∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → x ∈ s.w) → x ∈ k0 K k Ω

theorem mem_place_of_genericPoint₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver L P) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver L) :
    f ∈ P.1 := by
  by_contra hfP
  have hinv : f⁻¹ ∈ P.1 := (P.1.mem_or_inv_mem f).resolve_left hfP
  have hf0 : f ≠ 0 := fun h => hfP (h ▸ P.1.zero_mem)
  have hlt : P.1.valuation f⁻¹ < 1 := by
    have h1 : 1 < P.1.valuation f := by
      by_contra h; exact hfP ((ValuationSubring.valuation_le_one_iff _ _).1 (not_lt.1 h))
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1
  refine hP f⁻¹ (inv_mem hf) ?_ ⟨hinv, 0, zero_mem _, by simpa using hlt⟩
  rintro ⟨a, -, ha⟩
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [map_zero] at ha; exact hf0 (inv_eq_zero.1 ha.symm)
  apply hfP
  have : f = algebraMap Ω C.F a⁻¹ := by rw [map_inv₀, ha, inv_inv]
  rw [this]
  exact P.2.1 _

theorem placeValue_sub {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {a b : C.F} (ha : a ∈ V.1)
    (hb : b ∈ V.1) : C.vl V (a - b) = C.vl V a - C.vl V b := by
  have h := (C.placeValue_sum_algebraMap_mul hF hΩ V ![1, -1] ![a, b] (by
    intro i; fin_cases i <;> simpa)).2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    map_one, one_mul, map_neg, neg_one_mul, neg_mul] at h
  rw [← sub_eq_add_neg] at h
  rw [h]; ring

theorem logDeriv_descent_of_mittagLefflerDescent (hSrP : SrP) (hRs : ResidueStatement) (hTvD : MittagLefflerDescent) (hSep : MemBaseOfMemAllSpecializations) : PdB := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X Y' hX hX0 hBz ga hga hdiv ξ hξ
  obtain ⟨ζ, hζ⟩ := hSrP p K k Ω hp hU C hC Δ C' hC' Δ' P hP X ξ ⟨hX, hX0⟩ hξ
  have hz : ∀ η ∈ Δ'.FormsWithBoundedPoles (-0), Δ'.pr ζ η = 0 := by
    intro η hη
    rw [neg_zero] at hη
    rw [hBz ξ ζ hξ hζ ⟨η, hη⟩]
    exact map_zero (ResiduePairingLinearMap hp hU hC Δ ξ)
  obtain ⟨φ, hφ⟩ := (((hRs p K k Ω hp hU C' hC' Δ').2.2.2 0).1 ζ).2 hz
  obtain ⟨φ₀, hφ₀, hT⟩ := hTvD p K k Ω hp hU C' hC' ζ hζ.1 hζ.2.1 φ hφ
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hφP : φ₀ ∈ P.1 := mem_place_of_genericPoint₂ C' _ P hP φ₀ hφ₀
  have hmem : Δ.pr ξ (Δ.dl ga) - C'.vl P φ₀ ∈ k0 K k Ω := by
    refine hSep p K k Ω hU _ fun s hs => ?_
    obtain ⟨u, rd, rp, hRj⟩ := jR_holds p K k Ω hp hU C hC s hs
    obtain ⟨u', rd', rp', hRj'⟩ := jR_holds p K k Ω hp hU C' hC' s hs
    have h1 := hζ.2.2 s u rd rp u' rd' rp' hs hRj hRj' ga (p • Y' - X) Y' hga hdiv (by
      intro x hx
      rw [show X + (p • Y' - X) - p • Y' = 0 by abel] at hx
      simp at hx)
    have hzr : ζ (rp' P) ∈ C'.FunctionSubfieldOver (k0 K k Ω) := hζ.1 _
    have hreg : ζ (rp' P) - φ₀ ∈ (rp' P).1 := by
      obtain ⟨τ, hτ⟩ := PadicSections.G.SUnitFiniteGeneration.unif_ex hC'.1 (rp' P)
      have h2 := hT (rp' P) τ hτ
      simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at h2
      exact (ValuationSubring.valuation_le_one_iff _ _).1 h2
    obtain ⟨-, hP2⟩ := hRj'.2.2.2.2.2.1 P _ (sub_mem hzr hφ₀) hreg
    have hzP : ζ (rp' P) ∈ P.1 := mem_place_of_genericPoint₂ C' _ P hP _ hzr
    rw [placeValue_sub C' hC'.1 hΩ P hzP hφP] at hP2
    have := add_mem h1 hP2
    simpa using this
  have hk : k0 K k Ω ≤ C'.ptF (k0 K k Ω) P := fun a ha =>
    IntermediateField.subset_adjoin K _ (Or.inl ha)
  have hφv : C'.vl P φ₀ ∈ C'.ptF (k0 K k Ω) P :=
    IntermediateField.subset_adjoin K _ (Or.inr ⟨φ₀, hφ₀, hφP, rfl⟩)
  have := add_mem (hk hmem) hφv
  simpa using this

end PadicSections.G.Mv
