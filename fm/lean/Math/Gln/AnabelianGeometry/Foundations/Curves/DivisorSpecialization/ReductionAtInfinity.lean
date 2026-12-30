import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.PrincipalReduction
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DegreeZero

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsReductionToInfinity : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
    ∃ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
      (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) ∧ C.IsCurveReductionAlong (k0 K k Ω) s u rd rp ∧ C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' ∧ rp' P = C'.inf ∧
        ∀ a b, s.SpecializesTo₂ a b → b ∈ k0 K k Ω

def ReductionsAgreeOnDivisors : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ X : C.Dv, X ∈ RationallySpannedDivisors C (C'.ptF (k0 K k Ω) P) → X ∈ PadicSections.B.DegreeZeroDivisors Ω C.F →
  ∀ (s₁ : Sp Ω) (u₁ : ValuationSubring C.F) (rd₁ : u₁ →+* C.F) (rp₁ : C.CurvePlace₂ → C.CurvePlace₂)
    (u₁' : ValuationSubring C'.F) (rd₁' : u₁' →+* C'.F) (rp₁' : C'.CurvePlace₂ → C'.CurvePlace₂)
    (s₂ : Sp Ω) (u₂ : ValuationSubring C.F) (rd₂ : u₂ →+* C.F) (rp₂ : C.CurvePlace₂ → C.CurvePlace₂)
    (u₂' : ValuationSubring C'.F) (rd₂' : u₂' →+* C'.F) (rp₂' : C'.CurvePlace₂ → C'.CurvePlace₂),
    s₁.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s₁ u₁ rd₁ rp₁ → C'.IsCurveReductionAlong (k0 K k Ω) s₁ u₁' rd₁' rp₁' →
    rp₁' P = C'.inf →
    s₂.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s₂ u₂ rd₂ rp₂ → C'.IsCurveReductionAlong (k0 K k Ω) s₂ u₂' rd₂' rp₂' →
    rp₂' P = C'.inf →
    Finsupp.mapDomain rp₁ X - Finsupp.mapDomain rp₂ X ∈ PadicSections.B.Prin Ω C.F

theorem divisorDifferenceReducesPrincipal_of_agree (hJ8 : J8) (hRa : PlaceDivisorFifthStatement) (hs0 : ExistsReductionToInfinity) (hge : ReductionsAgreeOnDivisors) :
    DivisorDifferenceReducesPrincipal := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK G _ _ ρ ρ' ε hG hρ hρ' hOd X hCor hGX
  have : IsAlgClosed Ω := hU.2.2.1
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  obtain ⟨s₀, u₀, rd₀, rp₀, u₀', rd₀', rp₀', hOv₀, hR₀, hR₀', hP₀, hk₀⟩ :=
    hs0 p K k Ω hp hU C hC C' hC' P hP
  obtain ⟨-, -, hJ3⟩ := hJ8 p K k Ω hp hU C hC s₀ u₀ rd₀ rp₀ hOv₀ hR₀
  have hpt : ∀ V, C.IsRationalPointOver (k0 K k Ω) (rp₀ V) := fun V => hJ3 _ V hCl hk₀
  refine ⟨Finsupp.mapDomain rp₀ X, ?_, ?_, ?_⟩
  · exact (AddMonoidHom.mem_ker).2 ((deg_mapDomain_places hC.1 rp₀ X).trans
      ((AddMonoidHom.mem_ker).1 hGX.2))
  · obtain ⟨G0, hG0, hG0p, -⟩ := hRa p K k Ω hp hU C hC (k0 K k Ω)
    refine (hG0 _).mp ?_
    rw [Finsupp.mapDomain, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun V _ => ?_
    rw [← Finsupp.smul_single_one]
    exact AddSubgroup.zsmul_mem _ (hG0p _ (hpt V)) _
  · intro s u rd rp u' rd' rp' hOv hR hR' hPinf
    obtain ⟨-, hJ2, -⟩ := hJ8 p K k Ω hp hU C hC s u rd rp hOv hR
    have hfix : Finsupp.mapDomain rp (Finsupp.mapDomain rp₀ X) = Finsupp.mapDomain rp₀ X := by
      rw [← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_congr fun V _ => hJ2 _ _ hOv hCl (hpt V)
    rw [Finsupp.mapDomain_sub, hfix]
    exact hge p K k Ω hp hU C hC C' hC' P hP X hGX.1 hGX.2 s u rd rp u' rd' rp' s₀ u₀ rd₀ rp₀
      u₀' rd₀' rp₀' hOv hR hR' hPinf hOv₀ hR₀ hR₀' hP₀

end PadicSections.G.Mv
