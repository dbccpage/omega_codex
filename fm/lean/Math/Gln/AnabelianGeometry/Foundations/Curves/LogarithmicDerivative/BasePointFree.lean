import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Statement
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.CanonicalDegree
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.Main
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem valuation_eq_zpow_of_mem_lSp_of_not_mem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    (hF : B.IsFunField Ω C.F) {D : C.Dv} {V : C.CurvePlace₂} {v : C.F} (hv : v ∈ B.LSp D)
    (hv' : v ∉ B.LSp (D - C.pnt V)) {t : C.F} (ht : B.IsUnif V t) :
    v ≠ 0 ∧ V.1.valuation v = V.1.valuation t ^ (-(D V)) := by
  have hL : B.InL D v := PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hv
  have hv0 : v ≠ 0 := by rintro rfl; exact hv' (Submodule.zero_mem _)
  obtain ⟨E, hE⟩ := PadicSections.H.exists_divisor_of_ne_zero Ω C.F hF v hv0
  have hL' : ¬ B.InL (D - C.pnt V) v := fun h => hv' (PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 h)
  unfold B.InL at hL'
  push Not at hL'
  obtain ⟨V', t', ht', hlt⟩ := hL'
  have a1 : -(D V) ≤ E V := by
    have := hL V t ht
    rw [hE V t ht] at this
    exact (PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht _ _).1 this
  by_cases hVV : V' = V
  · subst hVV
    rw [Finsupp.sub_apply, PadicSections.G.Mv.SubspaceAvoidance.pointDivisor_apply, if_pos rfl, hE V' t' ht'] at hlt
    have a2 : ¬ (-(D V' - 1) ≤ E V') := fun h =>
      absurd hlt (not_lt.2 ((PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht' _ _).2 h))
    refine ⟨hv0, ?_⟩
    rw [hE V' t ht]
    congr 1
    omega
  · exfalso
    rw [Finsupp.sub_apply, PadicSections.G.Mv.SubspaceAvoidance.pointDivisor_apply, if_neg (Ne.symm hVV), sub_zero] at hlt
    exact absurd (hL V' t' ht') (not_le.2 hlt)

theorem exists_mem_lSp_not_mem_lSp_sub_pnt {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (L : IntermediateField K Ω) (A : C.Dv)
    (hA : 2 * (C.g : ℤ) ≤ B.HDiv.deg A) (hO : C.IsSpannedOverSubfield L (B.LSp A)) (V : C.CurvePlace₂) :
    ∃ f ∈ C.FunctionSubfieldOver L, f ∈ B.LSp A ∧ f ∉ B.LSp (A - C.pnt V) := by
  obtain ⟨Δ⟩ := derivationStatement_holds p K k Ω hp hU C hC
  obtain ⟨hRR, hK⟩ := riemannRoch_and_deg_canonical hU hC Δ
  by_contra hc
  push Not at hc
  have hle : B.LSp A ≤ B.LSp (A - C.pnt V) := by
    rw [hO, Submodule.span_le]
    rintro x ⟨h1, h2⟩
    exact hc x h2 h1
  have := (hC.2.1.1 (A - C.pnt V)).1
  have hℓ : C.ℓ A ≤ C.ℓ (A - C.pnt V) := Submodule.finrank_mono hle
  have hd1 := PadicSections.G.Mv.PointDivisorDegreeEll.deg_pointDivisor hU hC V
  have z1 : C.ℓ (Δ.K₀ - A) = 0 :=
    PadicSections.G.Mv.PointDivisorDegreeEll.ell_zero_of_neg hC (by rw [PadicSections.G.Mv.PointDivisorDegreeEll.deg_sub]; omega)
  have z2 : C.ℓ (Δ.K₀ - (A - C.pnt V)) = 0 :=
    PadicSections.G.Mv.PointDivisorDegreeEll.ell_zero_of_neg hC
      (by rw [PadicSections.G.Mv.PointDivisorDegreeEll.deg_sub, PadicSections.G.Mv.PointDivisorDegreeEll.deg_sub]; omega)
  have r1 := hRR A
  have r2 := hRR (A - C.pnt V)
  rw [PadicSections.G.Mv.PointDivisorDegreeEll.deg_sub, hd1, z2] at r2
  rw [z1] at r1
  push_cast at r1 r2
  omega

end PadicSections.G.Mv
