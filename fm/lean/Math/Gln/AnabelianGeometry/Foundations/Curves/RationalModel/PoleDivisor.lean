import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Uniformizers

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open PadicSections.G.SpanGeneration PadicSections.G.SecondOrderCongruence

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

def PoleDivisor₂ (D : C.Dv) : C.Dv := D.mapRange (fun n => max (-n) 0) (by simp)

theorem poleDivisor₂_nonneg (D : C.Dv) : 0 ≤ PoleDivisor₂ C D :=
  Finsupp.le_def.2 fun U => by simp [PoleDivisor₂]

theorem poleDivisor₂_apply (D : C.Dv) (U : C.CurvePlace₂) : PoleDivisor₂ C D U = max (-(D U)) 0 := by
  simp [PoleDivisor₂]

theorem mul_mem_riemannRochSpace_nInf_of_sub_poleDivisor {h c₀ : C.F} {D : C.Dv} (hD : B.IsDivOf Ω C.F h D) (N : ℤ)
    (hc : c₀ ∈ B.LSp (C.nInf N - PoleDivisor₂ C D)) : h * c₀ ∈ B.LSp (C.nInf N) := by
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃] at hc ⊢
  intro U t ht
  have h1 := hc U t ht
  rw [map_mul, hD U t ht]
  calc U.1.valuation t ^ D U * U.1.valuation c₀
      ≤ U.1.valuation t ^ D U * U.1.valuation t ^ (-((C.nInf N - PoleDivisor₂ C D) U)) := by
        gcongr
    _ = U.1.valuation t ^ (D U + -((C.nInf N - PoleDivisor₂ C D) U)) :=
        (zpow_add₀ (B.Voc_unif_ne_zero U ht) _ _).symm
    _ ≤ U.1.valuation t ^ (-(C.nInf N U)) := by
        apply (PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht).2
        rw [Finsupp.coe_sub, Pi.sub_apply, poleDivisor₂_apply]
        have := le_max_left (-(D U)) 0
        generalize max (-(D U)) 0 = m at *
        omega

theorem mul_mem_span_inter_valuationRing {N : ℤ}
    (hsp : B.LSp (C.nInf N) = Submodule.span Ω ((B.LSp (C.nInf N) : Set C.F) ∩ C.F₀))
    (V : C.CurvePlace₂) {u : C.F} (hu0 : u ∈ C.F₀) (hu : ∀ g ∈ B.LSp (C.nInf N), u * g ∈ V.1)
    {x : C.F} (hx : x ∈ B.LSp (C.nInf N)) :
    u * x ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)) := by
  rw [hsp] at hx
  induction hx using Submodule.span_induction with
  | mem g hg => exact Submodule.subset_span ⟨mul_mem hu0 hg.2, hu g hg.1⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

theorem exists_mul_eq_mem_span_regular_placeValue_eq_one [IsAlgClosed Ω] (hF : B.IsFunField Ω C.F) {N : ℤ}
    (hsp : B.LSp (C.nInf N) = Submodule.span Ω ((B.LSp (C.nInf N) : Set C.F) ∩ C.F₀))
    (V : C.CurvePlace₂) {u c₀ h : C.F} (hu0 : u ∈ C.F₀) (hu : ∀ g ∈ B.LSp (C.nInf N), u * g ∈ V.1)
    (hc : c₀ ∈ B.LSp (C.nInf N)) (hhc : h * c₀ ∈ B.LSp (C.nInf N))
    (hv : V.1.valuation (u * c₀) = 1) : ∃ b c : C.F,
      b ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)) ∧
      c ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)) ∧ C.vl V c = 1 ∧ h * c = b := by
  have hmem : u * c₀ ∈ V.1 := hu c₀ hc
  have ha : C.vl V (u * c₀) ≠ 0 := by
    intro h0
    have := C.valuation_sub_placeValue_lt_one_of_mem hF ‹_› V hmem
    rw [h0, map_zero, sub_zero, hv] at this
    exact lt_irrefl _ this
  refine ⟨u * ((C.vl V (u * c₀))⁻¹ • (h * c₀)), u * ((C.vl V (u * c₀))⁻¹ • c₀),
    mul_mem_span_inter_valuationRing C hsp V hu0 hu (Submodule.smul_mem _ _ hhc),
    mul_mem_span_inter_valuationRing C hsp V hu0 hu (Submodule.smul_mem _ _ hc), ?_, ?_⟩
  · rw [mul_smul_comm, Algebra.smul_def, C.placeValue_mul₃ hF ‹_› V (V.2.1 _) hmem,
      C.placeValue_algebraMap₂ hF ‹_› V]
    exact inv_mul_cancel₀ ha
  · simp only [Algebra.smul_def]; ring

end PadicSections.G.ThetaVarieties
