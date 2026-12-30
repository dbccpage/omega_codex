import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.MittagLeffler

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem exists_spanning_family_riemannRochSpace {C : Cv K Ω} (hC : C.IsCurveModel) (L : IntermediateField K Ω) (A : C.Dv)
    (hO : C.IsSpannedOverSubfield L (B.LSp A)) : ∃ (n : ℕ) (s : Fin n → C.F), (∀ i, s i ∈ B.LSp A ∧ s i ∈ C.FunctionSubfieldOver L) ∧
      ∀ W : Submodule Ω C.F, (∀ i, s i ∈ W) → B.LSp A ≤ W := by
  have hfin : FiniteDimensional Ω (B.LSp A) := (hC.2.1.1 A).1
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 hfin)
  have hgS : ∀ j, ∃ (m : ℕ) (a : Fin m → Ω) (b : Fin m → ((B.LSp A : Set C.F) ∩ C.FunctionSubfieldOver L : Set C.F)),
      ∑ i, a i • (b i : C.F) = g j := by
    intro j
    have : g j ∈ Submodule.span Ω ((B.LSp A : Set C.F) ∩ C.FunctionSubfieldOver L) := by
      rw [← hO, ← hg]; exact Submodule.subset_span ⟨j, rfl⟩
    exact (Submodule.mem_span_set').1 this
  choose m a b hab using hgS
  let e := Fintype.equivFin (Σ j, Fin (m j))
  let s' : (Σ j, Fin (m j)) → C.F := fun q => (b q.1 q.2 : C.F)
  refine ⟨Fintype.card (Σ j, Fin (m j)), fun i => s' (e.symm i),
    fun i => ⟨(b _ _).2.1, (b _ _).2.2⟩, fun W hW => ?_⟩
  rw [← hg, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [← hab j]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  have := hW (e ⟨j, i⟩)
  change s' (e.symm (e ⟨j, i⟩)) ∈ W at this
  rw [Equiv.symm_apply_apply] at this
  exact this

def PolesBoundedOffInfinity (C : Cv K Ω) (X : C.Dv) : Submodule Ω C.F where
  carrier := {f | ∀ V : C.CurvePlace₂, V ≠ C.inf → ∀ t : C.F, B.IsUnif V t →
    V.1.valuation f ≤ V.1.valuation t ^ (-(X V))}
  zero_mem' := by intro V _ t _; simp
  add_mem' := by
    intro a b ha hb V hV t ht
    exact (V.1.valuation.map_add a b).trans (max_le (ha V hV t ht) (hb V hV t ht))
  smul_mem' := by
    intro c f hf V hV t ht
    simp only [Algebra.smul_def, map_mul]
    have hc : V.1.valuation (algebraMap Ω C.F c) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (hf V hV t ht)

theorem ovr_polesBoundedOffInfinity {C : Cv K Ω} (hF : B.IsFunField Ω C.F) (L : IntermediateField K Ω)
    (X : C.Dv) (hX : X ∈ RationallySpannedDivisors C L) : C.IsSpannedOverSubfield L (PolesBoundedOffInfinity C X) := by
  apply le_antisymm
  · intro f hf
    by_cases hf0 : f = 0
    · rw [hf0]; exact Submodule.zero_mem _
    obtain ⟨E, hE⟩ := PadicSections.H.exists_divisor_of_ne_zero Ω C.F hF f hf0
    set M : ℤ := (((E C.inf).natAbs + (X C.inf).natAbs : ℕ) : ℤ)
    have hM : f ∈ B.LSp (X + C.nInf M) := by
      refine PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 (fun V t ht => ?_)
      by_cases hV : V = C.inf
      · subst hV
        rw [hE _ t ht]
        refine (PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht _ _).2 ?_
        have e : C.nInf M C.inf = M := by simp [Cv.nInf]
        rw [Finsupp.add_apply, e]
        omega
      · have e : C.nInf M V = 0 := by simp [Cv.nInf, Ne.symm hV]
        rw [Finsupp.add_apply, e, add_zero]
        exact hf V hV t ht
    rw [hX M] at hM
    refine Submodule.span_mono ?_ hM
    rintro y ⟨h1, h2⟩
    refine ⟨fun V hV t ht => ?_, h2⟩
    have := PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 h1 V t ht
    have e : C.nInf M V = 0 := by simp [Cv.nInf, Ne.symm hV]
    rwa [Finsupp.add_apply, e, add_zero] at this
  · rw [Submodule.span_le]
    exact Set.inter_subset_left

end PadicSections.G.Mv
