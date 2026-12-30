import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.EffectiveDivisorUnique

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem degree_pointSumDivisor_eq_genus {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Q : Fin C.g → C.CurvePlace₂) : B.degHom Ω C.F (C.PlaceSumDivisor₂ Q) = C.g := by
  have hdp : ∀ V : C.CurvePlace₂, B.degHom Ω C.F (Finsupp.single V 1) = 1 :=
    fun V => PadicSections.G.Mv.PointDivisorDegreeEll.deg_pointDivisor hU hC V
  simp only [Cv.PlaceSumDivisor₂, map_sum, hdp]
  simp

theorem jacobianSpecializationKillsParameters_of_premises (hJR : CurveWithFormFifthStatement) (hJ8 : J8) (hJ8L : J8L) (hCr : PlaceDivisorNinthStatement) (hSp0 : RingHomExtendsToSpecialization) (hPp : MultiplicationByIntegerProperty)
    (hGv : GenericValuesStatement) : JacobianSpecializationKillsParameters := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC hJ Q hQ τ hτ P hP l hl σ T hST z hz sp₀ hsp₀ sp' hOv hRw
    hker hy i0
  obtain ⟨u, rd, rp, c, hRj, hspec, hG⟩ := exists_one_add_sum_coeffs_vanish_at_specialization hJR hJ8 hGv hp hU hC Q hQ τ hτ P hP l hl σ T
    hST z hz sp₀ hsp₀ sp' hOv hRw hker hy
  set Q' : Fin C.g → C.CurvePlace₂ := fun j => rp (P j) with hQ'def
  obtain ⟨s', u', rd', rp', hOv', hRj', hrpQ', hrpQ⟩ :=
    exists_second_specialization hJR hJ8 hSp0 hp hU hC Q hQ P sp₀ hsp₀ sp' hOv hRw hker rp hspec
  set h : C.F := 1 + ∑ m, ((-c m) ^ p) • l m with hhdef
  have hτQ : ∀ i, τ i ∈ (Q i).1 := fun i => ((Q i).1.valuation_le_one_iff _).1 (hτ i).2.1.le
  have hτp : ∀ i, τ i ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun i => (C.FunctionSubfieldOver (k0 K k Ω)).pow_mem (hτ i).1 p
  have hτQ' : ∀ j, τ j ∈ (Q' j).1 := fun j => (hspec j _ (hτQ j) (hτp j)).1
  have h1L : (1 : C.F) ∈ B.LSp (p • C.PlaceSumDivisor₂ Q) := by
    rw [mem_riemannRochSpace_iff₂]
    intro V t ht
    rw [map_one, ← zpow_zero (V.1.valuation t)]
    refine (valuation_unif_zpow_le_iff₄ ht _ _).2 ?_
    have := sumOfPoints_nonneg C Q V
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    nlinarith
  have hhL : h ∈ B.LSp (p • C.PlaceSumDivisor₂ Q) :=
    Submodule.add_mem _ h1L (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hl.1 m).2)
  have hbd := mem_riemannRochSpace_prime_smul_sub hCr hp hU hC Q hQ τ hτ Q' s' u' rd' rp' hOv' hRj' hrpQ' hrpQ h hhL
    hτQ' hG
  have hh0 : h ≠ 0 := by
    intro h0
    have := (riemannRochSpanningFamily_independent hp hU hC Q l hl 1 (fun m => (-c m) ^ p) (by rw [map_one]; exact h0)).1
    exact one_ne_zero this
  have hQ'inj : Function.Injective Q' := fun a b hab => hQ.1 (by
    rw [← hrpQ' a, ← hrpQ' b]; exact congrArg rp' hab)
  have hdeg : B.HDiv.deg (p • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ Q')) = 0 := by
    change B.degHom Ω C.F (p • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ Q')) = 0
    rw [map_nsmul, map_sub, degree_pointSumDivisor_eq_genus hU hC Q, degree_pointSumDivisor_eq_genus hU hC Q', sub_self, smul_zero]
  have hdiv := isDivOf_neg_of_deg_eq_zero hU hC _ hdeg h hbd hh0
  set X : C.Dv := C.PlaceSumDivisor₂ Q' - C.PlaceSumDivisor₂ Q with hXdef
  have hpX : p • X ∈ B.Prin Ω C.F := by
    refine ⟨h, hh0, ?_⟩
    have e : p • X = -(p • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ Q')) := by rw [hXdef, ← smul_neg, neg_sub]
    rw [e]; exact hdiv
  have hX0 : X ∈ B.DegreeZeroDivisors Ω C.F := by
    change B.degHom Ω C.F X = 0
    rw [hXdef, map_sub, degree_pointSumDivisor_eq_genus hU hC Q, degree_pointSumDivisor_eq_genus hU hC Q', sub_self]
  have hmd : Finsupp.mapDomain rp' X = 0 := by
    rw [hXdef, Finsupp.mapDomain_sub, mapDomain_sumOfPoints, mapDomain_sumOfPoints]
    have e1 : rp' ∘ Q' = Q := funext hrpQ'
    have e2 : rp' ∘ Q = Q := funext hrpQ
    rw [e1, e2, sub_self]
  have hXp := mem_principal_of_pTorsion_of_specializes_zero hJ8 hJ8L hPp hp hU hC hJ s' u' rd' rp' hOv' hRj' X hX0 hpX hmd
  have hEq := effective_eq_of_dim_eq_one_of_principal hU hC (C.PlaceSumDivisor₂ Q) (C.PlaceSumDivisor₂ Q') (sumOfPoints_nonneg C Q)
    (sumOfPoints_nonneg C Q') hQ.2.2 hXp
  have hQ'i0 : Q' i0 = Q i0 := by
    have h1 : C.PlaceSumDivisor₂ Q (Q' i0) = 1 := by
      rw [← hEq, sumOfPoints_apply_of_injective C Q' hQ'inj]; simp
    rw [sumOfPoints_apply_of_injective C Q hQ.1] at h1
    split_ifs at h1 with hk
    · obtain ⟨k', hk'⟩ := hk
      have h2 : rp' (Q' i0) = rp' (Q k') := by rw [hk']
      rw [hrpQ', hrpQ] at h2
      rw [← hk', h2]
    · exact absurd h1 zero_ne_one
  have hto := (hspec i0 (τ i0) (hτQ i0) (hτp i0)).2
  have hv0 : C.vl (rp (P i0)) (τ i0) = 0 := by
    change C.vl (Q' i0) (τ i0) = 0
    rw [hQ'i0]; exact value_eq_zero_of_valuation_lt_one₂ (Q i0) (τ i0) (hτ i0).2.1
  rw [hv0] at hto
  exact hto

end PadicSections.G
