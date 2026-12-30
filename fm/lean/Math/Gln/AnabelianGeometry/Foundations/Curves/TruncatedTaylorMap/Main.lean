import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TruncatedTaylorMap.AlgebraMap
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.RegularFunctions
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Statement
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem exists_taylorMap_genericValueRing (hGv : GenericValuesStatement) (hLD : PlaceDivisorFirstStatement) : TensorTaylorMap := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Q hQ τ hτ P hP sp₀ hsp M
  have : IsAlgClosed Ω := hU.2.2.1
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  set B := GenericValueAlgebra hGv hp hU hC Q P hP with hB
  obtain ⟨ψ', hψ'⟩ := exists_algHom_iSup_extending B (ValueAlgebraTaylorAlgHom hGv hp hU hC hc Q P hP τ hτ M)
    (fun s j hj => genericValueAlgebra_linearDisjoint hGv hLD hp hU hC Q P hP s j hj) Finset.univ
  have hgen : ∀ i (f : C.F), f ∈ (Q i).1 → f ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω) → C.vl (P i) f ∈ B i :=
    fun i f hfQ hfp => ⟨f, mem_functionsOver_base_of_pow_mem hp hU hC f hfp, hfQ, rfl⟩
  have hsup : ∀ i, ∀ a ∈ B i, a ∈ (⨆ i ∈ (Finset.univ : Finset (Fin C.g)), B i) :=
    fun i a ha => (le_biSup B (Finset.mem_univ i)) ha
  have hR : GenericValueRing C (k0 K k Ω) p Q P ≤ (⨆ i ∈ (Finset.univ : Finset (Fin C.g)), B i).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨i, f, hfQ, hfp, rfl⟩
    exact hsup i _ (hgen i f hfQ hfp)
  refine ⟨(ψ'.toRingHom).comp (Subring.inclusion hR), ?_, ?_⟩
  · intro i h
    have hτQ : τ i ∈ (Q i).1 := ((Q i).1.valuation_le_one_iff _).1 (hτ i).2.1.le
    have hxB : LocalParameterValues τ P i ∈ B i := ⟨τ i, (hτ i).1, hτQ, rfl⟩
    have e := hψ' i ⟨_, hxB⟩ (hsup i _ hxB) (Finset.mem_univ i)
    refine Eq.trans e ?_
    rw [valueAlgebraTaylorAlgHom_apply, valueAlgebraTaylorFun_eq hGv hp hU hC hc Q P hP τ hτ M i _ (τ i) (hτ i).1 hτQ rfl]
    exact truncatedTaylorHomInVariable_unif hc (hτ i).2 M C.g i hτQ
  · rintro ⟨r, hr⟩
    change ∃ q, ψ' ⟨r, hR hr⟩ = _ ∧ _
    induction hr using Subring.closure_induction with
    | mem z hz =>
      obtain ⟨i, f, hfQ, hfp, rfl⟩ := hz
      have hzB := hgen i f hfQ hfp
      have e := hψ' i ⟨_, hzB⟩ (hsup i _ hzB) (Finset.mem_univ i)
      obtain ⟨q, hq, hq0⟩ := truncatedTaylorHomInVariable_const hc (hτ i).2 M C.g i ⟨f, hfQ⟩
      refine ⟨q, Eq.trans e ?_, ?_⟩
      · rw [valueAlgebraTaylorAlgHom_apply, valueAlgebraTaylorFun_eq hGv hp hU hC hc Q P hP τ hτ M i _ f
          (mem_functionsOver_base_of_pow_mem hp hU hC f hfp) hfQ rfl, hq]
      · rw [hq0, ← (hc (Q i) (τ i) (hτ i).2).2.2.2 f hfQ]
        exact hsp.2 i f hfQ hfp
    | zero =>
      refine ⟨0, (map_zero ψ').trans (map_zero (Ideal.Quotient.mk _)).symm, ?_⟩
      rw [map_zero]
      exact ⟨sp₀.w.zero_mem, map_zero sp₀.ρ⟩
    | one =>
      refine ⟨1, (map_one ψ').trans (map_one (Ideal.Quotient.mk _)).symm, ?_⟩
      rw [map_one]
      exact ⟨sp₀.w.one_mem, map_one sp₀.ρ⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨q1, e1, h1, g1⟩ := ihx
      obtain ⟨q2, e2, h2, g2⟩ := ihy
      refine ⟨q1 + q2, (map_add ψ' ⟨x, hR hx⟩ ⟨y, hR hy⟩).trans (by rw [e1, e2, map_add]), ?_⟩
      rw [map_add]
      exact ⟨add_mem h1 h2, (map_add sp₀.ρ ⟨x, h1⟩ ⟨y, h2⟩).trans (by rw [g1, g2])⟩
    | neg x hx ihx =>
      obtain ⟨q1, e1, h1, g1⟩ := ihx
      refine ⟨-q1, (map_neg ψ' ⟨x, hR hx⟩).trans (by rw [e1, map_neg]), ?_⟩
      rw [map_neg]
      exact ⟨neg_mem h1, (map_neg sp₀.ρ ⟨x, h1⟩).trans (by rw [g1])⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨q1, e1, h1, g1⟩ := ihx
      obtain ⟨q2, e2, h2, g2⟩ := ihy
      refine ⟨q1 * q2, (map_mul ψ' ⟨x, hR hx⟩ ⟨y, hR hy⟩).trans (by rw [e1, e2, map_mul]), ?_⟩
      rw [map_mul]
      exact ⟨mul_mem h1 h2, (map_mul sp₀.ρ ⟨x, h1⟩ ⟨y, h2⟩).trans (by rw [g1, g2])⟩

end PadicSections.G
