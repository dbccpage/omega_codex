import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InfiniteFibre.IntegrallyClosed
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section FiD

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem InfiniteFibreUnitAlmostEverywhere.ua (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {P : C.CurvePlace₂} (hP : C.IsGenericPointOver L P) {a : Ω}
    (halg : IsAlgebraic (C.ptF L P) a) : ∃ bad : Set C.CurvePlace₂, bad.Finite ∧
      ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
        s.IsSpecializationOver L → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → rp P ∉ bad → a ∈ s.w := by
  have hk : k0 K k Ω ≤ L := PadicSections.G.ThetaMultiplierRationality.k0_le hU L hL
  let M := C.ptF L P
  have hint : IsIntegral M a := halg.isIntegral
  let q := minpoly M a
  have hGv := ((genericValuesStatement_holds p K k Ω hp hU C hC L).2 P)
  have hex : ∀ i : ℕ, ∃ f : C.F, f ∈ C.FunctionSubfieldOver L ∧ C.vl P f = ((q.coeff i : M) : Ω) := fun i =>
    ((hGv.2.1 hP _ (q.coeff i).2).1).exists
  choose F hFL hFv using hex
  refine ⟨⋃ i ∈ Finset.range (q.natDegree + 1), {W : C.CurvePlace₂ | F i ∉ W.1}, ?_, ?_⟩
  · exact (Finset.range (q.natDegree + 1)).finite_toSet.biUnion fun i _ =>
      ClosedFieldValuationLemmas.poles hU hC (F i)
  intro s u rd rp hsL hRj hbad
  have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  have hJ := (PadicSections.G.JacobianConstruction.j8L p K k Ω hp hU C hC s u rd rp hsk hRj).2.2 L hL hsL
  refine ClosedFieldValuationLemmas.mem_valuationSubring_of_monic_root₆ s.w (minpoly.monic hint) (minpoly.aeval M a) fun i => ?_
  by_cases hi : i ≤ q.natDegree
  · have hmem : F i ∈ (rp P).1 := by
      by_contra hn
      apply hbad
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨i, Nat.lt_succ_of_le hi, hn⟩
    have := ((hJ (F i) (hFL i) P).1.mp hmem).2
    rw [hFv i] at this
    exact this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
    exact s.w.zero_mem

theorem InfiniteFibreUnitAlmostEverywhere.uaU (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {P : C.CurvePlace₂} (hP : C.IsGenericPointOver L P) {a : Ω}
    (halg : IsAlgebraic (C.ptF L P) a) : ∃ bad : Set C.CurvePlace₂, bad.Finite ∧
      ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
        s.IsSpecializationOver L → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → rp P ∉ bad → a ∈ s.w ∧ a⁻¹ ∈ s.w := by
  obtain ⟨b₁, hb₁, h₁⟩ := InfiniteFibreUnitAlmostEverywhere.ua hp hU hC hL hP halg
  obtain ⟨b₂, hb₂, h₂⟩ := InfiniteFibreUnitAlmostEverywhere.ua hp hU hC hL hP halg.inv
  refine ⟨b₁ ∪ b₂, hb₁.union hb₂, fun s u rd rp hsL hRj hbad => ?_⟩
  rw [Set.mem_union, not_or] at hbad
  exact ⟨h₁ s u rd rp hsL hRj hbad.1, h₂ s u rd rp hsL hRj hbad.2⟩

end FiD

end PadicSections.G.Mv
