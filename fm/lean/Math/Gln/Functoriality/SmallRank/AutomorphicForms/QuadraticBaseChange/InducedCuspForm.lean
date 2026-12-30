import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

variable [Fact AutomorphicRepresentationsGL.CharCusp] {k k' : Fld} [NumberField k] [NumberField k']

theorem hecke_unit {τ : Hecke k'} (h : UH τ) : τ.cusp.Unitary := Hecke.unitary_of _ (h _)

theorem sigma_ex (hAI : AI2) (hP1 : P1) (hWO : WeakLiftFormalProperties) {s σ η} (C : CycExt k k' 2 s σ η) (tc : IsTotallyComplex k')
    {τ : Hecke k'} (hτ : UH τ) (hσ : cf (τ.cusp.cj σ) one_pos ≠ cf τ.cusp one_pos) :
    ∃ Sg : Cusp k (Fin 2), Sg.Unitary ∧ IsWeakAutomorphicInduction C.le {cf τ.cusp one_pos} {cf Sg two_pos} ∧
      ExactInductionAtSplit C.le {cf τ.cusp one_pos} {cf Sg two_pos} := by
  have hb : AutomorphicTensorProduct.Unit {cf τ.cusp one_pos} := unitary_singleton_cusp₂ one_pos (hecke_unit hτ)
  obtain ⟨A, hAu, hAW, hAX⟩ := hAI k k' s σ η C tc (cf τ.cusp one_pos) rfl (hecke_unit hτ)
  have hip := ((hP1 k k' 2 s σ η C Nat.prime_two A A {cf τ.cusp one_pos} {cf τ.cusp one_pos} hAu hAu hb hb).2.2 hAW).2 hAW
  have hr : rank A = 2 := by
    rw [((hWO k k' C.le A A {cf τ.cusp one_pos} {cf τ.cusp one_pos}).1 hAW).2.1, relfinrank_cyc C Nat.prime_two]; simp [rank]
  have hle : ipI {cf τ.cusp one_pos} (orb σ 2 {cf τ.cusp one_pos}) ≤ 1 := by
    simp only [ipI, orb, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cjI, Multiset.map_singleton,
      Multiset.sum_singleton, Multiset.count_add, Multiset.count_singleton, pow_one]
    rw [if_neg (Ne.symm hσ)]
    split_ifs <;> simp
  obtain ⟨Sg, rfl⟩ := eq_singleton_of_inner_le_one (hip ▸ hle) hr
  exact ⟨Sg, hAu _ (Multiset.mem_singleton_self _), hAW, hAX⟩
end BaseChangeAndInduction.QuadraticBaseChangeDatum
