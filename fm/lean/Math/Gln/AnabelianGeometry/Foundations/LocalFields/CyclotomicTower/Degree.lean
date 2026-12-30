import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.UniformizerPowers
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.SectionDatumSenTheory

theorem G1_C_eq {l : ℕ} [Fact l.Prime] (N : ℕ) {z : ℂ_[l]} (hz : IsPrimitiveRoot z (l ^ (N + 1))) :
    PadicCyclotomicLayer l (N + 1) = ℚ_[l]⟮z⟯ := by
  have hpos : 0 < l ^ (N + 1) := pow_pos (Fact.out : l.Prime).pos _
  haveI : NeZero (l ^ (N + 1)) := ⟨hpos.ne'⟩
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.2 fun w hw => ?_
    obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one (show w ^ l ^ (N + 1) = 1 from hw)
    rw [← hi]; exact pow_mem (mem_adjoin_simple_self _ _) _
  · exact IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.2 hz.pow_eq_one)

theorem G1_C_int {l : ℕ} [Fact l.Prime] (N : ℕ) {z : ℂ_[l]} (hz : IsPrimitiveRoot z (l ^ (N + 1))) :
    IsIntegral ℚ_[l] z := by
  have hpos : 0 < l ^ (N + 1) := pow_pos (Fact.out : l.Prime).pos _
  exact IsIntegral.of_pow hpos (by rw [hz.pow_eq_one]; exact isIntegral_one)

theorem G1_C_le {l : ℕ} [Fact l.Prime] (N : ℕ) {z : ℂ_[l]} (hz : IsPrimitiveRoot z (l ^ (N + 1))) :
    Module.finrank ℚ_[l] ℚ_[l]⟮z⟯ ≤ l ^ N * (l - 1) := by
  have hl := (Fact.out : l.Prime)
  have hpos : 0 < l ^ (N + 1) := pow_pos hl.pos _
  rw [IntermediateField.adjoin.finrank (G1_C_int N hz)]
  have hroot : aeval z (cyclotomic (l ^ (N + 1)) ℚ_[l]) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hz.isRoot_cyclotomic hpos)
  have hd := natDegree_le_of_dvd (minpoly.dvd ℚ_[l] z hroot) (cyclotomic_ne_zero _ ℚ_[l])
  rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ hl] at hd
  exact hd

theorem cyclotomic_norm_values_and_finrank {l : ℕ} [Fact l.Prime] (N : ℕ) {z : ℂ_[l]} (hz : IsPrimitiveRoot z (l ^ (N + 1))) :
    (∀ a ∈ PadicCyclotomicLayer l (N + 1), a ≠ 0 → ∃ i : ℤ, ‖a‖ = ‖z - 1‖ ^ i) ∧
      Module.finrank ℚ_[l] (PadicCyclotomicLayer l (N + 1)) = l ^ N * (l - 1) := by
  have hl := (Fact.out : l.Prime)
  set φ := l ^ N * (l - 1) with hφdef
  have hφ : 0 < φ := Nat.mul_pos (pow_pos hl.pos _) (Nat.sub_pos_of_lt hl.one_lt)
  have hν : ‖z - 1‖ ^ φ = (l : ℝ)⁻¹ := G1_A_pow N hz
  rw [G1_C_eq N hz]
  haveI : FiniteDimensional ℚ_[l] ℚ_[l]⟮z⟯ := IntermediateField.adjoin.finiteDimensional (G1_C_int N hz)
  have hmem : ∀ i : ℕ, (z - 1) ^ i ∈ ℚ_[l]⟮z⟯ := fun i =>
    pow_mem (sub_mem (mem_adjoin_simple_self _ _) (one_mem _)) _
  let b : Fin φ → ℚ_[l]⟮z⟯ := fun i => ⟨(z - 1) ^ (i : ℕ), hmem _⟩
  have hli : LinearIndependent ℚ_[l] b :=
    LinearIndependent.of_comp (ℚ_[l]⟮z⟯).val.toLinearMap (linearIndependent_uniformizer_pow hφ hν)
  have hcard : Fintype.card (Fin φ) = Module.finrank ℚ_[l] ℚ_[l]⟮z⟯ :=
    le_antisymm (by simpa using hli.fintype_card_le_finrank) (by simpa using G1_C_le N hz)
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  refine ⟨fun a ha ha0 => ?_, by simpa using hcard.symm⟩
  have hx : (⟨a, ha⟩ : ℚ_[l]⟮z⟯) ∈ Submodule.span ℚ_[l] (Set.range b) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
  have hc' : ∑ i, algebraMap ℚ_[l] ℂ_[l] (c i) * (z - 1) ^ (i : ℕ) = a := by
    have := congrArg Subtype.val hc
    simpa [b, Algebra.smul_def] using this
  have hcne : c ≠ 0 := fun h0 => ha0 (by rw [← hc']; simp [h0])
  obtain ⟨e, he⟩ := G1_B_sum hφ hν c hcne
  exact ⟨e, by rw [← hc', he]⟩

end PadicSections.G.SectionDatumSenTheory
