import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.Degree
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.SectionDatumSenTheory

theorem G1_D_root {l : ℕ} [Fact l.Prime] (N : ℕ) {y : ℂ_[l]} (hy : IsPrimitiveRoot y (l ^ (N + 1))) :
    aeval y (cyclotomic (l ^ (N + 1)) ℚ_[l]) = 0 := by
  have hpos : 0 < l ^ (N + 1) := pow_pos (Fact.out : l.Prime).pos _
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact hy.isRoot_cyclotomic hpos

theorem G1_D_minpoly {l : ℕ} [Fact l.Prime] (N : ℕ) {z : ℂ_[l]} (hz : IsPrimitiveRoot z (l ^ (N + 1))) :
    minpoly ℚ_[l] z = cyclotomic (l ^ (N + 1)) ℚ_[l] := by
  have hl := (Fact.out : l.Prime)
  have hint := G1_C_int N hz
  have hfr := (cyclotomic_norm_values_and_finrank N hz).2
  rw [G1_C_eq N hz, IntermediateField.adjoin.finrank hint] at hfr
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (cyclotomic.monic _ _)
    (minpoly.dvd ℚ_[l] z (G1_D_root N hz)) ?_).symm
  rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ hl, hfr]

theorem exists_algHom_rootOfUnity_eq_pow {l : ℕ} [Fact l.Prime] (N a : ℕ) (ha : a.Coprime l) :
    ∃ f : PadicCyclotomicLayer l (N + 1) →ₐ[ℚ_[l]] ℂ_[l], ∀ (w : ℂ_[l]) (hw : w ∈ PadicCyclotomicLayer l (N + 1)),
      w ^ l ^ (N + 1) = 1 → f ⟨w, hw⟩ = w ^ a := by
  have hl := (Fact.out : l.Prime)
  have hpos : 0 < l ^ (N + 1) := pow_pos hl.pos _
  haveI : NeZero (l ^ (N + 1)) := ⟨hpos.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[l] (l ^ (N + 1))
  have hint := G1_C_int N hz
  have hy : IsPrimitiveRoot (z ^ a) (l ^ (N + 1)) := hz.pow_of_coprime a (Nat.Coprime.pow_right _ ha)
  have hmem : z ^ a ∈ (minpoly ℚ_[l] z).aroots ℂ_[l] := by
    rw [mem_aroots, G1_D_minpoly N hz]
    exact ⟨cyclotomic_ne_zero _ _, G1_D_root N hy⟩
  let f' := (algHomAdjoinIntegralEquiv ℚ_[l] hint).symm ⟨z ^ a, hmem⟩
  have hgen : f' (AdjoinSimple.gen ℚ_[l] z) = z ^ a :=
    algHomAdjoinIntegralEquiv_symm_apply_gen ℚ_[l] hint _
  have heq := G1_C_eq N hz
  refine ⟨f'.comp (equivOfEq heq).toAlgHom, fun w hw hw1 => ?_⟩
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one hw1
  have hx : (equivOfEq heq).toAlgHom ⟨w, hw⟩ = (AdjoinSimple.gen ℚ_[l] z) ^ i := by
    apply Subtype.ext; simp [hi]
  rw [AlgHom.comp_apply, hx, map_pow, hgen, ← hi, ← pow_mul, ← pow_mul, mul_comm]

end PadicSections.G.SectionDatumSenTheory
