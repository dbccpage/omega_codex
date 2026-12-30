import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas

private theorem SubmoduleSaturationExponent.sat {M : Type} [AddCommGroup M] [Module.Finite ℤ M] (S : Submodule ℤ M) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (n : ℤ) (q : M), n ≠ 0 → n • q ∈ S → d • q ∈ S := by
  obtain ⟨d, hd, hd0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (R := ℤ) (M := Submodule.torsion ℤ (M ⧸ S)) Submodule.torsion_isTorsion
  refine ⟨d, nonZeroDivisors.ne_zero hd0, fun n q hn hq => ?_⟩
  have ht : S.mkQ q ∈ Submodule.torsion ℤ (M ⧸ S) := by
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
    show n • S.mkQ q = 0
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero S).2 hq
  have h1 : d • S.mkQ q = 0 :=
    congrArg Subtype.val (Submodule.mem_annihilator.1 hd ⟨_, ht⟩ trivial)
  rw [← map_smul] at h1
  exact (Submodule.Quotient.mk_eq_zero S).1 h1

theorem pos_proof : VariationPositivity := by
  intro κ ε _ _ γ c w B ψ hw hB hψ
  let v : (κ → ℤ) →ₗ[ℤ] (κ → ℤ) := ∑ e, (w e • c e).smulRight (γ e)
  have hv : ∀ p, v p = ∑ e, (w e * c e p) • γ e := fun p => by
    simp [v, LinearMap.sum_apply]
  have hker : ∀ p, v p = 0 → ψ p = 0 := by
    intro p hp
    have h0 : ∑ e, w e * (c e p * c e p) = 0 := by
      have h1 : B p (v p) = 0 := by rw [hp, map_zero]
      rw [hv, map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, hB, smul_eq_mul, mul_assoc]
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun e _ => mul_nonneg (hw e).le (mul_self_nonneg _))] at h0
    refine hψ p fun e => ?_
    exact mul_self_eq_zero.1 ((mul_eq_zero.1 (h0 e (Finset.mem_univ e))).resolve_left (hw e).ne')
  obtain ⟨d, hd, hs⟩ := SubmoduleSaturationExponent.sat (LinearMap.range v)
  have hpos : 0 < 2 * (d * d) := mul_pos two_pos (mul_self_pos.2 hd)
  refine ⟨2 * (d * d), hpos, fun p hp => ?_⟩
  choose q hq using hp
  have hpq : v p = (2 * (d * d)) • q := by
    funext k
    rw [hv, Finset.sum_apply]
    exact hq k
  obtain ⟨p', hp'⟩ := hs _ q hpos.ne' ⟨p, hpq⟩
  have h2 := hker (p - (2 * d) • p') (by
    rw [map_sub, map_smul, hp', hpq, smul_smul, mul_assoc, sub_self])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
  exact ⟨d * ψ p', by rw [h2, mul_assoc]⟩

end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
