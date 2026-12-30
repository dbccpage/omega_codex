import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumsVandermonde

open Filter
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeLeastCommonMultiple
open GeneralLinearForms.EisensteinSums

theorem lcm {X P : Type} (φ : X → P → ℂ) (c : P → ℂ) (t : Equiv.Perm X) (h : ∀ x, φ (t x) = c * φ x) (a : X →₀ ℂ) :
    Finsupp.linearCombination ℂ φ (Finsupp.mapDomain t a) = c * Finsupp.linearCombination ℂ φ a := by
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.comp, h, mul_smul_comm]

theorem main : St_in := by
  intro X P I φ ξ T g h hA hF v hv h0
  obtain ⟨hli, hT⟩ := hA
  have hinj : Function.Injective φ := hli.injective
  have hcomm : Commute (T h)⁻¹ (T g) := by
    apply Commute.inv_left
    ext x
    apply hinj
    simp only [Equiv.Perm.mul_apply, hT]
    rw [mul_left_comm]
  obtain ⟨a, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hv
  rw [← Finsupp.linearCombination_apply] at h0 ⊢
  have e : Finsupp.mapDomain (T g) a = Finsupp.mapDomain (T h) a := by
    apply hli
    rw [lcm φ _ _ (hT g), lcm φ _ _ (hT h)]
    rw [sub_mul] at h0
    exact sub_eq_zero.1 h0
  have inv1 : ∀ y, a (((T h)⁻¹ * T g) y) = a y := by
    intro y
    have := DFunLike.congr_fun e (T g y)
    rw [Finsupp.mapDomain_apply_of_injective (T g).injective] at this
    have e2 : T g y = T h (((T h)⁻¹ * T g) y) := by simp
    rw [e2, Finsupp.mapDomain_apply_of_injective (T h).injective] at this
    exact this.symm
  have invn : ∀ (n : ℕ) y, a ((((T h)⁻¹ * T g) ^ n) y) = a y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih => intro y; rw [pow_succ, Equiv.Perm.mul_apply, ih, inv1]
  have ha : a = 0 := by
    by_contra hne
    obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.2 hne
    have hy' : a y ≠ 0 := Finsupp.mem_support_iff.1 hy
    have hmaps : ∀ n : ℕ, (((T h)⁻¹ * T g) ^ n) y ∈ (a.support : Set X) := by
      intro n
      simp only [Finset.mem_coe, Finsupp.mem_support_iff, invn]
      exact hy'
    obtain ⟨m, n, hmn, hE⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmaps a.support.finite_toSet
    have hk : (((T h)⁻¹ * T g) ^ (n - m)) y = y := by
      apply (((T h)⁻¹ * T g) ^ m).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hmn.le]
      exact hE.symm
    rw [hcomm.mul_pow, Equiv.Perm.mul_apply, inv_pow, Equiv.Perm.inv_eq_iff_eq] at hk
    exact hF y (n - m) (Nat.sub_pos_of_lt hmn) hk
  rw [ha, map_zero]

end GeneralLinearForms.Proofs₂.SatakeLeastCommonMultiple
