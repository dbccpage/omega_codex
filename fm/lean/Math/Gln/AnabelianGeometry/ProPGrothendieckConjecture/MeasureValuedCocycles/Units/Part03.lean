import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles

private theorem h3_k {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] (N : Module.End ℤ M) (n : ℕ) (hn : 0 < n) :
    ∃ R : (Fin (Module.finrank ℤ (LinearMap.range N)) → Fin n) → M, ∀ m, ∃ ρ m', N m = N (R ρ) + (n : ℤ) • N m' := by
  let b := Module.finBasis ℤ (LinearMap.range N)
  choose x hx using fun i => (b i).2
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨fun ρ => ∑ i, ((ρ i : ℕ) : ℤ) • x i, fun m => ?_⟩
  let c := b.repr ⟨N m, m, rfl⟩
  have h1 : N m = ∑ i, c i • N (x i) := by
    have := congrArg Subtype.val (b.sum_repr ⟨N m, m, rfl⟩)
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at this
    simp only [hx]
    exact this.symm
  refine ⟨fun i => ⟨(c i % n).toNat, ?_⟩, ∑ i, (c i / n) • x i, ?_⟩
  · have := Int.emod_lt_of_pos (c i) hn'
    have := Int.emod_nonneg (c i) hn'.ne'
    omega
  · rw [h1, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_smul, ← add_smul]
    congr 1
    simp only [Int.toNat_of_nonneg (Int.emod_nonneg (c i) hn'.ne')]
    exact (Int.emod_add_mul_ediv _ _).symm

theorem thH3 : H3 := by
  intro M _ _ _ σ n r T hn hσ hr hT
  have e1 : (∑ i ∈ Finset.range n, σ ^ i) * (σ - 1) = 0 := by rw [geom_sum_mul, hσ, sub_self]
  have e2 : (σ - 1) * (∑ i ∈ Finset.range n, σ ^ i) = 0 := by rw [mul_geom_sum, hσ, sub_self]
  have e3 : ∀ m, σ m = m → (∑ i ∈ Finset.range n, σ ^ i) m = (n : ℤ) • m := by
    intro m hm
    have : ∀ i, (σ ^ i) m = m := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ, Module.End.mul_apply, hm, ih]
    simp [LinearMap.sum_apply, this]
  set N := ∑ i ∈ Finset.range n, σ ^ i with hN
  clear_value N
  have f1 : ∀ m, N (σ m) = N m := fun m => by
    have := LinearMap.congr_fun e1 m
    simpa [sub_eq_zero] using this
  have f2 : ∀ m, σ (N m) = N m := fun m => by
    have := LinearMap.congr_fun e2 m
    simpa [sub_eq_zero] using this
  have f3 : ∀ m, N (N m) = (n : ℤ) • N m := fun m => e3 _ (f2 m)
  set θ := σ - 1 + N with hθ
  have f4 : ∀ m, θ m = σ m - m + N m := fun m => rfl
  by_cases hd : LinearMap.det θ = 0
  · simp [hd]
  have hi : Function.Injective θ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra h
    exact hd (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h)
  have hc := Submodule.natAbs_det_equiv (LinearMap.range θ) (LinearEquiv.ofInjective θ hi)
  have hc' : (LinearMap.det θ).natAbs = Nat.card (M ⧸ LinearMap.range θ) := by
    rw [← hc]; rfl
  obtain ⟨R, hR⟩ := h3_k N n hn
  have hs : Function.Surjective fun z : T × (Fin (Module.finrank ℤ (LinearMap.range N)) → Fin n) × (Fin (Module.finrank ℤ (LinearMap.range N)) → Fin n) =>
      (Submodule.Quotient.mk (R z.2.1 + z.1.1 + (σ (R z.2.2) - R z.2.2)) : M ⧸ LinearMap.range θ) := by
    intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨ρ, m', h1⟩ := hR m
    obtain ⟨t, ht, e, he⟩ := hT (m - R ρ - θ m') (by simp [f4, f1, f3, h1])
    obtain ⟨ρ', e', h2⟩ := hR e
    refine ⟨(⟨t, ht⟩, ρ, ρ'), (Submodule.Quotient.eq _).2 ⟨-(m' + (e - R ρ' - N e')), ?_⟩⟩
    have h3 : θ (e - R ρ' - N e') = σ e - e - (σ (R ρ') - R ρ') := by
      simp only [f4, map_sub, f2, f3, h2]; abel
    rw [map_neg, map_add, h3, ← sub_eq_iff_eq_add'.2 he]
    abel
  rw [hc']
  refine (Nat.card_le_card_of_surjective _ hs).trans ?_
  simp only [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))
end ProPGrothendieck.MeasureValuedCocycles
