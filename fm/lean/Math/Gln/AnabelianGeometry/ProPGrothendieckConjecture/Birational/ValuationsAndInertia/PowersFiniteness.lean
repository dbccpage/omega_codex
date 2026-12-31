import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements

noncomputable section
namespace ProPGrothendieck.Birational₂

theorem exists_apply_eq_pow_on_rootsOfUnity (l : ℕ) [Fact l.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [CharZero Ω] [IsAlgClosed Ω] (g : Ω ≃ₐ[F] Ω) (n : ℕ) : ∃ m : ℕ, ∀ x, x ^ l ^ n = 1 → g x = x ^ m := by
  have : ∀ i, HasEnoughRootsOfUnity Ω (l ^ i) := fun i => by
    have : NeZero ((l ^ i : ℕ) : Ω) := ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)⟩
    infer_instance
  exact ⟨_, fun x h => cyclotomicCharacter.spec l g.toRingEquiv x h⟩

theorem k0_fn {l : ℕ} [Fact l.Prime] {I : Type} [Fintype I] {V : Submodule ℚ_[l] (I → ℚ_[l])} (h : V ≠ ⊤) (n : ℕ) :
    ∃ (c : I → ℕ) (d : I → ℚ_[l]), (∃ i, c i = 1) ∧ (∀ i, ‖d i‖ ≤ 1) ∧ ∀ v ∈ V, ∑ i, c i * v i = (l ^ n : ℕ) * ∑ i, d i * v i := by
  classical
  obtain ⟨φ, o, le⟩ := V.exists_le_ker_of_lt_top h.lt_top
  let x : I → ℚ_[l] := fun i => φ fun j => if i = j then 1 else 0
  have e : ∀ v, φ v = ∑ i, x i * v i := fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp only [smul_eq_mul, mul_comm, x]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by_contra fun z => o (LinearMap.ext fun v => by push Not at z; simp [e, z])
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => ‖x i‖) ⟨i, Finset.mem_univ i⟩
  have j0 : 0 < ‖x j‖ := (norm_pos_iff.2 hi).trans_le (hj i (Finset.mem_univ i))
  have : ∀ i, ∃ (c : ℕ) (d : ℚ_[l]), (i = j → c = 1) ∧ ‖d‖ ≤ 1 ∧ c = x i / x j + (l ^ n : ℕ) * d := fun i => by
    by_cases q : i = j
    · exact ⟨1, 0, fun _ => rfl, by simp, by simp [q, norm_pos_iff.1 j0]⟩
    let t : ℤ_[l] := ⟨x i / x j, by rw [norm_div, div_le_one j0]; exact hj i (Finset.mem_univ i)⟩
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n t)
    have := congrArg Subtype.val hd
    push_cast at this
    exact ⟨t.appr n, -d, fun z => absurd z q, by rw [norm_neg]; exact d.2, by push_cast; linear_combination -this⟩
  choose c d h1 h2 h3 using this
  refine ⟨c, d, ⟨j, h1 j rfl⟩, h2, fun v m => ?_⟩
  have z : ∑ i, x i * v i = 0 := (e v).symm.trans (le m)
  simp only [h3, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div, z, zero_div, zero_add, Finset.mul_sum, mul_assoc]

theorem k0_of (ka : K0a) : K0 := by
  intro l _ F Ω _ _ _ _ _ f hf M _ _ ba
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have lp : l.Prime := Fact.out
  obtain ⟨⟨e, he⟩, a, a0, H⟩ := ka l F M ba
  refine ⟨a, a0, by_contra fun o => ?_⟩
  obtain ⟨n, H⟩ := H e
  have fm : ∀ x, (∀ g ∈ M.fixingSubgroup, g x = x) → x ∈ M := fun x h => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M]
    exact (IntermediateField.mem_fixedField_iff _ _).2 h
  have fx : ∀ g ∈ M.fixingSubgroup, ∀ x : M, g x = x := fun g m x => (M.mem_fixingSubgroup_iff _).1 m x x.2
  have : NeZero ((l ^ e : ℕ) : Ω) := ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ lp.ne_zero)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ e)
  obtain ⟨γ, mγ, hγ⟩ : ∃ γ ∈ M.fixingSubgroup, γ z ≠ z := by
    by_contra! q
    exact he ⟨z, fm z q⟩ (IsPrimitiveRoot.of_map_of_injective (f := M.val) hz Subtype.val_injective)
  obtain ⟨c, d, ⟨i, ci⟩, hd, hc⟩ := k0_fn o (e + n)
  have N0 : l ^ (e + n) ≠ 0 := pow_ne_zero _ lp.ne_zero
  have s0 : ∀ σ : M ≃ₐ[F] M, ((σ a : M) : Ω) ≠ 0 := fun σ => by simpa using a0
  obtain ⟨b, hb⟩ : ∃ b : M, b = ∏ σ : M ≃ₐ[F] M, σ a ^ c σ := ⟨_, rfl⟩
  have b0 : b ≠ 0 := hb ▸ Finset.prod_ne_zero_iff.2 fun σ _ => pow_ne_zero _ (by simpa using a0)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (b : Ω) (Nat.pos_of_ne_zero N0)
  have β0 : β ≠ 0 := fun q => b0 (Subtype.ext (by rw [← hβ, q, zero_pow N0]; rfl))
  have cf : ∀ g ∈ M.fixingSubgroup, FixesPowerRootsOfUnity l g → g β = β := fun g m cy => by
    have f1 : f g 1 = 0 := by simpa using hf.mul g 1 1 cy one_ne_zero one_ne_zero
    have fp : ∀ x ≠ 0, ∀ k : ℕ, f g (x ^ k) = k * f g x := fun x q k => by
      induction k with
      | zero => simpa using f1
      | succ k ih => rw [pow_succ, hf.mul g _ _ cy (pow_ne_zero _ q) q, ih]; push_cast; ring
    have fs : ∀ T : Finset (M ≃ₐ[F] M), f g (∏ σ ∈ T, ((σ a : M) : Ω) ^ c σ) = ∑ σ ∈ T, c σ * f g (σ a) := fun T => by
      induction T using Finset.cons_induction with
      | empty => simpa using f1
      | cons σ T q ih => rw [Finset.prod_cons, Finset.sum_cons, hf.mul g _ _ cy (pow_ne_zero _ (s0 σ)) (Finset.prod_ne_zero_iff.2 fun σ _ => pow_ne_zero _ (s0 σ)), ih, fp _ (s0 σ)]
    have q := hc _ (Submodule.subset_span ⟨g, trivial, m, cy, rfl⟩)
    rw [← fs, show ∏ σ : M ≃ₐ[F] M, ((σ a : M) : Ω) ^ c σ = b by rw [hb]; push_cast; rfl, ← hβ, fp _ β0] at q
    rw [hf.fix g β (e + n) cy (by rw [hβ, fx g m]), mul_left_cancel₀ (Nat.cast_ne_zero.2 N0) q]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hd σ) (norm_nonneg _) ((hf.fix g _ 0 cy (by simpa using fx g m _)).1 (fx g m _))
  obtain ⟨m, hm⟩ := exists_apply_eq_pow_on_rootsOfUnity l γ (e + n)
  have ym : β ^ m / γ β ∈ M := fm _ fun g mg => by
    have q := cf ((γ * g)⁻¹ * (g * γ)) (mul_mem (inv_mem (mul_mem mγ mg)) (mul_mem mg mγ)) fun k x hx => by
      obtain ⟨s, hs⟩ := exists_apply_eq_pow_on_rootsOfUnity l γ k
      obtain ⟨t, ht⟩ := exists_apply_eq_pow_on_rootsOfUnity l g k
      refine (γ * g).symm_apply_eq.2 (?_ : g (γ x) = γ (g x))
      rw [hs x hx, ht x hx, map_pow, map_pow, hs x hx, ht x hx, pow_right_comm]
    have q' : g (γ β) = γ (g β) := (γ * g).symm_apply_eq.1 q
    have u := hm (g β / β) (by rw [div_pow, ← map_pow, hβ, fx g mg, div_self (by simpa using b0)])
    have g0 : g β ≠ 0 := by simpa using β0
    have γ0 : γ β ≠ 0 := by simpa using β0
    rw [map_div₀, div_eq_iff γ0] at u
    rw [map_div₀, map_pow, q', u, div_pow]
    field_simp
  have ye : (⟨_, ym⟩ : M) ^ l ^ (e + n) = b ^ ((m : ℤ) - 1) := by
    rw [zpow_sub₀ b0, zpow_natCast, zpow_one]
    refine Subtype.ext ?_
    push_cast
    rw [div_pow, ← map_pow, pow_right_comm, hβ, fx γ mγ]
  generalize (⟨_, ym⟩ : M) = y at ye
  obtain ⟨s, t, st⟩ : ∃ s t : ℤ, ((l ^ e : ℕ) : ℤ) = (m - 1) * s + (l ^ (e + n) : ℕ) * t := by
    refine Int.gcd_dvd_iff.1 ?_
    obtain ⟨j, -, q⟩ := (Nat.dvd_prime_pow lp).1 (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right ((m : ℤ) - 1) (l ^ (e + n) : ℕ)))
    rw [q]
    refine pow_dvd_pow l (not_lt.1 fun w => hγ ?_)
    have := (hz.zpow_eq_one_iff_dvd _).2 ((Int.natCast_dvd_natCast.2 (q ▸ pow_dvd_pow l w.le)).trans (Int.gcd_dvd_left ((m : ℤ) - 1) (l ^ (e + n) : ℕ)))
    have z0 := hz.ne_zero (pow_ne_zero _ lp.ne_zero)
    rw [zpow_sub₀ z0, zpow_natCast, zpow_one, div_eq_one_iff_eq z0] at this
    rw [hm z (by rw [pow_add, pow_mul, hz.pow_eq_one, one_pow]), this]
  refine lp.one_lt.ne' (Nat.dvd_one.1 (ci ▸ H c ((y ^ s * b ^ t) ^ l ^ e) ?_ i))
  rw [← hb, ← pow_mul, ← pow_add, ← zpow_natCast b, st, zpow_add₀ b0, zpow_mul, ← ye, mul_pow, ← zpow_natCast (y ^ s), ← zpow_natCast (b ^ t), ← zpow_natCast y,
    ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm s, mul_comm t]
end ProPGrothendieck.Birational₂
