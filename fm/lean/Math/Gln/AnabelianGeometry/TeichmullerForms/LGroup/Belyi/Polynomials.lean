import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Belyi
open Polynomial

variable {k : Type} [Field k] {S T : Set k}

structure IsBelyi (S : Set k) (g : k[X]) : Prop where
  natDegree_ne_zero : g.natDegree ≠ 0
  values : ∀ z, z ∈ S ∨ g.derivative.eval z = 0 → g.eval z = 0 ∨ g.eval z = 1

theorem IsBelyi.anti {g : k[X]} (h : IsBelyi T g) (hS : S ⊆ T) : IsBelyi S g :=
  ⟨h.1, fun z hz => h.2 z (hz.imp_left (@hS z))⟩

theorem IsBelyi.comp {g f : k[X]} (h : IsBelyi T g) (hf : f.natDegree ≠ 0)
    (hS : ∀ z, z ∈ S ∨ f.derivative.eval z = 0 → f.eval z ∈ T) : IsBelyi S (g.comp f) := by
  refine ⟨by simp [natDegree_comp, h.1, hf], fun z hz => ?_⟩
  rw [derivative_comp, eval_mul, mul_eq_zero, eval_comp, ← or_assoc] at hz
  simpa using h.2 _ (hz.imp_left (hS z))

variable [CharZero k]

variable (k) in
theorem exists_eval_eq {a b c : ℚ} (hab : a < b) (hbc : b < c) : ∃ f : ℚ[X], f.natDegree ≠ 0 ∧
    f.eval a = f.eval c ∧ ∀ z : k, aeval z f.derivative = 0 → z = a ∨ z = b ∨ z = c := by
  obtain ⟨m, n, h⟩ : ∃ m n : ℕ, (m + 1 : ℚ) / (n + 1) = (b - a) / (c - b) := by
    have hr := div_pos (sub_pos.2 hab) (sub_pos.2 hbc)
    generalize (b - a) / (c - b) = r at hr
    obtain ⟨m, hm⟩ := Int.eq_succ_of_zero_lt (Rat.num_pos.2 hr)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero r.den_nz
    exact ⟨m, n, by simpa [hm, hn] using r.num_div_den⟩
  rw [div_eq_div_iff n.cast_add_one_ne_zero (sub_pos.2 hbc).ne'] at h
  replace h : (m + 1 : k) * (c - b) = (b - a) * (n + 1) := mod_cast h
  refine ⟨(X - C a) ^ (m + 1) * (X - C c) ^ (n + 1), by simp [natDegree_mul, X_sub_C_ne_zero], by simp,
    fun z hz => ?_⟩
  have h₀ : (m + n + 2 : k) ≠ 0 := by norm_cast
  have h₁ : (m + n + 2) * ((z - a) ^ m * (z - b) * (z - c) ^ n) = 0 := by
    simp [derivative_pow] at hz
    linear_combination hz + (z - a) ^ m * (z - c) ^ n * h
  simp only [mul_eq_zero, pow_eq_zero_iff', sub_eq_zero] at h₁
  tauto

variable (k) in
theorem exists_isBelyi_rat (S : Finset ℚ) : ∃ g : k[X], IsBelyi (algebraMap ℚ k '' S) g := by
  obtain ⟨n, hn⟩ : ∃ n, S.card ≤ n + 2 := ⟨_, le_self_add⟩
  induction n generalizing S with
    (obtain ⟨T, hST, hT⟩ := Infinite.exists_superset_card_eq S _ hn
     refine Exists.imp (fun g h => IsBelyi.anti h (Set.image_mono (Finset.coe_subset.2 hST))) ?_)
  | zero =>
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hT
    have h : (a - b : k) ≠ 0 := sub_ne_zero.2 (mod_cast hab)
    exact ⟨C (a - b : k)⁻¹ * (X - C (b : k)), by simp [natDegree_C_mul, h], by simp [h]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ : ∃ a : Fin (n + 3) ↪o ℚ, ∀ i, a i ∈ T := ⟨_, T.orderEmbOfFin_mem hT⟩
    have hab : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ := a.strictMono zero_lt_one
    have hbc : a ⟨1, by omega⟩ < a ⟨2, by omega⟩ := a.strictMono (Nat.lt_succ_self 1)
    obtain ⟨f, hf, he, hc⟩ := exists_eval_eq k hab hbc
    have : (T.image f.eval).card < T.card := Finset.card_image_le.lt_of_ne fun h =>
      (hab.trans hbc).ne (Finset.injOn_of_card_image_eq h (ha _) (ha _) he)
    obtain ⟨g, hg⟩ := ih (T.image f.eval) (by omega)
    refine ⟨_, hg.comp (f := f.map (algebraMap ℚ k)) (by simpa using hf) fun z hz => ?_⟩
    obtain ⟨r, hr, rfl⟩ := hz.elim id fun hz => by
      obtain rfl | rfl | rfl := hc z (by simpa using hz) <;> exact ⟨_, ha _, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ hr, (eval_map_apply ..).symm⟩

variable (k) in
theorem exists_isBelyi_roots {p : ℚ[X]} (hp : p ≠ 0) (T : Finset ℚ) :
    ∃ g : k[X], IsBelyi (p.rootSet k ∪ algebraMap ℚ k '' T) g := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p T with | _ n ih
  by_cases h₀ : p.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 h₀
    simpa using exists_isBelyi_rat k T
  let B := AdjoinRoot.powerBasis (f := p.derivative) (by simpa using h₀)
  have := B.finite
  let v := AdjoinRoot.mk p.derivative p
  have hv := minpoly.ne_zero_of_finite ℚ v
  obtain ⟨g, hg⟩ := ih _ (((minpoly.natDegree_le v).trans_eq B.finrank).trans_lt
    (hn ▸ natDegree_derivative_lt h₀)) hv (insert 0 (T.image p.eval)) rfl
  refine ⟨_, hg.comp (f := p.map (algebraMap ℚ k)) (by simpa using h₀) ?_⟩
  rintro z ((hz | ⟨r, hr, rfl⟩) | hz)
  · exact .inr ⟨0, by simp, by simp [(mem_rootSet.1 hz).2]⟩
  · exact .inr ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr), (eval_map_apply ..).symm⟩
  · rw [derivative_map, eval_map] at hz
    rw [eval_map]
    exact .inl (mem_rootSet.2 ⟨hv, minpoly.aeval_algHom ℚ (AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ k) z hz) v⟩)

theorem exists_isBelyi (hS : S.Finite) (h : ∀ z ∈ S, IsIntegral ℚ z) : ∃ g, IsBelyi S g := by
  lift S to Finset k using hS
  have hp := Finset.prod_ne_zero_iff.2 fun z hz => minpoly.ne_zero (h z hz)
  refine (exists_isBelyi_roots k hp ∅).imp fun g hg => hg.anti fun z hz => .inl (mem_rootSet.2 ⟨hp, ?_⟩)
  rw [map_prod, Finset.prod_eq_zero hz (minpoly.aeval ℚ z)]

theorem exists_isBelyi_comp {f : (algebraicClosure ℚ k)[X]} (hf : f.natDegree ≠ 0) :
    ∃ g : k[X], IsBelyi ∅ g ∧ IsBelyi ∅ (g.comp (f.map (algebraMap _ k))) := by
  obtain ⟨g, hg⟩ := exists_isBelyi ((f.derivative.rootSet_finite k).image (aeval · f)) <| by
    rintro _ ⟨z, hz, rfl⟩
    exact isIntegral_trans (A := algebraicClosure ℚ k) _
      (adjoin_le_integralClosure (isAlgebraic_of_mem_rootSet hz).isIntegral (aeval_mem_adjoin_singleton _ z))
  exact ⟨g, hg.anti (Set.empty_subset _), hg.comp (by simpa using hf) fun z hz =>
    ⟨z, by simpa [mem_rootSet, hf] using hz, by simp⟩⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Belyi
