import Mathlib

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Matrix Module
section
variable {A R I : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype I] [DecidableEq I] (D : Derivation A R R)
theorem tr_d (M : Matrix I I R) (k : ℕ) : D (M ^ (k + 1)).trace = (k + 1) * (M ^ k * M.map D).trace := by
  have m : ∀ X Y : Matrix I I R, (X * Y).map D = X.map D * Y + X * Y.map D := fun X Y => ext fun i j => by simp [mul_apply, Finset.sum_add_distrib, add_comm, mul_comm]
  have : ∀ j, (M ^ j * (M ^ (k + 1)).map D).trace = (k + 1) * (M ^ (j + k) * M.map D).trace := by
    induction k with
    | zero => simp
    | succ k i => intro j; rw [pow_succ', m, mul_add, trace_add, ← mul_assoc, ← mul_assoc, ← pow_succ, i, trace_mul_comm, ← mul_assoc, ← pow_add, add_comm (k + 1), add_right_comm j, add_assoc j]; push_cast; ring
  simpa [trace] using this 0
variable [IsDomain R] {β c μ ν π : R} {N : ℕ} (hc : D c = μ * c) (c0 : c ≠ 0) (pr : Prime π) (dπ : D π = 0) (fm : ∀ a ≠ 0, ∃ (i : ℕ) (b : R), a = π ^ i * b ∧ ¬ π ∣ b) (μ0 : μ ≠ 0) (hN : (N + 1 : R) = π * μ * ν)
include hc c0 pr dπ fm μ0 hN
theorem tr_z {M : Matrix I I R} (b0 : β ≠ 0) (e : M ^ (N + 2) = (β ^ (N + 1) * c) • M) : M.trace = 0 := by_contra fun a0 => by
  have h1 := tr_d D M (N + 1)
  have h2 := tr_d D M (N + 2 + N)
  rw [add_assoc _ N, pow_add _ _ (N + 1), pow_add _ _ N, e, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ← pow_succ', ← pow_succ'] at h2
  rw [e] at h1 h2
  obtain ⟨⟨i, a, ea, na⟩, j, b, rfl, nb⟩ := And.intro (fm _ a0) (fm _ b0)
  have p0 := pr.ne_zero
  have := right_ne_zero_of_mul b0
  simp only [trace_smul, ea, smul_eq_mul, D.leibniz, D.leibniz_pow, hc, dπ, nsmul_eq_mul, Nat.add_sub_cancel] at h1 h2
  push_cast at h1 h2
  refine (pr.2.2 a b ⟨ν * (b * D a - D b * a), mul_left_cancel₀ (a := (π ^ j * b) ^ (N + 1) * c * ((π ^ j * b) ^ N * c * π ^ i * π ^ j * μ)) (by simp [*]) ?_⟩).elim na nb
  linear_combination (N + 2) * h2 - (2 * N + 3) * (π ^ j * b) ^ (N + 1) * c * h1 + (π ^ j * b) ^ (N + 1) * c * ((π ^ j * b) ^ N * c * π ^ i * π ^ j * (b * D a - D b * a)) * hN
theorem tr_one {V : Type} [AddCommGroup V] [Module R V] (L : End R V) (S : I → Dual R V) (E : I → V) (l : Dual R V) {ρ : V} (b0 : β ≠ 0) (h2 : ∀ j, β • L (E j) = ∑ i, S i (L (E j)) • E i)
    (h3 : β • ρ = ∑ i, S i ρ • E i) (h4 : L ρ = ρ) (h5 : ∀ j, (L ^ (N + 1)) (E j) = c • E j + l (E j) • ρ) (h6 : l ρ = 1 - c) : ∑ i, S i (L (E i)) = β := by
  have c1 : 1 - c ≠ 0 := fun o => mul_ne_zero μ0 c0 (by rw [← hc, ← sub_eq_zero.1 o, D.map_one_eq_zero])
  let T : End R V := (1 - c) • L - l.smulRight ρ
  have t0 : T ρ = 0 := by simp [T, h4, h6]
  have t1 : ∀ k w, ∃ a : R, (T ^ k) w = (1 - c) ^ k • (L ^ k) w + a • ρ := fun k w => by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k i => obtain ⟨a, i⟩ := i; exact ⟨-((1 - c) ^ k * l ((L ^ k) w)), by rw [pow_succ' T, pow_succ' L, End.mul_apply, i, map_add, map_smul, map_smul, t0]; simp [T]; module⟩
  have t2 : ∀ j, β • T (E j) = ∑ i, S i (T (E j)) • E i := fun j => by
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, map_sub, map_smul, sub_smul (_ • _), smul_assoc, Finset.sum_sub_distrib, ← Finset.smul_sum, ← h2, ← h3]; module
  have t3 : ∀ k, (of fun i j => S i (T (E j))) ^ (k + 1) = β ^ k • of fun i j => S i ((T ^ (k + 1)) (E j)) := fun k => by
    induction k with
    | zero => simp
    | succ k o => rw [pow_succ, o]; ext i j; simpa [mul_apply, pow_succ T (k + 1), pow_succ β, mul_assoc, ← Finset.mul_sum, b0, mul_comm (S _ (T _))] using (congrArg (fun w => S i ((T ^ (k + 1)) w)) (t2 j)).symm
  have := tr_z D hc c0 pr dπ fm μ0 hN (mul_ne_zero b0 c1) ((t3 _).trans (ext fun i j => by
    obtain ⟨a, o⟩ := t1 (N + 1) (E j)
    simp [pow_succ' T (N + 1), o, h5, t0, mul_pow]; ring))
  have k := congrArg l h3
  simp only [trace, diag, of_apply, T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, map_sub, map_smul, map_sum, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_comm (l _), h6] at this k
  exact mul_left_cancel₀ c1 (by linear_combination this - k)
end
variable {k A V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
theorem sum_trace_eq_card_mul_finrank_invariants [Group A] [Fintype A] [FiniteDimensional k V] (ρ : Representation k A V) : ∑ a, LinearMap.trace k V (ρ a) = Fintype.card A * finrank k ρ.invariants := by
  have := invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card A : k) ≠ 0)
  rw [← ρ.isProj_averageMap.trace]
  simp [Representation.averageMap, GroupAlgebra.average]
variable [IsAlgClosed k] [CommGroup A] [Fintype A]
theorem apply_one_eq_zero_of_character_sums_eq_zero (f : A → V) (h : ∀ χ : A →* kˣ, ∑ a, (χ a : k) • f a = 0) : f 1 = 0 := by
  classical
  have : NeZero ((Monoid.exponent A : ℕ) : k) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have := Fintype.ofFinite (A →* kˣ)
  have e := Finset.sum_comm.trans (Finset.sum_eq_zero fun χ (_ : χ ∈ Finset.univ) => h χ)
  rw [Finset.sum_eq_single 1 (fun a _ n => ?_) (by simp)] at e
  · simpa [← Nat.cast_smul_eq_nsmul k] using e
  obtain ⟨χ, o⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A k n
  rw [← Finset.sum_smul, show ∑ χ : A →* kˣ, (χ a : k) = 0 from sum_hom_units_eq_zero ((Units.coeHom k).comp (MonoidHom.eval a)) fun t => o (Units.ext (DFunLike.congr_fun t χ)), zero_smul]
theorem finrank_eq_of_trace_eq_off_subgroup {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] (ρ : Representation k A V) (ρ' : Representation k A W) (B : Subgroup A) (h : ∀ a ∉ B, LinearMap.trace k V (ρ a) = LinearMap.trace k W (ρ' a))
    (d : finrank k V < B.index) (d' : finrank k W < B.index) : finrank k V = finrank k W := by
  classical
  refine (by simpa [sub_eq_zero] using · : LinearMap.trace k V (ρ 1) - LinearMap.trace k W (ρ' 1) = 0 → _) (apply_one_eq_zero_of_character_sums_eq_zero (k := k) (fun a => LinearMap.trace k V (ρ a) - LinearMap.trace k W (ρ' a)) fun χ => ?_)
  let σ : Representation k A V := ⟨⟨fun a => (χ a : k) • ρ a, by simp⟩, fun a b => by simp [smul_smul, mul_comm]⟩
  let τ : Representation k A W := ⟨⟨fun a => (χ a : k) • ρ' a, by simp⟩, fun a b => by simp [smul_smul, mul_comm]⟩
  have e := (Finset.sum_sub_distrib _ _).trans (congrArg₂ (· - ·) (sum_trace_eq_card_mul_finrank_invariants σ) (sum_trace_eq_card_mul_finrank_invariants τ))
  have f := ((Finset.sum_sub_distrib _ _).trans (congrArg₂ (· - ·) (sum_trace_eq_card_mul_finrank_invariants (σ.comp B.subtype)) (sum_trace_eq_card_mul_finrank_invariants (τ.comp B.subtype)))).symm.trans ((Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun a n => by simp [σ, τ, h a (by simpa using n)]) fun _ => rfl).trans e)
  rw [← mul_sub, ← mul_sub, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← B.card_mul_index, Nat.cast_mul, mul_assoc, mul_right_inj' (by simp [Nat.card_pos.ne'])] at f
  have i := (Submodule.finrank_le (Representation.invariants (σ.comp B.subtype))).trans_lt d
  have j := (Submodule.finrank_le (Representation.invariants (τ.comp B.subtype))).trans_lt d'
  have : (finrank k σ.invariants : ℤ) - finrank k τ.invariants = 0 := (mul_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (dvd_mul_right (B.index : ℤ) _) (by
    rw [← show (finrank k (Representation.invariants (σ.comp B.subtype)) : ℤ) - finrank k (Representation.invariants (τ.comp B.subtype)) = B.index * (finrank k σ.invariants - finrank k τ.invariants) from Int.cast_injective (α := k) (by exact_mod_cast f), abs_lt]; omega))).resolve_left (by omega)
  simpa [σ, τ, mul_sub, show finrank k σ.invariants = finrank k τ.invariants by omega] using e
omit [IsAlgClosed k] [CharZero k] in
theorem trace_restrict_add_and_finrank_add [FiniteDimensional k V] {f : End k V} {S T U : Submodule k V} (d : Disjoint S T) (e : U = S ⊔ T) (s : ∀ v ∈ S, f v ∈ S) (t : ∀ v ∈ T, f v ∈ T) (u : ∀ v ∈ U, f v ∈ U) :
    LinearMap.trace k U (f.restrict u) = LinearMap.trace k S (f.restrict s) + LinearMap.trace k T (f.restrict t) ∧ finrank k U = finrank k S + finrank k T := by
  let φ : (S × T) ≃ₗ[k] U := (LinearEquiv.ofInjective (S.subtype.coprod T.subtype) (LinearMap.ker_eq_bot.1 (by rw [LinearMap.ker_coprod_of_disjoint_range _ _ (by simpa)]; simp))).trans (.ofEq _ _ (by simp [e, LinearMap.range_coprod]))
  refine ⟨?_, by rw [← φ.finrank_eq, finrank_prod]⟩
  rw [← LinearMap.trace_prodMap', ← LinearMap.trace_conj' _ φ]
  exact congrArg _ (LinearMap.ext (φ.surjective.forall.2 fun v => Subtype.ext (by rw [LinearEquiv.conj_apply_apply, φ.symm_apply_apply]; exact f.map_add _ _)))
end ProPGrothendieck.MonodromyTensorLemmas.P
