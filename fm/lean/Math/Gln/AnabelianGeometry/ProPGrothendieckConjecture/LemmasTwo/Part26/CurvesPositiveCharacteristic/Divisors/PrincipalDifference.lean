import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Finset Finsupp AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
theorem dvd_sum_of_free_cyclic_action {A : Type} (ρ : Equiv.Perm A) {n : ℕ} (n0 : n ≠ 0) (h : ∀ j V, (ρ ^ j) V = V ↔ n ∣ j) (G : A → ℤ) (g : ∀ V, G (ρ V) = G V) (s : Finset A) : (∀ V ∈ s, ρ V ∈ s) → (n : ℤ) ∣ ∑ V ∈ s, G V := by
  classical
  refine s.strongInductionOn fun s ih st => ?_
  obtain rfl | ⟨V, m⟩ := s.eq_empty_or_nonempty
  · simp
  have r1 : ρ ^ n = 1 := Equiv.ext fun W => (h n W).2 dvd_rfl
  have mo (j : ℕ) : (ρ ^ j) V ∈ (range n).image fun j => (ρ ^ j) V := mem_image.2 ⟨j % n, mem_range.2 (Nat.mod_lt _ n0.bot_lt), by rw [← pow_eq_pow_mod j r1]⟩
  have l : (range n).image (fun j => (ρ ^ j) V) ⊆ s := image_subset_iff.2 fun j _ => j.rec m fun j o => by rw [pow_succ']; exact st _ o
  have gj (j : ℕ) : G ((ρ ^ j) V) = G V := j.rec rfl fun j o => by rw [pow_succ']; exact (g _).trans o
  have inj (i j : ℕ) (a : j < n) (b : i ≤ j) (e : (ρ ^ i) V = (ρ ^ j) V) : i = j := by
    have := Nat.eq_zero_of_dvd_of_lt ((h (j - i) ((ρ ^ i) V)).1 (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel b, e])) (by omega)
    omega
  rw [← sum_sdiff l, sum_image fun i a j b e => (le_total i j).elim (inj i j (mem_range.1 b) · e) fun o => (inj j i (mem_range.1 a) o e.symm).symm]
  refine (ih _ (sdiff_ssubset l ⟨_, mo 0⟩) fun W o => mem_sdiff.2 ⟨st _ (mem_sdiff.1 o).1, fun y => (mem_sdiff.1 o).2 ?_⟩).add (by simp [gj])
  obtain ⟨j, -, e⟩ := mem_image.1 y
  convert mo (n - 1 + j) using 1
  rw [pow_add, Equiv.Perm.mul_apply, e, ← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_one_add_one n0, r1, Equiv.Perm.one_apply]
theorem prod_range_succ_pow_apply {k F : Type} [Field k] [Field F] [Algebra k F] (γ : F ≃ₐ[k] F) (b : F) (j : ℕ) : ∏ i ∈ range (j + 1), (γ ^ i) b = b * γ (∏ i ∈ range j, (γ ^ i) b) := by
  rw [prod_range_succ', map_prod, mul_comm]; simp only [pow_succ']; rfl
theorem exists_mul_map_eq_of_norm_eq_one {k F : Type} [Field k] [Field F] [Algebra k F] (γ : F ≃ₐ[k] F) (n0 : orderOf γ ≠ 0) {b : F} (h : ∏ i ∈ range (orderOf γ), (γ ^ i) b = 1) : ∃ w ≠ 0, b * γ w = w := by
  by_contra! o
  have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom F F).comp (fun j : Fin (orderOf γ) => ((γ ^ j.1 : F ≃ₐ[k] F) : F →* F)) fun i j e =>
    Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 (AlgEquiv.ext fun z => DFunLike.congr_fun e z))) (fun j => ∏ i ∈ range j, (γ ^ i) b) (funext fun z => by_contra fun y => o _ y ?_) ⟨0, n0.bot_lt⟩
  · simp at this
  have e := (sum_range_succ' (fun j => (∏ i ∈ range j, (γ ^ i) b) * (γ ^ j) z) (orderOf γ)).symm.trans (sum_range_succ _ _)
  rw [h, pow_orderOf_eq_one, pow_zero, prod_range_zero, add_left_inj] at e
  rw [Finset.sum_apply]
  erw [Fin.sum_univ_eq_sum_range (fun j => (∏ i ∈ range j, (γ ^ i) b) * (γ ^ j) z)]
  rw [map_sum, Finset.mul_sum]
  exact (sum_congr rfl fun j _ => by rw [prod_range_succ_pow_apply, map_mul, mul_assoc, pow_succ']; rfl).trans e
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k}
theorem exists_perm_place_ord_map {β : Y.F ≃+* Y.F} {σ : k ≃+* k} (h : IsSemilinearOver β σ) : ∃ ρ : Equiv.Perm (Place k Y.F), ∀ V z, ord V (β z) = ord (ρ V) z := by
  obtain ⟨τ, e⟩ := exists_perm_place_ord_eq β (fun c => ⟨_, h c⟩) fun c => ⟨σ.symm c, β.symm_apply_eq.2 (by rw [h, σ.apply_symm_apply])⟩
  exact ⟨τ.symm, fun V z => by rw [← e _ z, τ.apply_symm_apply]⟩
theorem place_ext_ord {V W : Place k Y.F} (h : ∀ z, ord V z = ord W z) : V = W := Subtype.ext (SetLike.ext fun z => by rw [mem_iff_ord, mem_iff_ord, h])
theorem orderOf_dvd_deg_of_principal_difference {γ : Y.F ≃ₐ[k] Y.F} (n0 : orderOf γ ≠ 0) (fr : Fr γ) {ρ : Equiv.Perm (Place k Y.F)} (r : ∀ V z, ord V (γ z) = ord (ρ V) z) {b : Y.F} (b0 : b ≠ 0) {D : Dv k Y.F}
    (h : ∀ V, ord V b = D V - D (ρ V)) : (orderOf γ : ℤ) ∣ deg D := by
  have rj (j : ℕ) : ∀ V z, ord V ((γ ^ j) z) = ord ((ρ ^ j) V) z := j.rec (fun _ _ => rfl) fun j o V z => by rw [pow_succ', pow_succ]; exact (r _ _).trans (o _ _)
  have fj (j V) : (ρ ^ j) V = V ↔ orderOf γ ∣ j := (orderOf_dvd_iff_pow_eq_one.trans ⟨fun e => place_ext_ord fun z => by rw [← rj, e]; rfl, fun e => fr j V fun z => by rw [mem_iff_ord, mem_iff_ord, rj, e]⟩).symm
  have c0 (j : ℕ) : ∏ i ∈ range j, (γ ^ i) b ≠ 0 := prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 b0
  have cj (j : ℕ) : ∀ V, ord V (∏ i ∈ range j, (γ ^ i) b) = D V - D ((ρ ^ j) V) := j.rec (by simp [ord_one]) fun j o V => by
    rw [prod_range_succ_pow_apply, ord_mul V b0 ((map_ne_zero _).2 (c0 j)), r, o, h, sub_add_sub_cancel, pow_succ]; rfl
  obtain ⟨κ, e⟩ := const_of_regular (k := k) (f := ∏ i ∈ range (orderOf γ), (γ ^ i) b) fun V => by rw [cj, (fj _ V).2 dvd_rfl, sub_self]
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq κ n0.bot_lt
  have t0 : algebraMap k Y.F t ≠ 0 := fun o => c0 _ (by rw [e, map_pow, o, zero_pow n0])
  obtain ⟨w, w0, y⟩ := exists_mul_map_eq_of_norm_eq_one γ n0 (b := b / algebraMap k _ t) (by
    simp only [map_div₀, AlgEquiv.commutes, prod_div_distrib, e, prod_const, card_range, map_pow, div_self (pow_ne_zero _ t0)])
  have g (V) : (D - dv k w) (ρ V) = (D - dv k w) V := by
    have := congrArg (ord V) y
    rw [ord_mul V (div_ne_zero b0 t0) ((map_ne_zero _).2 w0), ord_div V b0 t0, ord_const, r, h] at this
    simp only [Finsupp.sub_apply, principalDivisor_apply₂]; omega
  rw [← sub_zero (deg D), ← deg_principal_divisor_eq_zero₃ (k := k) w, ← deg_sub]
  exact dvd_sum_of_free_cyclic_action ρ n0 fj _ g _ fun V m => by rwa [mem_support_iff, g, ← mem_support_iff]
theorem f4_of (f8 : F8) : F4 := fun p hp k _ _ _ Y d x dx hk γ n1 fr => by
  classical
  have n0 : orderOf γ ≠ 0 := fun o => n1 (by rw [o, Nat.cast_zero])
  obtain ⟨ρ, r⟩ := exists_perm_place_ord_map (β := γ.toRingEquiv) (σ := .refl k) γ.commutes
  obtain ⟨y⟩ := exists_place (k := k) (F := Y.F)
  have s (π : Equiv.Perm (Place k Y.F)) (V) : single (π.symm y) (1 : ℤ) V = single y 1 (π V) := by simp only [single_apply, π.symm_apply_eq]
  obtain ⟨N, a, f, N1, f0, e, -⟩ := f8 p k Y d x dx hk (single y 1 - single (ρ.symm y) 1) (by rw [deg_sub, deg_single, deg_single, sub_self])
  have N2 : ((N * orderOf γ : ℕ) : k) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero N1 n1
  have N0 : N * orderOf γ ≠ 0 := fun o => N2 (by rw [o, Nat.cast_zero])
  have o (V) : ord V (f ^ orderOf γ) = (N * orderOf γ : ℕ) * (p ^ a * (single y 1 V - single y 1 (ρ V))) := by rw [ord_pow, e, Finsupp.sub_apply, s]; push_cast; ring
  refine ⟨_, _, N2, pow_ne_zero _ f0, fun V => ⟨_, o V⟩, fun β σ c b se cm z q ζ u => ?_⟩
  obtain ⟨π, t⟩ := exists_perm_place_ord_map se
  have b0 : b ≠ 0 := fun w => (map_ne_zero β).2 (pow_ne_zero _ f0) (by rw [q, w, zero_pow N0, mul_zero])
  have := orderOf_dvd_deg_of_principal_difference n0 fr r b0 (D := (p ^ a : ℤ) • (single (π.symm y) 1 - (c : ℤ) • single y 1)) fun V => mul_left_cancel₀ (Int.natCast_ne_zero.2 N0) (by
    have := congrArg (ord V) q
    rw [t, ord_mul V (pow_ne_zero _ (pow_ne_zero _ f0)) (pow_ne_zero _ b0), ord_pow V _ c, ord_pow V b, o, o, place_ext_ord (V := ρ (π V)) (W := π (ρ V)) fun w => by
      rw [← r, ← t, ← t, ← r]; exact congrArg _ (cm w)] at this
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, s, smul_eq_mul]
    linear_combination -this)
  rw [deg_smul, deg_sub, deg_smul, deg_single, deg_single, mul_one] at this
  have co : (orderOf γ).Coprime (p ^ a) := ((hp.out.coprime_iff_not_dvd.2 ((CharP.cast_eq_zero_iff k p _).not.1 n1)).symm).pow_right a
  have m : c ≡ 1 [MOD orderOf γ] := Nat.modEq_iff_dvd.2 (Int.dvd_of_dvd_mul_right_of_gcd_one this (by exact_mod_cast co))
  rw [z ζ (by rw [mul_comm, pow_mul, u, one_pow]), pow_eq_pow_mod c u, m, ← pow_eq_pow_mod 1 u, pow_one]
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
