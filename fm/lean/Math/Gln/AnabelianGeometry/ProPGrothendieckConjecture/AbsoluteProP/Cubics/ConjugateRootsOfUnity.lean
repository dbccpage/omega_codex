import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.ValueGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.FrobeniusPower

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F]
theorem dvd_and_dvd_of_dvd_quadratic_of_mod_three (h : p % 3 = 2) {i j : ℕ} (d : p ∣ i * (i + j) + j * j) : p ∣ i ∧ p ∣ j := by
  have c : ∀ x : ZMod p, (x ^ 3) ^ (2 * (p / 3) + 1) = x := fun x => by
    rw [← pow_mul, show 3 * (2 * (p / 3) + 1) = p + (p - 1) by omega, pow_add, ZMod.pow_card, ← pow_succ', Nat.sub_add_cancel hp.out.pos, ZMod.pow_card]
  rw [← ZMod.natCast_eq_zero_iff] at d
  push_cast at d
  have e : (i : ZMod p) = j := by rw [← c i, ← c j, show (i : ZMod p) ^ 3 = j ^ 3 by linear_combination ((i : ZMod p) - j) * d]
  have t : ((3 : ℕ) : ZMod p) ≠ 0 := fun o => by
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff _ _).1 o)
    omega
  have z : (j : ZMod p) = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (mul_left_cancel₀ t (by rw [e] at d; push_cast; linear_combination d))
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).1 (e.trans z), (ZMod.natCast_eq_zero_iff _ _).1 z⟩
theorem q2_rel (h : p % 3 = 2) (o : Odd p) (L : Subfield F) (ψ : F →+* F) (hψ : ∀ z ∈ L, ψ z ∈ L) {l m : F} (hl : l ∈ L) (l0 : l ≠ 0) (m0 : m ≠ 0) (e1 : ψ l = m⁻¹) (e2 : ψ m = -(l / m))
    {i j : ℕ} {y : F} (hy : y ∈ L) (e : l ^ i * m ^ j = y ^ p) (n : ¬ (p ∣ i ∧ p ∣ j)) : (∃ x ∈ L, x ^ p = l) ∧ ∃ x ∈ L, x ^ p = m := by
  have a : ((-1) ^ j * ψ y) ^ p = l ^ j / m ^ (i + j) := by
    rw [mul_pow, pow_right_comm, o.neg_one_pow, ← map_pow, ← e, map_mul, map_pow, map_pow, e1, e2, mul_left_comm, ← mul_pow, neg_one_mul, neg_neg, div_pow, inv_pow, pow_add]
    field_simp
  have b : (y ^ (i + j) * ((-1) ^ j * ψ y) ^ j) ^ p = l ^ (i * (i + j) + j * j) := by
    rw [mul_pow, pow_right_comm y, pow_right_comm (_ * _), a, ← e, div_pow]
    field_simp
    ring
  have hz : y ^ (i + j) * ((-1) ^ j * ψ y) ^ j ∈ L := mul_mem (pow_mem hy _) (pow_mem (mul_mem (pow_mem (neg_mem L.one_mem) _) (hψ y hy)) _)
  generalize y ^ (i + j) * ((-1) ^ j * ψ y) ^ j = z at b hz
  obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun d => n (dvd_and_dvd_of_dvd_quadratic_of_mod_three h d)).symm hp.out.one_lt
  generalize i * (i + j) + j * j = D at b hk
  have c : (z ^ k / l ^ (D * k / p)) ^ p = l := by
    rw [div_pow, pow_right_comm, b, ← pow_mul, ← pow_mul, div_eq_iff (pow_ne_zero _ l0), ← pow_succ', ← hk, Nat.div_add_mod']
  have hx := div_mem (pow_mem hz k) (pow_mem hl (D * k / p))
  exact ⟨⟨_, hx, c⟩, _, inv_mem (hψ _ hx), by rw [inv_pow, ← map_pow, c, e1, inv_inv]⟩
theorem q2_all (h : p % 3 = 2) (o : Odd p) (L : Subfield F) (ψ : F →+* F) (hψ : ∀ z ∈ L, ψ z ∈ L) {b : Fin 3 → F} (hb : ∀ k, b k ∈ L) (bi : b.Injective) (s : ∀ k, ψ (b k) = b (k + 1))
    {i j : ℕ} {y : F} (hy : y ∈ L) (e : cr b ^ i * (1 - cr b) ^ j = y ^ p) (n : ¬ (p ∣ i ∧ p ∣ j)) (k l : Fin 3) : ∃ x ∈ L, x ^ p = (b k - b l) / (b 1 - b 0) := by
  have d1 : b 1 - b 0 ≠ 0 := sub_ne_zero.2 (bi.ne (by decide))
  have d2 : b 2 - b 0 ≠ 0 := sub_ne_zero.2 (bi.ne (by decide))
  have d3 : b 1 - b 2 ≠ 0 := sub_ne_zero.2 (bi.ne (by decide))
  have d4 : b 2 - b 1 ≠ 0 := sub_ne_zero.2 (bi.ne (by decide))
  have s0 : ψ (b 0) = b 1 := s 0
  have s1 : ψ (b 1) = b 2 := s 1
  have s2 : ψ (b 2) = b 0 := s 2
  have c : 1 - cr b = (b 1 - b 2) / (b 1 - b 0) := by rw [cr]; field_simp; ring
  rw [c, cr] at e
  obtain ⟨u, v⟩ := q2_rel h o L ψ hψ (div_mem (sub_mem (hb 2) (hb 0)) (sub_mem (hb 1) (hb 0))) (div_ne_zero d2 d1) (div_ne_zero d3 d1)
    (by simp only [map_div₀, map_sub, s0, s1, s2]; field_simp; ring) (by simp only [map_div₀, map_sub, s0, s1, s2]; field_simp; ring) hy e n
  have w : ∃ x ∈ L, x ^ p = (b 1 - b 0) / (b 1 - b 0) := ⟨1, L.one_mem, by rw [one_pow, div_self d1]⟩
  have z : ∀ k, ∃ x ∈ L, x ^ p = (b k - b k) / (b 1 - b 0) := fun k => ⟨0, L.zero_mem, by simp [hp.out.ne_zero]⟩
  have r : ∀ {k l}, (∃ x ∈ L, x ^ p = (b k - b l) / (b 1 - b 0)) → ∃ x ∈ L, x ^ p = (b l - b k) / (b 1 - b 0) := fun ⟨x, a, e⟩ => ⟨-x, neg_mem a, by rw [o.neg_pow, e]; ring⟩
  fin_cases k <;> fin_cases l
  exacts [z _, r w, r u, w, z _, v, u, r v, z _]
theorem q2_mu (φ : F →+* F) {ξ : F} (h : ξ ^ p = 1) : φ^[p - 1] ξ = ξ := by
  obtain rfl | n := eq_or_ne ξ 1
  · exact Function.iterate_fixed (map_one φ) _
  have q : IsPrimitiveRoot ξ p := by
    have := IsPrimitiveRoot.orderOf ξ
    rwa [orderOf_eq_prime h n] at this
  obtain ⟨k, lt, e⟩ := q.eq_pow_of_pow_eq_one (ξ := φ ξ) (by rw [← map_pow, h, map_one])
  have a : ∀ r, φ^[r] ξ = ξ ^ k ^ r := fun r => by
    induction r with
    | zero => simp
    | succ r i => rw [Function.iterate_succ_apply', i, map_pow, ← e, ← pow_mul, pow_succ']
  have k0 : k ≠ 0 := fun o => n (φ.injective (by rw [← e, o, pow_zero, map_one]))
  have c := Nat.ModEq.pow_totient ((Nat.coprime_of_lt_prime k0 lt hp.out).symm)
  rw [Nat.totient_prime hp.out] at c
  rw [a, pow_eq_pow_mod _ h, c, ← pow_eq_pow_mod _ h, pow_one]
variable {K : Type} [Field K] [Algebra K F]
theorem q2_adj {M : Type} [Field M] [Algebra K M] (j : M →ₐ[K] F) (T : Subring F) (hK : ∀ c, algebraMap K F c ∈ T) {s : Set M} (hs : ∀ x ∈ s, j x ∈ T) {y : M} (h : y ∈ Algebra.adjoin K s) : j y ∈ T := by
  induction h using Algebra.adjoin_induction with
  | mem x o => exact hs x o
  | algebraMap c => exact (j.commutes c).symm ▸ hK c
  | add x y _ _ a b => exact map_add j x y ▸ add_mem a b
  | mul x y _ _ a b => exact map_mul j x y ▸ mul_mem a b
theorem aeval_eq_zero_iff_of_map_eq_prod {a : Fin 3 → F} {f : K[X]} (e : f.map (algebraMap K F) = ∏ i, (X - C (a i))) (x : F) : aeval x f = 0 ↔ ∃ i, x = a i := by
  rw [← eval_map_algebraMap, e, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]
theorem q2_gen [IsAlgClosed F] [CharZero K] (h : p % 3 = 2) (o : Odd p) (L : Subfield F) (φ : F →+* F) (hφ : ∀ z ∈ L, φ z ∈ L) (hK : ∀ c, algebraMap K F c ∈ L) (φK : ∀ c, φ (algebraMap K F c) = algebraMap K F c)
    {a : Fin 3 → F} (ha : ∀ k, a k ∈ L) (ai : a.Injective) (s : ∀ k, φ (a k) = a (k + 1)) {f : K[X]} (e : f.map (algebraMap K F) = ∏ i, (X - C (a i))) (n : ¬ ∃ x ∈ L, x ^ p = cr a) : IsFullCubic p f := by
  refine ⟨irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr => ?_, fun b eb i i' y r => by_contra fun m => n ?_⟩
  · rw [natDegree_map, ← natDegree_map (algebraMap K F), e, natDegree_finsetProd_X_sub_C_eq_card]
    decide
  · have := IsCyclotomicExtension.integral {p} K (CyclotomicField p K)
    let j : CyclotomicField p K →ₐ[K] F := IsAlgClosed.lift
    have c := q2_adj (s := {b | ∃ n : ℕ, n ∈ ({p} : Set ℕ) ∧ n ≠ 0 ∧ b ^ n = 1}) j ((φ ^ (p - 1)).eqLocus (.id F)) (fun c => by simpa [RingHom.coe_pow] using Function.iterate_fixed (φK c) _) (fun x ⟨_, u, _, v⟩ => by
      obtain rfl : _ = p := u
      simpa [RingHom.coe_pow] using q2_mu φ (by rw [← map_pow, v, map_one])) (IsCyclotomicExtension.adjoin_roots (S := {p}) r)
    obtain ⟨k, u⟩ := (aeval_eq_zero_iff_of_map_eq_prod e (j r)).1 (by rw [aeval_algHom_apply, ← eval_map_algebraMap, hr.eq_zero, map_zero])
    have d : ∀ t k, φ^[3 * t + 1] (a k) = a (k + 1) := fun t k => by
      rw [Function.iterate_succ_apply', Function.iterate_mul, Function.iterate_fixed, s]
      show φ (φ (φ _)) = _
      rw [s, s, s]
      exact congrArg a (by revert k; decide)
    rw [RingHom.mem_eqLocus, RingHom.coe_pow, u, show p - 1 = 3 * (p / 3) + 1 by omega, d] at c
    exact (show ∀ k : Fin 3, k + 1 ≠ k by decide) k (ai c)
  · let j : f.SplittingField →ₐ[K] F := IsAlgClosed.lift
    have hy : j y ∈ L := q2_adj j L.toSubring hK (fun x u => by
      obtain ⟨k, u⟩ := (aeval_eq_zero_iff_of_map_eq_prod e (j x)).1 (by rw [aeval_algHom_apply, aeval_eq_zero_of_mem_rootSet u, map_zero])
      exact u ▸ ha k) (SplittingField.adjoin_rootSet f ▸ Algebra.mem_top)
    have e' : f.map (algebraMap K F) = ∏ i, (X - C (j (b i))) := by
      rw [← j.comp_algebraMap, ← map_map, eb, Polynomial.map_prod]
      simp
    choose τ hτ using fun k => (aeval_eq_zero_iff_of_map_eq_prod e (j (b k))).1 ((aeval_eq_zero_iff_of_map_eq_prod e' _).2 ⟨k, rfl⟩)
    choose σ hσ using fun k => (aeval_eq_zero_iff_of_map_eq_prod e' (a k)).1 ((aeval_eq_zero_iff_of_map_eq_prod e _).2 ⟨k, rfl⟩)
    have u : ∀ k, τ (σ k) = k := fun k => ai (by rw [← hτ, ← hσ])
    have v : τ.Surjective := fun k => ⟨_, u k⟩
    have bi := ai.comp (Finite.injective_iff_surjective.2 v)
    have r' : cr (a ∘ τ) ^ i * (1 - cr (a ∘ τ)) ^ i' = j y ^ p := by
      rw [← map_pow, ← r]
      simp only [cr, Function.comp, map_mul, map_pow, map_sub, map_div₀, map_one, hτ]
    have w : ∀ k l, ∃ x ∈ L, x ^ p = ((a ∘ τ) k - (a ∘ τ) l) / ((a ∘ τ) 1 - (a ∘ τ) 0) := by
      obtain c | c := (show ∀ τ : Fin 3 → Fin 3, τ.Surjective → (∀ k, τ (k + 1) = τ k + 1) ∨ ∀ k, τ (k + 1) = τ k + 1 + 1 by decide) τ v
      · exact q2_all h o L φ hφ (fun _ => ha _) bi (fun k => by simp [s, c]) hy r' m
      · exact q2_all h o L (φ.comp φ) (fun z a => hφ _ (hφ z a)) (fun _ => ha _) bi (fun k => by simp only [Function.comp, RingHom.comp_apply, s, c]) hy r' m
    obtain ⟨x, x1, x2⟩ := w (σ 2) (σ 0)
    obtain ⟨z, z1, z2⟩ := w (σ 1) (σ 0)
    refine ⟨x / z, div_mem x1 z1, ?_⟩
    rw [div_pow, x2, z2, div_div_div_cancel_right₀ (sub_ne_zero.2 (bi.ne (by decide)))]
    simp only [cr, Function.comp, u]
end
open Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {G : Subgroup (G0 p)} {φ : G0 p}
theorem fixed_of_frobenius_and_inertia (h : IsFrobeniusGenerator G φ) {z : Qb p} (a : φ z = z) (b : IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) z) : IsFixedBySubgroup₅ G z := fun _ u =>
  topologicalClosure_minimal (t := MulAction.stabilizer (G0 p) z) _ (sup_le b (zpowers_le.2 a)) (isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral z)) (h.2.2 ▸ u)
theorem norm_pow_sub_one_ne_norm_uniformizer {π y : Qb p} (u : IsUniformizerOfFixedField G π) (f : IsFixedBySubgroup₅ G y) : ‖y ^ p - 1‖ ≠ ‖π‖ := fun e => by
  obtain ⟨-, u0, u1, u2⟩ := u
  have c := norm_pos_iff.2 u0
  have a : ‖y‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg y) hp.out.ne_zero, ← norm_pow, ← sub_add_cancel (y ^ p) 1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (e.trans_le u1.le) norm_one.le)
  have r : ‖y - 1‖ < 1 := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.frobenius_norm_sub_one_lt_one_of_pow_prime hp.out norm_natCast_p_lt_one a (e.trans_lt u1)
  have s : ‖y - 1‖ ≤ ‖π‖ := by
    obtain x0 | x0 := eq_or_ne (y - 1) 0
    · simp [x0]
    obtain ⟨k, b⟩ := u2 _ x0 fun g o => by rw [map_sub, map_one, f g o]
    rw [b, zpow_lt_one_iff_right_of_lt_one₀ c u1] at r
    exact b.trans_le ((zpow_le_zpow_right_of_le_one₀ c u1.le r).trans_eq (zpow_one _))
  rw [← mul_geom_sum, norm_mul, ← sub_add_cancel (∑ _ ∈ _, _) (p : Qb p)] at e
  exact ((mul_le_mul_of_nonneg_right s (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_right c (norm_add_lt_one_padicClosure ((norm_pow_sub_one_and_geom_sum_le r.le p).2.trans_lt r) norm_natCast_p_lt_one))).ne e
theorem q2_z (l : L1) (h : IsFrobeniusGenerator G φ) : ∃ z : Fin 3 → Qb p, (∀ k, φ (z k) = z (k + 1)) ∧ (∀ k, ‖z k‖ = 1 ∧ IsFixedBySubgroup₅ (PadicInertiaSubgroup₂ p) (z k)) ∧ ∀ k m, k ≠ m → ‖z k - z m‖ = 1 := by
  obtain ⟨-, ⟨f, f0, s⟩, -⟩ := h
  have m0 : 0 < f * 3 := by omega
  have d := not_dvd_pow_sub_one₂ (p := p) m0
  obtain ⟨ζ, z, -⟩ := l3_mu (p := p) (l3_pos (p := p) m0)
  have a : φ ζ = ζ ^ p ^ f := l3_eq l d z.pow_eq_one (s _ (norm_eq_one_of_pow_eq_one₃ d z.pow_eq_one).le)
  have b : φ (φ (φ ζ)) = ζ := by
    simp only [a, map_pow, ← pow_mul]
    rw [← pow_three, ← pow_mul, ← pow_sub_one_mul (pow_pos hp.out.pos _).ne' ζ, z.pow_eq_one, one_mul]
  have c : φ ζ ≠ ζ := fun e => by
    rw [a, ← pow_sub_one_mul (pow_pos hp.out.pos _).ne' ζ, mul_eq_right₀ (z.ne_zero (l3_pos m0)), z.pow_eq_one_iff_dvd] at e
    exact l3_pos f0 (Nat.eq_zero_of_dvd_of_lt e (Nat.sub_lt_sub_right (Nat.one_le_pow _ _ hp.out.pos) (Nat.pow_lt_pow_right hp.out.one_lt (by omega))))
  have c1 : φ (φ ζ) ≠ φ ζ := φ.injective.ne c
  have c2 : ζ ≠ φ (φ ζ) := fun e => φ.injective.ne c1 (b.trans e)
  have r : ∀ k, ![ζ, φ ζ, φ (φ ζ)] k ^ (p ^ (f * 3) - 1) = 1 := fun k => by
    fin_cases k <;> simp [← map_pow, z.pow_eq_one]
  refine ⟨![ζ, φ ζ, φ (φ ζ)], fun k => ?_, fun k => ⟨norm_eq_one_of_pow_eq_one₃ d (r k), fun g u => (mem_fixingSubgroup_iff _).1 u _ ⟨_, d, r k⟩⟩, fun k m n => le_antisymm ?_ (not_lt.1 fun o => ?_)⟩
  · fin_cases k
    exacts [rfl, rfl, b]
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_eq_one_of_pow_eq_one₃ d (r k)).le ((norm_neg _).trans_le (norm_eq_one_of_pow_eq_one₃ d (r m)).le))
  · have e := l1_eq d ((r k).trans (r m).symm) (o.trans_eq (norm_eq_one_of_pow_eq_one₃ d (r m)).symm)
    fin_cases k <;> fin_cases m
    exacts [n rfl, c e.symm, c2 e, c e, n rfl, c1 e.symm, c2 e.symm, c1 e, n rfl]
theorem q2_of (l1 : L1) (l2 : L2) (l3 : L3) : Q2 := by
  intro p hp K _ _ _ p2 p3 hω
  let e : K →ₐ[ℚ_[p]] Qb p := IsAlgClosed.lift
  let _ : Algebra K (Qb p) := e.toRingHom.toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : FiniteDimensional ℚ_[p] e.fieldRange := e.equivFieldRange.toLinearEquiv.finiteDimensional
  have hG : ∀ z, IsFixedBySubgroup₅ e.fieldRange.fixingSubgroup z ↔ ∃ c, algebraMap K (Qb p) c = z := fun z =>
    (IntermediateField.mem_fixedField_iff e.fieldRange.fixingSubgroup z).symm.trans (by rw [InfiniteGalois.fixedField_fixingSubgroup]; rfl)
  obtain ⟨π, πG, u⟩ := l2 p _ e.fieldRange.fixingSubgroup_isOpen
  obtain ⟨⟨φ, hφ⟩, fb, -⟩ := l3 p _ e.fieldRange.fixingSubgroup_isOpen
  replace fb : IsFrobeniusGenerator _ φ := fb
  generalize e.fieldRange.fixingSubgroup = G at hG πG u fb hφ
  have d : ¬ p ∣ 3 := fun o => p3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 o)
  have h : p % 3 = 2 := by
    have h0 : ¬ 3 ∣ p := fun o => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).1 o).symm
    refine by_contra fun n => hω ?_
    obtain ⟨ω, z, -⟩ := l3_mu (p := p) three_ne_zero
    obtain ⟨f, -, s⟩ := fb.2.1
    obtain ⟨c, rfl⟩ := (hG ω).1 (fixed_of_frobenius_and_inertia fb (by
      rw [l3_eq l1 d z.pow_eq_one (s _ (norm_eq_one_of_pow_eq_one₃ d z.pow_eq_one).le), pow_eq_pow_mod _ z.pow_eq_one, Nat.pow_mod, show p % 3 = 1 by omega, one_pow]
      exact pow_one _)
      fun g o => (mem_fixingSubgroup_iff _).1 o.2 _ ⟨_, d, z.pow_eq_one⟩)
    exact ⟨c, z.of_map_of_injective (algebraMap K _).injective⟩
  obtain ⟨z, s, z1, z2⟩ := q2_z l1 fb
  have nI : (PadicInertiaSubgroup₂ p).Normal := ((l1 p).2.2.2.2 _ (by simp)).1
  let L := (IntermediateField.fixedField (G ⊓ PadicInertiaSubgroup₂ p)).toSubfield
  have hL : ∀ x, x ∈ L ↔ IsFixedBySubgroup₅ (G ⊓ PadicInertiaSubgroup₂ p) x := IntermediateField.mem_fixedField_iff _
  have n1 : ∀ c : Qb p, ‖c‖ < 1 → ∀ k m, ‖1 + c * (z k + z m)‖ = 1 := fun c o k m => by
    have : ‖c * (z k + z m)‖ < ‖(1 : Qb p)‖ := by
      rw [mul_add, norm_one]
      exact norm_add_lt_one_padicClosure (by rwa [norm_mul, (z1 k).1, mul_one]) (by rwa [norm_mul, (z1 m).1, mul_one])
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le, norm_one]
  have key : ∀ c, IsFixedBySubgroup₅ G c → ‖c‖ < 1 → (¬ ∃ x ∈ L, x ^ p = cr fun k => z k + c * z k ^ 2) → ∃ c : K × K × K, IsFullCubic p (cb c) := fun c cG o n => by
    have ai : Function.Injective fun k => z k + c * z k ^ 2 := fun k m e => by_contra fun n => by
      have : (z k - z m) * (1 + c * (z k + z m)) = 0 := by
        simp only at e
        linear_combination e
      simpa [n1 c o, z2 k m n] using congrArg norm this
    have ha : ∀ k, (fun k => z k + c * z k ^ 2) k ∈ L := fun k => (hL _).2 fun g o => by simp [cG g o.1, (z1 k).2 g o.2]
    have sa : ∀ k, φ ((fun k => z k + c * z k ^ 2) k) = (fun k => z k + c * z k ^ 2) (k + 1) := fun k => by simp [cG φ hφ, s]
    generalize (fun k => z k + c * z k ^ 2) = a at ai ha sa n
    have s0 : φ (a 0) = a 1 := sa 0
    have s1 : φ (a 1) = a 2 := sa 1
    have s2 : φ (a 2) = a 0 := sa 2
    obtain ⟨c1, e1⟩ := (hG (-(a 0 + a 1 + a 2))).1 (fixed_of_frobenius_and_inertia fb (by simp only [map_neg, map_add, s0, s1, s2]; ring) ((hL _).1 (neg_mem (add_mem (add_mem (ha 0) (ha 1)) (ha 2)))))
    obtain ⟨c2, e2⟩ := (hG (a 0 * a 1 + a 1 * a 2 + a 2 * a 0)).1 (fixed_of_frobenius_and_inertia fb (by simp only [map_mul, map_add, s0, s1, s2]; ring)
      ((hL _).1 (add_mem (add_mem (mul_mem (ha 0) (ha 1)) (mul_mem (ha 1) (ha 2))) (mul_mem (ha 2) (ha 0)))))
    obtain ⟨c3, e3⟩ := (hG (-(a 0 * a 1 * a 2))).1 (fixed_of_frobenius_and_inertia fb (by simp only [map_neg, map_mul, s0, s1, s2]; ring) ((hL _).1 (neg_mem (mul_mem (mul_mem (ha 0) (ha 1)) (ha 2)))))
    refine ⟨(c1, c2, c3), q2_gen h (hp.out.odd_of_ne_two p2) L φ (fun x m => (hL _).2 fun g o => ?_) (fun c => (hL _).2 fun g o => (hG _).2 ⟨c, rfl⟩ g o.1) (fun c => (hG _).2 ⟨c, rfl⟩ φ hφ) ha ai sa ?_ n⟩
    · simpa using congrArg φ ((hL _).1 m (φ⁻¹ * g * φ) ⟨G.mul_mem (G.mul_mem (G.inv_mem hφ) o.1) hφ, nI.conj_mem' _ o.2 _⟩)
    · simp only [cb, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, e1, e2, e3, Fin.prod_univ_three, map_neg, map_add, map_mul]
      ring
  by_contra n
  obtain ⟨x, x1, x2⟩ := by_contra fun m => n (key 0 (fun g _ => map_zero g) (by simp) m)
  obtain ⟨y, y1, y2⟩ := by_contra fun m => n (key π πG u.2.2.1 m)
  refine norm_pow_sub_one_ne_norm_uniformizer u ((hL _).1 (div_mem y1 x1)) ?_
  have d1 := norm_ne_zero_iff.1 ((z2 1 0 (by decide)).trans_ne one_ne_zero)
  have d2 := norm_ne_zero_iff.1 ((z2 2 0 (by decide)).trans_ne one_ne_zero)
  have d3 := norm_ne_zero_iff.1 ((n1 π u.2.2.1 1 0).trans_ne one_ne_zero)
  have r : (y / x) ^ p - 1 = π * (z 2 - z 1) / (1 + π * (z 1 + z 0)) := by
    rw [div_pow, x2, y2, cr, cr, show z 1 + π * z 1 ^ 2 - (z 0 + π * z 0 ^ 2) = (z 1 - z 0) * (1 + π * (z 1 + z 0)) by ring]
    simp only [zero_mul, add_zero]
    field_simp
    ring
  rw [r, norm_div, norm_mul, n1 π u.2.2.1, z2 2 1 (by decide), mul_one, div_one]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
