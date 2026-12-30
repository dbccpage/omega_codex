import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Kronecker.RootsOfMonomials
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.K
open Finset ChamberAlternants
variable {n : ℕ} {Ω : Type*} [Field Ω] [Algebra (WeightLaurentPolynomials n) Ω] [FaithfulSMul (WeightLaurentPolynomials n) Ω]
theorem le_one {x : ℝ} (h : ∀ r : ℝ, 1 < r → ∃ C : ℝ, ∀ m : ℕ, x ^ m ≤ C * r ^ m) : x ≤ 1 := by
  by_contra! c
  obtain ⟨r, r1, rx⟩ := exists_between c
  obtain ⟨C, hC⟩ := h r r1
  have r0 : 0 < r := by linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C ((one_lt_div r0).2 rx)
  rw [div_pow, lt_div_iff₀ (pow_pos r0 m)] at hm
  exact absurd (hC m) hm.not_ge
theorem exists_pow_eq_monomial_of_subexponential [Algebra.IsAlgebraic (WeightLaurentPolynomials n) Ω] [IsAlgClosed Ω] {β c : Ω} (b0 : β ≠ 0) (c0 : c ≠ 0) (G : ℕ → WeightLaurentPolynomials n) (s : Finset ℕ) (q : ℕ → Ω)
    (occ : ∀ m, c * β ^ m = ∑ r ∈ s, q r * algebraMap _ Ω (G (m + r)))
    (sub : ∀ e : WeightLaurentPolynomials n →+* ℂ, (∀ a, ‖e (tm a)‖ = 1) → ∀ r : ℝ, 1 < r → ∃ C : ℝ, ∀ m, ‖e (G m)‖ ≤ C * r ^ m) :
    ∃ M ≠ 0, ∃ a : WeightLattice n, β ^ M = algebraMap _ Ω (tm a) := by
  have oc : ∀ m, β ^ m = ∑ r ∈ s, G (m + r) • (q r / c) := fun m => by
    refine mul_left_cancel₀ c0 ?_
    rw [occ, mul_sum]; exact sum_congr rfl fun r _ => by rw [Algebra.smul_def]; field_simp
  refine exists_pow_eq_monomial_kronecker b0 ?_ fun χ u => le_one fun r r1 => ?_
  · refine .of_mem_of_fg (Algebra.adjoin (WeightLaurentPolynomials n) {β}) ?_ _ (Algebra.self_mem_adjoin_singleton _ _)
    refine Submodule.FG.of_le (T := Submodule.span (WeightLaurentPolynomials n) (s.image fun r => q r / c : Finset Ω)) ⟨_, rfl⟩ ?_
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro x hx
    obtain ⟨m, rfl⟩ := Submonoid.mem_closure_singleton.1 hx
    rw [oc]
    exact Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ (Submodule.subset_span (mem_coe.2 (mem_image_of_mem _ hr)))
  · obtain ⟨C, hC⟩ := sub (χ.comp (algebraMap _ Ω)) u r r1
    refine ⟨∑ k ∈ s, C * r ^ k * ‖χ (q k / c)‖, fun m => ?_⟩
    rw [← norm_pow, ← map_pow, oc, map_sum, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [Algebra.smul_def, map_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hC (m + k)) (norm_nonneg _)).trans_eq (by ring)
theorem map_tm_eq_prod_zpow {L : Type*} [Field L] (φ : WeightLaurentPolynomials n →+* L) (a : WeightLattice n) : φ (tm a) = ∏ i, φ (tm (Pi.single i 1)) ^ a i := by
  let c : Multiplicative (WeightLattice n) →* L := ⟨⟨fun a => φ (tm a.toAdd), by simp [monomial_zero_weight]⟩, fun x y => by simp [monomial_add_weight]⟩
  have : Multiplicative.ofAdd a = ∏ i, Multiplicative.ofAdd (Pi.single i 1 : WeightLattice n) ^ a i := by
    simp only [← ofAdd_zsmul, ← ofAdd_sum]; congr 1; ext j; simp [Pi.single_apply]
  show c (.ofAdd a) = _
  rw [this, map_prod]; exact prod_congr rfl fun i _ => map_zpow c _ _
theorem perm [IsAlgClosed Ω] (τ : Fin n → Ω) (h : ∀ i, ∃ M ≠ 0, ∃ a : WeightLattice n, τ i ^ M = algebraMap _ Ω (tm a))
    (hs : ∑ i, τ i = ∑ i, algebraMap (WeightLaurentPolynomials n) Ω (tm (Pi.single i 1))) :
    ∃ w : Equiv.Perm (Fin n), ∀ i, τ (w i) = algebraMap (WeightLaurentPolynomials n) Ω (tm (Pi.single i 1)) := by
  obtain ⟨M, M0, a, ha⟩ : ∃ M ≠ 0, ∃ a : Fin n → WeightLattice n, ∀ i, τ i ^ M = algebraMap _ Ω (tm (a i)) := by
    choose m m0 a ha using h
    refine ⟨∏ i, m i, prod_ne_zero_iff.2 fun i _ => m0 i, fun i => (∏ j ∈ univ.erase i, m j) • a i, fun i => ?_⟩
    rw [← mul_prod_erase _ _ (mem_univ i), pow_mul, ha, ← map_pow, monomial_pow_eq]
  choose s hM using fun i => IsAlgClosed.exists_pow_nat_eq (algebraMap (WeightLaurentPolynomials n) Ω (tm (Pi.single i 1))) (Nat.pos_of_ne_zero M0)
  have t0 : ∀ a : WeightLattice n, algebraMap (WeightLaurentPolynomials n) Ω (tm a) ≠ 0 := fun a => ((isUnit_monomial a).map _).ne_zero
  have s0 : ∀ i, s i ≠ 0 := fun i e => t0 _ (by rw [← hM i, e, zero_pow M0])
  let c : Multiplicative (WeightLattice n) →* Ω := ⟨⟨fun a => ∏ i, s i ^ a.toAdd i, by simp⟩, fun x y => by
    simp [zpow_add₀ (s0 _), Finset.prod_mul_distrib]⟩
  have cM : ∀ a : WeightLattice n, c (.ofAdd a) ^ M = algebraMap _ Ω (tm a) := fun a => by
    rw [map_tm_eq_prod_zpow, show c (.ofAdd a) = ∏ i, s i ^ a i from rfl, ← prod_pow]
    exact prod_congr rfl fun i _ => by rw [← hM, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  let O := integralClosure ℤ Ω
  let B := AddMonoidAlgebra O (WeightLattice n)
  let θ : B →ₐ[O] Ω := AddMonoidAlgebra.lift O Ω (WeightLattice n) c
  have θs : ∀ a (r : O), θ (.single a r) = r * c (.ofAdd a) := fun a r => AddMonoidAlgebra.lift_single c a r
  let j : WeightLaurentPolynomials n →+* B := (AddMonoidAlgebra.mapRingHom _ (Int.castRingHom O)).comp (mp (sc n M))
  have jt : ∀ a, j (tm a) = AddMonoidAlgebra.single a 1 ^ M := fun a => by
    simp [j, map_term_addMonoidHom, AddMonoidAlgebra.single_pow, sc_ap]; simp [tm]
  have θj : ∀ f, θ (j f) = algebraMap _ Ω f := fun f => by
    rw [eq_sum f]; simp only [map_sum, map_mul, map_intCast, jt, map_pow, θs, OneMemClass.coe_one, one_mul, cM]
  let := j.toAlgebra
  have : Algebra.IsIntegral (WeightLaurentPolynomials n) B := ⟨fun x => by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact isIntegral_zero
    | add x y p q => exact p.add q
    | single a r =>
      have : (AddMonoidAlgebra.single a r : B) = algebraMap O B r * .single a 1 := by simp [B, AddMonoidAlgebra.single_mul_single]
      rw [this]
      refine .mul (IsIntegral.tower_top (R := ℤ) ((integralClosure.isIntegral r).map (algebraMap O B).toIntAlgHom)) (.of_pow (Nat.pos_of_ne_zero M0) ?_)
      rw [← jt]; exact isIntegral_algebraMap⟩
  have inj : Function.Injective θ := by
    rw [RingHom.injective_iff_ker_eq_bot]
    refine Ideal.eq_bot_of_comap_eq_bot (R := WeightLaurentPolynomials n) (eq_bot_iff.2 fun f hf => ?_)
    have : θ (j f) = 0 := hf
    rw [θj] at this; simpa using this
  have c0 : ∀ a, c a ≠ 0 := fun a => ((Group.isUnit a).map c).ne_zero
  let ζ : Fin n → O := fun i => ⟨τ i / c (.ofAdd (a i)), .of_pow (Nat.pos_of_ne_zero M0) (by rw [div_pow, ha, cM, div_self (t0 _)]; exact isIntegral_one)⟩
  have hζ : ∀ i, ζ i * c (.ofAdd (a i)) = τ i := fun i => div_mul_cancel₀ _ (c0 _)
  let e : Fin n → WeightLattice n := fun i => M • Pi.single i 1
  have ce : ∀ i, c (.ofAdd (e i)) = algebraMap (WeightLaurentPolynomials n) Ω (tm (Pi.single i 1)) := fun i => by rw [ofAdd_nsmul, map_pow, cM]
  have ei : Function.Injective e := fun i k h => by
    by_contra d; have := congrFun h i; simp [e, d, M0] at this
  have E : ∑ i, (AddMonoidAlgebra.single (a i) (ζ i) : B) = ∑ i, .single (e i) 1 := inj (by
    simp only [map_sum, θs, hζ, OneMemClass.coe_one, one_mul, ce, hs])
  have co : ∀ k, ∑ i with a i = e k, ζ i = 1 := fun k => by
    have := congrArg (fun f : B => f.coeff (e k)) E
    simpa [B, Finsupp.single_apply, ei.eq_iff, sum_filter] using this
  choose w hw using fun k => (nonempty_of_sum_ne_zero ((co k).trans_ne one_ne_zero)).imp fun i h => (mem_filter.1 h).2
  have wi : Function.Injective w := fun i k h => ei (by rw [← hw, h, hw])
  refine ⟨.ofBijective w wi.bijective_of_finite, fun k => ?_⟩
  have := co k
  rw [sum_eq_single_of_mem (w k) (mem_filter.2 ⟨mem_univ _, hw k⟩) fun i hi d => by
    obtain ⟨l, rfl⟩ := wi.bijective_of_finite.2 i
    exact absurd (congrArg w (ei ((hw l).symm.trans (mem_filter.1 hi).2))) d] at this
  show τ (w k) = _
  rw [← hζ, this, hw, ce, OneMemClass.coe_one, one_mul]
end UnramifiedPlaces.BasedRingRigidity.K
