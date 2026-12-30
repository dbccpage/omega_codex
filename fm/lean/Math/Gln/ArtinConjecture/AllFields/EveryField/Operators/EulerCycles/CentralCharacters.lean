import Mathlib
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio
variable {Z O D M κ J : Type} [CommGroup Z] [CommRing O] [IsDomain O]

theorem exists_split [CharZero O] (H : Subgroup Z) [H.FiniteIndex] (ω : Z →* Oˣ) (root : ∃ z : O, IsPrimitiveRoot z H.index) :
    ∃ (κ B : Type) (_ : Fintype κ) (_ : Fintype B) (z : B → Z) (c : κ → B → O) (ω' : κ → Z →* Oˣ), ∃ n ≠ 0, ∀ g : Z → O, (∀ u ∈ H, ∀ z, g (u * z) = ω u * g z) →
      (∀ k u, ∑ b, c k b * g (z b * u) = ω' k u * ∑ b, c k b * g (z b)) ∧ ∑ k, ∑ b, c k b * g (z b) = n * g 1 := by
  have : NeZero H.index := ⟨Subgroup.FiniteIndex.index_ne_zero⟩
  have : HasEnoughRootsOfUnity O H.index := ⟨root, inferInstance⟩
  have : HasEnoughRootsOfUnity O (Monoid.exponent (Z ⧸ H)) := .of_dvd O (n := H.index) Group.exponent_dvd_nat_card
  let _ := Fintype.ofFinite (Z ⧸ H)
  let _ := Fintype.ofFinite (Z ⧸ H →* Oˣ)
  refine ⟨Z ⧸ H →* Oˣ, Z ⧸ H, inferInstance, inferInstance, (·.out), fun k b => (k b⁻¹).val * (ω b.out)⁻¹.val, fun k => k.comp (QuotientGroup.mk' H) * ω,
    Fintype.card (Z ⧸ H →* Oˣ), by simp, fun g inv => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : Z ⧸ H → O, ∀ z, g z = ω z * f z := ⟨fun b => (ω b.out)⁻¹.val * g b.out, fun z => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul H z
    simp only [e, mul_comm z, inv u u.2]
    simp [mul_assoc]⟩
  simp only [hf, map_mul, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, QuotientGroup.mk_mul, QuotientGroup.out_eq']
  refine ⟨fun k u => ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Fintype.sum_equiv (.mulRight (u : Z ⧸ H)) _ _ fun b => ?_
    have : (k b⁻¹).val = k u * k (b * u)⁻¹ := by simp
    simp only [this, MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply, QuotientGroup.mk'_apply, Equiv.coe_mulRight]
    ring
  rw [Finset.sum_comm, Fintype.sum_eq_single 1 fun b n => ?_]
  · simp
  obtain ⟨k, hk⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ O (inv_ne_one.2 n)
  rw [← Finset.sum_mul]
  exact mul_eq_zero_of_left (sum_hom_units_eq_zero ((Units.coeHom O).comp (MonoidHom.eval b⁻¹)) fun e => hk (Units.ext (DFunLike.congr_fun e k))) _

variable [CommRing D] [IsDomain D] [Algebra D O] [FaithfulSMul D O] [Fintype κ]

variable (D) in
theorem exists_form {x : O} (h : x ≠ 0) : ∃ ℓ : O →ₗ[D] FractionRing D, ℓ x ≠ 0 := by
  let _ := FractionRing.liftAlgebra D (FractionRing O)
  obtain ⟨ℓ, n⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff (FractionRing D) (algebraMap O (FractionRing O) x)).1 (by simpa))
  exact ⟨ℓ.restrictScalars D ∘ₗ (IsScalarTower.toAlgHom D O _).toLinearMap, n⟩

theorem exists_ratio {R : M → D → D → Prop} (zero : ∀ q b, R q 0 b → b = 0) (uniq : ∀ q a b a' b', R q a b → R q a' b' → a * b' = b * a')
    (o : M) {θ : M → O} {m : J → D} {j₀} (m0 : m j₀ ≠ 0) {l : κ → O} (l0 : ∀ k, l k ≠ 0) {V : κ → M → J → O} {Y : κ → M → J → D}
    (hY : ∀ k q j, algebraMap D O (Y k q j) = l k * V k q j) (hV : ∀ q j, ∑ k, V k q j = m j • θ q)
    (key : ∀ c : κ → D, (∀ q j, m j₀ * ∑ k, c k * Y k q j = m j * ∑ k, c k * Y k q j₀) → ∀ q, R q (∑ k, c k * Y k o j₀) (∑ k, c k * Y k q j₀)) :
    θ = 0 ∨ ∃ W : M → D, θ o ≠ 0 ∧ W o ≠ 0 ∧ ∀ q, R q (W o) (W q) ∧ W o • θ q = W q • θ o := by
  choose u hu using fun k => Finset.dvd_prod_of_mem l (Finset.mem_univ k)
  have L0 : ∏ k, l k ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => l0 k
  generalize ∏ k, l k = L at hu L0
  have main (ℓ : O →ₗ[D] FractionRing D) : ∃ W : M → D, ∃ d ≠ 0, (∀ q, R q (W o) (W q)) ∧ ∀ q, algebraMap D _ (W q) = d * ℓ (L * θ q) := by
    obtain ⟨d, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors D) fun k => ℓ (u k)
    choose c hc using h
    have e q j : algebraMap D _ (∑ k, c k * Y k q j) = algebraMap D _ (d * m j) * ℓ (L * θ q) := by
      rw [← Algebra.smul_def, mul_smul, ← map_smul, ← mul_smul_comm, ← hV, Finset.mul_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hu k, mul_right_comm, ← hY, ← Algebra.smul_def, map_smul, smul_comm, ← hc, Algebra.smul_def, mul_comm, map_mul]
    exact ⟨fun q => ∑ k, c k * Y k q j₀, _, by simp [m0], key c fun q j => IsFractionRing.injective D (FractionRing D) (by simp only [map_mul, e]; ring), (e · j₀)⟩
  choose W d d0 r e using main
  have sep {x : O} (h : ∀ ℓ : O →ₗ[D] FractionRing D, ℓ (L * x) = 0) : x = 0 := by_contra fun n => (exists_form D (mul_ne_zero L0 n)).elim fun ℓ n => n (h ℓ)
  refine (eq_or_ne (θ o) 0).imp (fun z => funext fun q => sep fun ℓ => ?_) fun n => ?_
  · have : W ℓ o = 0 := by simpa [z] using e ℓ o
    simpa [zero q _ (this ▸ r ℓ q), d0] using e ℓ q
  obtain ⟨ℓ, h⟩ := exists_form D (mul_ne_zero L0 n)
  refine ⟨W ℓ, n, fun z => h (by simpa [z, d0] using e ℓ o), fun q => ⟨r ℓ q, sub_eq_zero.1 (sep fun ℓ' => mul_left_cancel₀ (d0 ℓ') ?_)⟩⟩
  have := congrArg (algebraMap D (FractionRing D)) (uniq q _ _ _ _ (r ℓ q) (r ℓ' q))
  simp only [map_mul, e ℓ'] at this
  simp only [mul_sub L, mul_smul_comm _ L, map_sub, map_smul]
  simp only [Algebra.smul_def]
  linear_combination this

theorem mem_range_of_pow {R : Type} [Field R] (ι : ℂ →+* R) {x : R} {n : ℕ} (h : n ≠ 0) {c} (e : x ^ n = ι c) : x ∈ ι.range :=
  (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C c)).mem_range_of_isRoot (Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero h) c) (by simp [e])

theorem exists_complex {R : Type} [Field R] (ι : ℂ →+* R) (χ : Z →* R) (h : ∀ z, χ z ∈ ι.range) : ∃ ξ : Z →* ℂ, ∀ z, ι (ξ z) = χ z := by
  choose f h using h
  exact ⟨⟨⟨f, ι.injective (by simp [h])⟩, fun _ _ => ι.injective (by simp [h])⟩, h⟩

end ArtinAllFields.EF.Op.EulerCycleRatio
