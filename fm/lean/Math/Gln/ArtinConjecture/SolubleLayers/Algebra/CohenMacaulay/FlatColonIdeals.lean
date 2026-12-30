import Mathlib
namespace ArtinSoluble.FlatColon
open IsLocalRing Polynomial
variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C] [Module.Flat A C] {I J : Ideal A}

theorem mem {a : A} (h : ∀ x, a * x ∈ I → x ∈ J) {y : C} (k : algebraMap A C a * y ∈ I.map (algebraMap A C)) : y ∈ J.map (algebraMap A C) := by
  have z (I : Ideal A) (y : C) : y ∈ I.map (algebraMap A C) ↔ y ⊗ₜ[A] (1 : A ⧸ I) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot C I).injective]; rfl
  let f := LinearMap.toSpanSingleton A (A ⧸ I) (a • 1)
  have inj := Module.Flat.lTensor_preserves_injective_linearMap (M := C) _ (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ f le_rfl le_rfl))
  refine Ideal.map_mono (I := LinearMap.ker f) (fun x (e : Ideal.Quotient.mk I (x * (a * 1)) = 0) => h x ?_) ((z _ _).2 (inj ?_))
  · rwa [Ideal.Quotient.eq_zero_iff_mem, mul_one, mul_comm] at e
  · change y ⊗ₜ[A] ((1 : A) • a • (1 : A ⧸ I)) = 0
    rwa [one_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, ← z]

theorem prime (h : I.IsPrime) {a : A} (n : a ∉ I) {y : C} : algebraMap A C a * y ∈ I.map (algebraMap A C) → y ∈ I.map (algebraMap A C) :=
  mem fun _ m => (h.mem_or_mem m).resolve_left n

variable [IsLocalRing A]

theorem eval_one_mem {P Q : A[X]} {n : ℕ} (hP : P.map (residue A) = (1 - X) ^ n) (hn : P.natDegree ≤ n) {N : Ideal A[X]} (ne : N ≠ ⊤)
    (a : P ∈ N) (b : Q ∈ N) : Q.eval 1 ∈ maximalIdeal A := by
  obtain ⟨M, hM, le⟩ := N.exists_le_maximal ne
  have : IsUnit (P.coeff n) := by
    have := coeff_pow_of_natDegree_le (m := n) (show (1 - X : (ResidueField A)[X]).natDegree ≤ 1 by compute_degree)
    rw [mul_one] at this
    rw [← residue_ne_zero_iff_isUnit, ← coeff_map, hP, this]; simp [coeff_one]
  have int := (monic_C_mul_of_mul_leadingCoeff_eq_one (p := P) (b := ↑this.unit⁻¹)
    (by rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero hn this.ne_zero]; exact this.val_inv_mul)).quotient_isIntegral (M.mul_mem_left _ (le a))
  have := (Ideal.bot_quotient_isMaximal_iff M).2 hM
  have e := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ int ⊥)
  have k : RingHom.ker (mapRingHom (residue A)) ≤ M := by
    rw [ker_mapRingHom, ker_residue, Ideal.map_le_iff_le_comap, ← e]; exact fun x m => (Ideal.Quotient.eq_zero_iff_mem (I := M)).1 m
  have x : 1 - X ∈ M := hM.isPrime.mem_of_pow_mem n ((M.sub_mem_iff_right (le a)).1 (k (by simp [hP])))
  exact e.le (Ideal.Quotient.eq_zero_iff_mem.2 ((M.sub_mem_iff_right (le b)).1 (M.mem_of_dvd X_sub_C_dvd_sub_C_eval (by simpa using M.neg_mem x))))

variable [IsNoetherianRing A] [IsLocalRing C] [IsNoetherianRing C] (ne : (maximalIdeal A).map (algebraMap A C) ≠ ⊤) {c : C}
  (hc : ∀ y, c * y ∈ (maximalIdeal A).map (algebraMap A C) → y ∈ (maximalIdeal A).map (algebraMap A C))
include ne hc

theorem regular {y : C} (h : c * y ∈ I.map (algebraMap A C)) : y ∈ I.map (algebraMap A C) := by
  have key (n : ℕ) (J : Ideal A) (le : I ≤ J) (pw : maximalIdeal A ^ n ≤ J) : y ∈ J.map (algebraMap A C) := by
    induction n generalizing J with
    | zero => exact Ideal.map_mono pw (by simp [Ideal.map_top])
    | succ n ih =>
    induction J using IsNoetherian.induction with | hgt J big
    by_cases k : maximalIdeal A ^ n ≤ J
    · exact ih J le k
    obtain ⟨a, a1, a2⟩ := SetLike.not_le_iff_exists.1 k
    have := big (Ideal.span {a} ⊔ J) (right_lt_sup.2 (by simpa)) (le_sup_of_le_right le) (le_sup_of_le_right pw)
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton_sup] at this
    obtain ⟨z, w, hw, rfl⟩ := this
    refine add_mem (Ideal.map_mono pw ?_) hw
    rw [pow_succ', Ideal.map_mul]
    refine Ideal.mul_mem_mul (hc _ (mem (I := J) (J := maximalIdeal A) (a := a) (fun x m u => a2 ((Ideal.mul_unit_mem_iff_mem J u).1 m)) ?_)) (Ideal.mem_map_of_mem _ a1)
    convert sub_mem (Ideal.map_mono le h) (Ideal.mul_mem_left _ c hw) using 1; ring
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ ne).le ((Submodule.mem_iInf _).2 fun n => ?_))
  have := key n _ le_sup_left le_sup_right
  rw [Ideal.map_sup, Ideal.map_pow, sup_comm] at this
  rw [Ideal.smul_top_eq_map]; exact Ideal.mem_quotient_iff_mem_sup.2 this

theorem mem_of_fibre (I : Ideal A) [hI : I.IsPrime] {θ : C} (h : ∀ 𝔮 : Ideal C, 𝔮.IsPrime → 𝔮.comap (algebraMap A C) = I →
    ∃ s ∉ 𝔮, s * θ ∈ I.map (algebraMap A C) ⊔ .span {c}) : ∃ z, θ - z * c ∈ I.map (algebraMap A C) := by
  by_contra n
  obtain ⟨q, pr, le, dis⟩ := Ideal.exists_le_prime_disjoint (Submodule.comap (LinearMap.mulRight C θ) (I.map (algebraMap A C) ⊔ Ideal.span {c}))
    (I.primeCompl.map (algebraMap A C)) (Set.disjoint_right.2 (by
      rintro _ ⟨a, ha, rfl⟩ (m : algebraMap A C a * θ ∈ I.map (algebraMap A C) ⊔ .span {c})
      rw [sup_comm, Ideal.mem_span_singleton_sup] at m
      obtain ⟨z, w, hw, e⟩ := m
      have := regular ne hc (I := .span {a} ⊔ I) (y := z)
      simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton_sup] at this
      obtain ⟨z, v, hv, rfl⟩ := this ⟨θ, -w, neg_mem hw, by linear_combination -e⟩
      exact n ⟨z, prime hI ha (by convert add_mem hw (Ideal.mul_mem_left _ c hv) using 1; linear_combination -e)⟩))
  obtain ⟨s, a, b⟩ := h q pr (le_antisymm (fun a m => by_contra fun k => Set.disjoint_left.1 dis m ⟨a, k, rfl⟩)
    fun a m => le (Ideal.mem_sup_left (Ideal.mul_mem_right θ _ (Ideal.mem_map_of_mem _ m))))
  exact a (le b)

end ArtinSoluble.FlatColon
