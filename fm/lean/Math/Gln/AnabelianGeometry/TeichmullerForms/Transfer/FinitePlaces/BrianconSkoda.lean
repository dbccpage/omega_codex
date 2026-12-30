import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Flatness

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
namespace AndreFlatness

theorem sum_pow_sub_mem {R ι : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {I : Ideal R} (s : Finset ι)
    {a : ι → R} (ha : ∀ i, a i ∈ I) :
    (∑ i ∈ s, a i) ^ ℓ - ∑ i ∈ s, a i ^ ℓ ∈ Ideal.span {(ℓ : R)} * I ^ ℓ := by
  classical
  induction s using Finset.induction with
  | empty => simp [hℓ.ne_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_pow_prime_eq hℓ, add_assoc, add_sub_add_left_eq_sub,
      add_sub_right_comm, Finset.mul_sum (Finset.Ioo 0 ℓ)]
    refine add_mem ih (sum_mem fun k hk => ?_)
    rw [Finset.mem_Ioo] at hk
    have := Ideal.mul_mem_mul (Ideal.pow_mem_pow (ha i) (k - 1 + 1))
      (Ideal.pow_mem_pow (sum_mem fun j (_ : j ∈ s) => ha j) (ℓ - k - 1 + 1))
    rw [← pow_add, show k - 1 + 1 + (ℓ - k - 1 + 1) = ℓ by omega] at this
    convert Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (ℓ : R))
      (Ideal.mul_mem_right ((ℓ.choose k / ℓ : ℕ) : R) _ this) using 1
    ring

section
variable {A P : Type} [CommRing A] [CommRing P] [Algebra A P] {ℓ : ℕ} {ϖ : A}

theorem Model.exists_mem_of_pow_mem (hA : IsPreperfectoid ℓ ϖ) (hP : IsPreperfectoid ℓ (algebraMap A P ϖ))
    {I I' J : Ideal A} {N : ℕ} (hN : ϖ ^ N ∈ J) (hJ : Ideal.span {(ℓ : A)} * I ^ ℓ ≤ J)
    (hI' : ∀ a ∈ I, a ^ ℓ ∈ J → a ∈ I') (M : Model ℓ ϖ P) :
    ∃ (M' : Model ℓ ϖ P) (φ : M.C →ₐ[A] M'.C), (∀ x, M'.π (φ x) = M.π x) ∧
      ∀ b ∈ I.map (algebraMap A M.C), b ^ ℓ ∈ J.map (algebraMap A M.C) →
        φ b ∈ I'.map (algebraMap A M'.C) := by
  obtain ⟨M', φ, e, h⟩ := M.exists_frobenius hP
  refine ⟨M', φ, e, fun b hb hbJ => ?_⟩
  obtain ⟨n, c, m', rfl⟩ := Submodule.mem_span_set'.1 hb
  choose m hm hm' using fun i => (m' i).2
  simp only [← hm', smul_eq_mul, mul_comm (c _)] at hbJ ⊢
  have hℓm : ∀ i, (ℓ : A) * m i ^ ℓ ∈ J := fun i =>
    hJ (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.pow_mem_pow (hm i) _))
  have hc := M.isFlatMod.mem_span hN (fun (_ : Unit) i => m i ^ ℓ) (c := fun i => c i ^ ℓ) fun _ => by
    have le := Ideal.map_mono (f := algebraMap A M.C) hJ
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast] at le
    simpa [mul_pow] using sub_mem hbJ (le (sum_pow_sub_mem hA.prime .univ fun i =>
      Ideal.mul_mem_right (c i) _ (Ideal.mem_map_of_mem _ (hm i))))
  obtain ⟨u, hu, hmu⟩ : ∃ u : Fin n → M.C, (∀ i, (ℓ : M.C) ∣ c i ^ ℓ - u i ^ ℓ) ∧
      ∑ i, algebraMap A M.C (m i) * u i ∈ I'.map (algebraMap A M.C) := by
    refine Submodule.span_induction (p := fun (y : Fin n → M.C) _ => ∃ u : Fin n → M.C,
      (∀ i, (ℓ : M.C) ∣ y i - u i ^ ℓ) ∧ ∑ i, algebraMap A M.C (m i) * u i ∈ I'.map (algebraMap A M.C))
      ?_ ⟨0, by simp [hA.prime.ne_zero]⟩ ?_ ?_ hc
    · rintro _ ⟨a, ha, rfl⟩
      choose α β hα using fun i => hA.surjective (a i)
      have mem := fun i => I.mul_mem_right (α i) (hm i)
      refine ⟨algebraMap A M.C ∘ α, fun i => by simpa using map_dvd (algebraMap A M.C) ⟨_, hα i⟩, ?_⟩
      simp only [Function.comp_apply, ← map_mul, ← map_sum]
      refine Ideal.mem_map_of_mem _ (hI' _ (sum_mem fun i _ => mem i) ?_)
      refine (J.sub_mem_iff_left ((J.sub_mem_iff_right (ha ())).1 ?_)).1
        (hJ (sum_pow_sub_mem hA.prime .univ mem))
      rw [← Finset.sum_sub_distrib]
      exact sum_mem fun i _ => J.mem_of_dvd ⟨β i, by linear_combination m i ^ ℓ * hα i⟩ (hℓm i)
    · rintro y y' - - ⟨u, hu, h⟩ ⟨u', hu', h'⟩
      refine ⟨u + u', fun i => ?_, by simpa [mul_add, Finset.sum_add_distrib] using add_mem h h'⟩
      convert ((hu i).add (hu' i)).sub (dvd_add_pow_sub hA.prime (u i) (u' i)) using 1
      simp only [Pi.add_apply]; ring
    · rintro a y - ⟨u, hu, h⟩
      obtain ⟨α, hα⟩ := M.exists_dvd_sub_pow a
      refine ⟨fun i => u i * α, fun i => ?_, by
        simpa [Finset.sum_mul, mul_assoc] using Ideal.mul_mem_right α _ h⟩
      convert ((hu i).mul_left a).add (hα.mul_left (u i ^ ℓ)) using 1
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [← Submodule.sub_mem_iff_left _ (map_mem_map φ hmu), ← map_sub, ← Finset.sum_sub_distrib, map_sum]
  refine sum_mem fun i _ => Ideal.mem_of_dvd _ ?_ (Ideal.mem_map_of_mem _
    (hI' (m i * ϖ) (I.mul_mem_right _ (hm i)) (by rw [mul_pow, hA.pow_eq, mul_comm]; exact hℓm i)))
  rw [← mul_sub, map_mul, map_mul, φ.commutes]
  exact mul_dvd_mul_left _ (h _ (dvd_sub_pow hA.prime (hu i)))

theorem comap_span_pow_le (θ : A →+* A) (τ : A) (n : ℕ) :
    (Ideal.span {τ}).comap θ ^ n ≤ (Ideal.span {τ ^ n}).comap θ := by
  rw [← Ideal.span_singleton_pow]
  exact Ideal.le_comap_pow θ n

theorem Model.mem_map_comap (hA : IsPreperfectoid ℓ ϖ) (hP : IsPreperfectoid ℓ (algebraMap A P ϖ))
    {θ : A →+* A} (hθ : θ ϖ = ϖ) {τ : A} (hτ : τ ∣ ϖ) (M : Model ℓ ϖ P) {n k : ℕ} {b : M.C}
    (hb : b ^ ℓ ^ n ∈ ((Ideal.span {τ ^ k}).comap θ).map (algebraMap A M.C) ^ ℓ ^ n) :
    M.π b ∈ ((Ideal.span {τ ^ k}).comap θ).map (algebraMap A P) := by
  obtain ⟨M', φ, e, h⟩ := M.exists_root_mem (fun k => (Ideal.span {τ ^ k}).comap θ) (by simp)
    (fun a b h => Ideal.comap_mono (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)))
    (fun M k => by
      refine M.exists_mem_of_pow_mem hA hP (N := (k + 1) * ℓ) ?_ ?_ ?_
      · rw [Ideal.mem_comap, map_pow, hθ]
        exact Ideal.mem_span_singleton.2 (pow_dvd_pow_of_dvd hτ _)
      · refine Ideal.span_singleton_mul_le_iff.2 fun a ha => Ideal.mem_span_singleton.2 ?_
        rw [map_mul, map_natCast, ← hA.pow_eq, pow_mul, pow_succ', mul_pow]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd hτ _) (Ideal.mem_span_singleton.1 (comap_span_pow_le _ _ _ ha))
      · simp only [Ideal.mem_comap, Ideal.mem_span_singleton, map_pow]
        rintro a ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
        obtain ⟨τ', rfl⟩ := hτ
        rw [h₁] at h₂ ⊢
        obtain ⟨a₃, h₃⟩ := hA.injective (τ' * a₁) ⟨a₂, cancel_pow hA.regular (k * ℓ) (by
          rw [← hA.pow_eq]; linear_combination τ' ^ ((k + 1) * ℓ) * h₂)⟩
        exact ⟨a₃, cancel_pow hA.regular 1 (by linear_combination τ ^ (k + 1) * h₃)⟩) n k
  rw [← e]
  refine map_mem_map _ (h b ?_)
  rw [← Ideal.map_pow] at hb
  rw [pow_mul]
  exact Ideal.map_mono (comap_span_pow_le _ _ _) hb

open Polynomial in
theorem Model.exists_pow_mem (M : Model ℓ ϖ P) {J : Ideal A} {b : P} {E : P[X]} (hE : E.Monic)
    (hb : E.eval b = 0) (hc : ∀ k, E.coeff k ∈ J.map (algebraMap A P) ^ (E.natDegree - k)) :
    ∃ (M' : Model ℓ ϖ P) (w : M'.C), M'.π w = b ∧
      ∀ Q, w ^ Q ∈ J.map (algebraMap A M'.C) ^ (Q - E.natDegree) := by
  have : ∀ k, ∃ e ∈ (J ^ (E.natDegree - k)).map (algebraMap A M.C), M.π e = E.coeff k := fun k =>
    (Ideal.mem_map_iff_of_surjective (M.π : M.C →+* P) M.surjective).1 (by
      rw [Ideal.map_map, M.π.comp_algebraMap, Ideal.map_pow]; exact hc k)
  choose e he hπ using this
  obtain ⟨M', φ, -, w, hw⟩ := M.exists_roots (b := fun _ : Unit => b)
    (fun _ => monic_X_pow_add (degree_sum_fin_lt fun i : Fin E.natDegree => e i)) fun _ => by
      rw [← hb, eval_eq_sum_range, Finset.sum_range_succ, Finset.sum_range, add_comm]
      simp [eval₂_finsetSum, hπ, hE]
  obtain ⟨h₁, h₂⟩ := hw ()
  replace h₂ : w () ^ E.natDegree = -∑ i : Fin E.natDegree, φ (e i) * w () ^ (i : ℕ) :=
    eq_neg_of_add_eq_zero_left (by simpa [eval₂_finsetSum] using h₂)
  refine ⟨M', w (), h₁, fun Q => Nat.strong_induction_on Q fun Q ih => ?_⟩
  rcases le_total Q E.natDegree with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, h₂, neg_mul, Finset.sum_mul]
  refine neg_mem (sum_mem fun i _ => ?_)
  have := Ideal.mul_mem_mul (map_mem_map φ (he i)) (ih (i + j) (by omega))
  rw [Ideal.map_pow, ← pow_add] at this
  rw [mul_assoc, ← pow_add]
  exact Ideal.pow_le_pow_right (by omega) this

end

theorem monomials_floor {R σ : Type} [CommRing R] [Fintype σ] (F : σ → Multiplicative ℚ≥0 →* R)
    (α : σ →₀ ℚ≥0) : ∏ i, F i (.ofAdd 1) ^ ⌊α i⌋₊ ∣ monomials F (.ofAdd α) ∧
      monomials F (.ofAdd α) ∣ ∏ i, F i (.ofAdd 1) ^ (⌊α i⌋₊ + 1) := by
  have mono : ∀ i (a b : ℚ≥0), a ≤ b → F i (.ofAdd a) ∣ F i (.ofAdd b) := fun i a b h => by
    obtain ⟨c, rfl⟩ := exists_add_of_le h
    simp
  rw [show monomials F (.ofAdd α) = ∏ i, F i (.ofAdd (α i)) from
    α.prod_fintype (fun i a => F i (.ofAdd a)) fun _ => map_one _]
  simp only [← map_pow, ← ofAdd_nsmul, nsmul_one]
  exact ⟨Finset.prod_dvd_prod_of_dvd _ _ fun i _ => mono _ _ _ (Nat.floor_le zero_le),
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ => mono _ _ _ (Nat.lt_succ_floor _).le⟩

end AndreFlatness

open AndreFlatness AddMonoidAlgebra in
theorem briancon_skoda {O B σ : Type} [CommRing O] [HasAllRoots O] [CommRing B] [HasAllRoots B]
    [Algebra O B] [Fintype σ] {ℓ N : ℕ} (hℓ : ℓ.Prime) {t π : O} (ht : ∃ k, t ∣ (ℓ : O) ^ k)
    (hπ : ∃ k, t ∣ π ^ k) (f : σ → B) {b : B} {E : Polynomial B} (hE : E.Monic) (hb : E.eval b = 0)
    (hc : ∀ k, E.coeff k ∈
      Ideal.span (insert (algebraMap O B t) (Set.range f)) ^ (N * (E.natDegree - k))) :
    π • b ∈ Ideal.span (insert (algebraMap O B t) (Set.range f)) ^ (N - Fintype.card σ) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := HasAllRoots.exists_root (ℓ : O) ℓ hℓ.pos
  obtain ⟨k₀, hk₀⟩ := ht
  obtain ⟨k₁, hk₁⟩ := hπ
  have ht₀ : t ≠ 0 := ne_zero_of_dvd_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hℓ.ne_zero)) hk₀
  obtain ⟨τ, hτ⟩ := HasAllRoots.exists_root t (ℓ * k₀ + 1) (Nat.succ_pos _)
  have hτϖ : τ ∣ ϖ := by
    have := HasAllRoots.isIntegrallyClosed (B := O)
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff (Nat.add_one_ne_zero (ℓ * k₀)), hτ, pow_succ, pow_mul, hϖ]
    exact hk₀.mul_right _
  obtain ⟨T, hT⟩ := HasAllRoots.exists_powers t
  choose F hF using fun i => HasAllRoots.exists_powers (f i)
  let A := O[σ →₀ ℚ≥0]
  let χ : A →ₐ[O] B := lift O B _ (monomials F)
  let _ : Algebra A B := χ.toRingHom.toAlgebra
  have hχ : ∀ c, algebraMap A B (algebraMap O A c) = algebraMap O B c := χ.commutes
  have hχ' : ∀ α c, algebraMap A B (single α c) = c • monomials F (.ofAdd α) := lift_single _
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ : A →+* A, (∀ c, θ (algebraMap O A c) = algebraMap O A c) ∧
      ∀ a α, (θ a).coeff α = a.coeff α * monomials (fun _ => T) (.ofAdd α) := by
    let θ := lift O A _ (((algebraMap O A : O →* A).comp (monomials fun _ : σ => T)) * of O _)
    refine ⟨θ, θ.commutes, fun a α => ?_⟩
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => rw [map_add, coeff_add, Finsupp.add_apply, ha, ha', ← add_mul]; rfl
    | single β c => by_cases h : β = α <;> simp [θ, A, h]
  have hA : IsPreperfectoid ℓ (algebraMap O A ϖ) := (HasAllRoots.isPreperfectoid hℓ hϖ).addMonoidAlgebra
  have hB : IsPreperfectoid ℓ (algebraMap A B (algebraMap O A ϖ)) :=
    HasAllRoots.isPreperfectoid hℓ (by rw [← map_pow, hA.pow_eq, map_natCast])
  obtain ⟨M₀⟩ := Model.nonempty (ϖ := algebraMap O A ϖ) (R := A) hA (Algebra.ofId A B) fun b =>
    Subring.subset_closure (HasAllRoots.exists_powers b)
  let J : Ideal A := (Ideal.span {algebraMap O A t}).comap θ
  have htJ : algebraMap O A t ∈ J := Ideal.mem_span_singleton.2 (hθ t).symm.dvd
  set I := Ideal.span (insert (algebraMap O B t) (Set.range f))
  have hIJ : I ≤ J.map (algebraMap A B) := by
    refine Ideal.span_le.2 (Set.insert_subset (hχ t ▸ Ideal.mem_map_of_mem _ htJ)
      (Set.forall_mem_range.2 fun i => ?_))
    rw [show f i = algebraMap A B (single (.single i 1) 1) by simp [hχ', hF]]
    refine Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.2 (algebraMap_dvd_iff.2 fun α => ?_))
    rcases eq_or_ne α (.single i 1) with h | h <;> simp [hθ', h, hT]
  obtain ⟨M, w, hw, hQ⟩ := M₀.exists_pow_mem (J := J ^ N) hE hb fun k => by
    rw [Ideal.map_pow, ← pow_mul]
    exact Ideal.pow_right_mono hIJ _ (hc k)
  have e : algebraMap O A τ ^ ((ℓ * k₀ + 1) * N) = algebraMap O A t ^ N := by rw [pow_mul, ← map_pow, hτ]
  have key := M.mem_map_comap hA hB (hθ ϖ) (map_dvd _ hτϖ) (n := k₁ * N * E.natDegree)
    (k := (ℓ * k₀ + 1) * N) (b := algebraMap A M.C (algebraMap O A π) * w) (by
      have h₁ := Ideal.pow_mem_pow (Ideal.mem_map_of_mem (algebraMap A M.C)
        (Ideal.pow_mem_pow (J.mem_of_dvd (map_dvd _ hk₁) htJ) N)) E.natDegree
      simp only [map_pow, ← pow_mul] at h₁
      have h₂ := Ideal.mul_mem_mul (Ideal.pow_mem_of_pow_mem _ h₁ (Nat.lt_pow_self hℓ.one_lt).le)
        (hQ (ℓ ^ (k₁ * N * E.natDegree)))
      rw [← pow_add, ← mul_pow] at h₂
      rw [e]
      exact Ideal.pow_right_mono (Ideal.map_mono (comap_span_pow_le _ _ _)) _
        (Ideal.pow_le_pow_right (by omega) h₂))
  rw [map_mul, M.π.commutes, hw, hχ, ← Algebra.smul_def, e, ← map_pow] at key
  refine Ideal.map_le_iff_le_comap.2 (fun a ha => ?_) key
  rw [← sum_coeff_single a]
  refine Ideal.sum_mem _ fun α _ => ?_
  have h₁ := algebraMap_dvd_iff.1 (Ideal.mem_span_singleton.1 ha) α
  rw [hθ'] at h₁
  replace h₁ := h₁.trans (mul_dvd_mul_left _ (monomials_floor _ α).2)
  rw [hT, Finset.prod_pow_eq_pow_sum] at h₁
  have h₂ : t ^ (N - ∑ i, (⌊α i⌋₊ + 1)) ∣ a.coeff α := by
    rcases le_total N (∑ i, (⌊α i⌋₊ + 1)) with h | h
    · simp [Nat.sub_eq_zero_of_le h]
    · rwa [← pow_sub_mul_pow t h, mul_dvd_mul_iff_right (pow_ne_zero _ ht₀)] at h₁
  have h₃ := Ideal.mul_mem_mul
    (Ideal.mem_of_dvd _ (map_pow (algebraMap O B) t _ ▸ map_dvd (algebraMap O B) h₂)
      (Ideal.pow_mem_pow (I := I) (Ideal.subset_span (.inl rfl)) _))
    (Ideal.mem_of_dvd _ (monomials_floor F α).1 (Ideal.prod_mem_prod fun i _ =>
      Ideal.pow_mem_pow (I := I) (Ideal.subset_span (.inr ⟨i, (hF i).symm⟩)) _))
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add] at h₃
  rw [Ideal.mem_comap, hχ', Algebra.smul_def]
  refine Ideal.pow_le_pow_right ?_ h₃
  rw [Finset.sum_add_distrib, ← Fintype.card_eq_sum_ones]
  omega

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
