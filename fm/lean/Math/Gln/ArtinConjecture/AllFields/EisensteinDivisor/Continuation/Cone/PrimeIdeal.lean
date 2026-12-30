import Mathlib
namespace ArtinAllFields.EisensteinContinuation₃.ConeAux
open MvPolynomial
variable {σ A : Type} [CommRing A]

theorem prime_mul_add [IsDomain A] {b c a d : σ} (hb : b ≠ c) (ha : a ≠ c) (hd : d ≠ c) (ab : a ≠ b)
    (db : d ≠ b) (t : A) (ht : t ≠ 0) : Prime (X b * X c + C t * X a * X d) := by
  classical
  set F : MvPolynomial σ A := X b * X c + C t * X a * X d with hF
  have hv : c ∈ F.vars := by
    by_contra h
    simpa [F, pderiv_X, hb, ha, hd] using pderiv_eq_zero_of_notMem_vars h
  have F0 : F ≠ 0 := fun h => by simp [h] at hv
  have zero : ∀ r ∈ supported A {c}ᶜ, F ∣ r → r = 0 := by
    rintro _ hr ⟨w, rfl⟩
    by_contra h
    refine Set.subset_compl_singleton_iff.1 (mem_supported.1 hr) ?_
    rw [mem_vars_iff_degreeOf_ne_zero] at hv
    rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq F0 (right_ne_zero_of_mul h)]
    omega
  have mX : ∀ {i}, i ≠ c → X i ∈ supported A {c}ᶜ := fun h => X_mem_supported.2 h
  have red : ∀ x, ∃ N : ℕ, ∃ r ∈ supported A {c}ᶜ, ∃ w, X b ^ N * x = r + F * w := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C x => exact ⟨0, C x, Subalgebra.algebraMap_mem _ x, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨N, r, hr, w, e⟩ := hx
      obtain ⟨N', r', hr', w', e'⟩ := hy
      exact ⟨N + N', _, add_mem (mul_mem (pow_mem (mX hb) N') hr) (mul_mem (pow_mem (mX hb) N) hr'),
        X b ^ N' * w + X b ^ N * w', by linear_combination X b ^ N' * e + X b ^ N * e'⟩
    | mul_X x i hx =>
      obtain ⟨N, r, hr, w, e⟩ := hx
      by_cases hi : i = c
      · subst hi
        exact ⟨N + 1, -(r * (C t * X a * X d)), neg_mem (mul_mem hr (mul_mem (mul_mem
          (Subalgebra.algebraMap_mem _ t) (mX ha)) (mX hd))), r + w * X b * X i,
          by linear_combination X b * X i * e - r * hF⟩
      · exact ⟨N, _, mul_mem hr (mX hi), w * X i, by linear_combination X i * e⟩
  have nd : ¬ X b ∣ F := fun h => by
    simpa [F, ab, db, ht] using map_dvd (eval fun i => if i = b then (0 : A) else 1) h
  have can : ∀ {N : ℕ} {x w}, X b ^ N * x = 0 + F * w → F ∣ x := by
    intro N x w e
    obtain ⟨v, rfl⟩ := (X_prime (i := b)).pow_dvd_of_dvd_mul_left N nd ⟨x, by rw [e, zero_add]⟩
    exact ⟨v, mul_left_cancel₀ (pow_ne_zero N (X_ne_zero b)) (by rw [e]; ring)⟩
  refine ⟨F0, fun h => one_ne_zero (zero 1 (one_mem _) h.dvd), ?_⟩
  rintro x y ⟨v, h⟩
  obtain ⟨N, r, hr, w, e⟩ := red x
  obtain ⟨N', r', hr', w', e'⟩ := red y
  rcases mul_eq_zero.1 (zero _ (mul_mem hr hr') ⟨X b ^ N * X b ^ N' * v - w * X b ^ N' * y - r * w', by
    linear_combination X b ^ N * X b ^ N' * h - X b ^ N' * y * e - r * e'⟩) with rfl | rfl
  · exact .inl (can e)
  · exact .inr (can e')

variable (A) in
noncomputable def detF : MvPolynomial (Fin 2 × Fin 2) A := X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)

noncomputable def trF (M : Matrix (Fin 2) (Fin 2) A) : MvPolynomial (Fin 2 × Fin 2) A :=
  C (M 1 1) * X (0, 0) + C (M 0 0) * X (1, 1) - C (M 1 0) * X (0, 1) - C (M 0 1) * X (1, 0)

@[simp] theorem map_detF {K : Type} [CommRing K] (f : A →+* K) : map f (detF A) = detF K := by
  simp [detF]

@[simp] theorem map_trF {K : Type} [CommRing K] (f : A →+* K) (M) : map f (trF M) = trF (M.map f) := by
  simp [trF]

theorem prime_detF [IsDomain A] : Prime (detF A) := by
  simpa [detF, sub_eq_add_neg] using prime_mul_add (σ := Fin 2 × Fin 2) (b := (0, 0)) (c := (1, 1))
    (a := (0, 1)) (d := (1, 0)) (by decide) (by decide) (by decide) (by decide) (by decide) (-1 : A) (by simp)

theorem eq_zero_of_dvd {M} (h : detF A ∣ trF M) : M = 0 := by
  have := fun k => map_dvd (eval fun i => if i = k then (1 : A) else 0) h
  simp [detF, trF, Fin.forall_fin_two] at this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [this]

theorem isPrime_of_isUnit [IsDomain A] (M : Matrix (Fin 2) (Fin 2) A) (h : IsUnit M.det) :
    (Ideal.span {detF A, trF M}).IsPrime := by
  obtain ⟨e, he⟩ := h.exists_left_inv
  rw [Matrix.det_fin_two] at he
  have hQ := prime_mul_add (σ := Fin 3) (b := 1) (c := 2) (a := 0) (d := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (1 : A) (by simp)
  let φ : MvPolynomial (Fin 2 × Fin 2) A →+* MvPolynomial (Fin 3) A := eval₂Hom C fun i =>
    ![X 0, X 2] i.1 * C (M 0 i.2) + ![X 1, -X 0] i.1 * C (M 1 i.2)
  have key : ∀ (Q : Type) [CommRing Q] (f : MvPolynomial (Fin 2 × Fin 2) A →+* Q), f (detF A) = 0 →
      f (trF M) = 0 → ∃ θ : MvPolynomial (Fin 3) A →+* Q, θ.comp φ = f ∧ θ (X 1 * X 2 + C 1 * X 0 * X 0) = 0 := by
    intro Q _ f h1 h2
    have h3 := congrArg (fun x => f (C x)) he
    simp only [detF, trF, map_sub, map_add, map_mul, map_one] at h1 h2 h3
    have pts : ∀ {a b c d α β γ δ e : Q}, a * d - b * c = 0 → δ * a + α * d - γ * b - β * c = 0 →
        e * (α * δ - β * γ) = 1 → ∃ x y z, x * α + y * γ = a ∧ x * β + y * δ = b ∧ z * α + -(x * γ) = c ∧
        z * β + -(x * δ) = d ∧ y * z + x * x = 0 := by
      intro a b c d α β γ δ e h1 h2 h3
      exact ⟨e * (a * δ - b * γ), e * (b * α - a * β), e * (c * δ - d * γ), by linear_combination a * h3,
        by linear_combination b * h3, by linear_combination c * h3 - e * γ * h2,
        by linear_combination d * h3 - e * δ * h2,
        by linear_combination e ^ 2 * (a * δ - b * γ) * h2 - e ^ 2 * (α * δ - β * γ) * h1⟩
    obtain ⟨x, y, z, H⟩ := pts h1 h2 h3
    refine ⟨eval₂Hom (f.comp C) ![x, y, z], ringHom_ext (by simp [φ]) ?_, by simp [H]⟩
    simp [φ, Fin.forall_fin_two, H]
  convert ((Ideal.span_singleton_prime hQ.ne_zero).2 hQ).comap φ
  refine le_antisymm (Ideal.span_le.2 ?_) fun x hx => ?_
  · rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
    · exact ⟨C (M 0 1) * C (M 1 0) - C (M 0 0) * C (M 1 1), by simp [φ, detF]; ring⟩
    · exact ⟨0, by simp [φ, trF]; ring⟩
  · obtain ⟨θ, h1, h2⟩ := key _ (Ideal.Quotient.mk (Ideal.span {detF A, trF M}))
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp)))
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp)))
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hx)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← h1, RingHom.comp_apply, hw, map_mul, h2, zero_mul]

theorem mem_of_C_mul [IsDomain A] [UniqueFactorizationMonoid A] (M : Matrix (Fin 2) (Fin 2) A)
    (far : ∀ π : A, Prime π → ¬ ∀ i j, π ∣ M i j) {s : A} (hs : s ≠ 0) {x}
    (h : C s * x ∈ Ideal.span {detF A, trF M}) : x ∈ Ideal.span {detF A, trF M} := by
  induction s using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hs
  | h₂ s u => exact (Ideal.unit_mul_mem_iff_mem _ (u.map C)).1 h
  | h₃ s π s0 hπ ih =>
    refine ih s0 ?_
    have := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
    obtain ⟨K, _, _, f, sur, ker⟩ : ∃ (K : Type) (_ : CommRing K) (_ : IsDomain K) (f : A →+* K),
        Function.Surjective f ∧ ∀ r, f r = 0 ↔ π ∣ r :=
      ⟨A ⧸ Ideal.span {π}, inferInstance, inferInstance, _, Ideal.Quotient.mk_surjective, Ideal.Quotient.eq_zero_iff_dvd π⟩
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.1 h
    have e' : map f u * detF K + map f v * trF (M.map f) = 0 := by
      simpa [(ker π).2 dvd_rfl] using congrArg (map f) e
    obtain ⟨w, hw⟩ := (prime_detF.dvd_or_dvd (a := map f v) (b := trF (M.map f))
      ⟨-map f u, by linear_combination e'⟩).resolve_right fun h =>
        far π hπ fun i j => (ker _).1 (congrFun₂ (eq_zero_of_dvd h) i j)
    obtain ⟨w, rfl⟩ := map_surjective f sur w
    obtain ⟨v', hv⟩ := (C_dvd_iff_map_hom_eq_zero f π ker (v - detF A * w)).2 (by simp [hw])
    obtain ⟨u', hu⟩ := (C_dvd_iff_map_hom_eq_zero f π ker (u + trF M * w)).2 (by
      refine mul_left_cancel₀ prime_detF.ne_zero ?_
      rw [map_add, map_mul, map_trF]
      linear_combination e' - trF (M.map f) * hw)
    refine Ideal.mem_span_pair.2 ⟨u', v', mul_left_cancel₀ (C_ne_zero.2 hπ.ne_zero) ?_⟩
    rw [C_mul] at e
    linear_combination e - detF A * hu - trF M * hv

attribute [local instance] algebraMvPolynomial in
theorem isPrime_forms [IsDomain A] [UniqueFactorizationMonoid A] (M : Matrix (Fin 2) (Fin 2) A)
    (far : ∀ π : A, Prime π → ¬ ∀ i j, π ∣ M i j) (h : M.det ≠ 0) :
    (Ideal.span {detF A, trF M}).IsPrime := by
  have : ((Ideal.span {detF A, trF M}).map (algebraMap _ (MvPolynomial (Fin 2 × Fin 2) (FractionRing A)))).IsPrime := by
    rw [Ideal.map_span, Set.image_pair, algebraMap_def, map_detF, map_trF]
    refine isPrime_of_isUnit _ ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa using h
  convert this.comap (algebraMap (MvPolynomial (Fin 2 × Fin 2) A) _)
  refine le_antisymm Ideal.le_comap_map fun x hx => ?_
  obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((nonZeroDivisors A).map (C (σ := Fin 2 × Fin 2))) _ _ _).1 (Ideal.mem_comap.1 hx)
  exact mem_of_C_mul M far (nonZeroDivisors.ne_zero hs) e

end ArtinAllFields.EisensteinContinuation₃.ConeAux
