import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
namespace ArtinSoluble.CA
variable (A M : Type) [CommRing A] [AddCommGroup M] [Module A M]

theorem exists_almost_basis [IsDomain A] [Module.Finite A M] :
    ∃ (c : A) (r : ℕ) (ℓ : Fin r → M →ₗ[A] A) (e : Fin r → M), c ≠ 0 ∧ ∀ m, ∑ i, ℓ i m • e i = c • m := by
  obtain ⟨e, he⟩ := exists_linearIndependent_of_le_finrank (R := A) (M := M) le_rfl
  let N := Submodule.span A (Set.range e)
  have h0 : Module.finrank A (M ⧸ N) = 0 := by
    have := N.finrank_quotient_add_finrank
    rw [finrank_span_eq_card he, Fintype.card_fin] at this; omega
  obtain ⟨c, hc, hc0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (Module.finrank_eq_zero_iff_isTorsion.1 h0)
  let f : M →ₗ[A] N := (c • LinearMap.id).codRestrict N fun m =>
    (Submodule.Quotient.mk_eq_zero N).1 (Submodule.mem_annihilator.1 hc (N.mkQ m) trivial)
  refine ⟨c, _, fun i => (Module.Basis.span he).coord i ∘ₗ f, fun i => Module.Basis.span he i, nonZeroDivisors.ne_zero hc0, fun m => ?_⟩
  have := congrArg N.subtype ((Module.Basis.span he).sum_repr (f m))
  rw [map_sum] at this
  exact this

variable {A M}

theorem exists_form_of_finite (R : Type) [CommRing R] [IsDomain R] [Algebra A R] [IsNoetherianRing A] [Module.Finite A R]
    [Module R M] [IsScalarTower A R M] (ℓ : M →ₗ[A] A) (b : M) (hb : ℓ b ≠ 0) [IsDomain A] : ∃ ℓ : M →ₗ[R] R, ℓ b ≠ 0 := by
  let _ : Module R (R →ₗ[A] A) :=
    { smul := fun r f => f ∘ₗ LinearMap.mulRight A r
      mul_smul := fun r s f => LinearMap.ext fun x => congrArg f (mul_assoc x r s).symm
      one_smul := fun f => LinearMap.ext fun x => congrArg f (mul_one x)
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      add_smul := fun r s f => LinearMap.ext fun x => (congrArg f (mul_add x r s)).trans (map_add f _ _)
      zero_smul := fun f => LinearMap.ext fun x => (congrArg f (mul_zero x)).trans (map_zero f) }
  have hs : ∀ (r : R) (f : R →ₗ[A] A) x, (r • f) x = f (x * r) := fun _ _ _ => rfl
  have : IsScalarTower A R (R →ₗ[A] A) := ⟨fun a r f => LinearMap.ext fun x => by simp [hs]⟩
  have : Module.Finite R (R →ₗ[A] A) := .of_restrictScalars_finite A _ _
  let Φ : M →ₗ[R] R →ₗ[A] A :=
    { toFun := fun m => ℓ ∘ₗ (LinearMap.toSpanSingleton R M m).restrictScalars A
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp [hs, mul_smul] }
  obtain ⟨c, r, l, e, hc, h⟩ := exists_almost_basis R (R →ₗ[A] A)
  by_contra! H
  have h1 : c • Φ b = 0 := (h _).symm.trans (Finset.sum_eq_zero fun i _ => by
    rw [show l i (Φ b) = 0 from H (l i ∘ₗ Φ), zero_smul])
  obtain ⟨a, ha, d, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) c).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hc)
  have h2 : ℓ ((d * c) • b) = 0 := LinearMap.congr_fun h1 d
  rw [mul_comm, ← hd] at h2
  simp [ha, hb] at h2

theorem finsupp_mem_smul {J : Type} (I : Ideal A) (v : J →₀ A) : v ∈ (I • ⊤ : Submodule A (J →₀ A)) ↔ ∀ j, v j ∈ I := by
  constructor
  · intro h j
    simpa using Submodule.smul_top_le_comap_smul_top I (Finsupp.lapply j : (J →₀ A) →ₗ[A] A) h
  · intro h
    rw [← v.sum_single]
    exact sum_mem fun j _ => by rw [← Finsupp.smul_single_one]; exact Submodule.smul_mem_smul (h j) trivial

theorem eq_zero_of_graded_free (I : Ideal A) [I.IsMaximal] [IsAdicComplete I A] [IsHausdorff I M]
    (h : ∀ n : ℕ, ∃ (r : ℕ) (e : Fin r → A), I ^ n = Ideal.span (Set.range e) ∧
      ∀ b : Fin r → M, ∑ i, e i • b i ∈ (I ^ (n + 1) • ⊤ : Submodule A M) → ∀ i, b i ∈ (I • ⊤ : Submodule A M))
    (b : M) (hb : ∀ ℓ : M →ₗ[A] A, ℓ b = 0) : b = 0 := by
  obtain ⟨J, φ, h1, h2⟩ : ∃ (J : Type) (φ : (J →₀ A) →ₗ[A] M), Function.Surjective ((I • ⊤ : Submodule A M).mkQ ∘ₗ φ) ∧
      ∀ v, φ v ∈ (I • ⊤ : Submodule A M) → ∀ j, v j ∈ I := by
    obtain ⟨J, ⟨β⟩⟩ : ∃ J : Type, Nonempty (Module.Basis J (A ⧸ I) (M ⧸ (I • ⊤ : Submodule A M))) :=
      letI := Ideal.Quotient.field I; ⟨_, ⟨Module.Basis.ofVectorSpace _ _⟩⟩
    obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (I • ⊤ : Submodule A M).mkQ
      (β.repr.symm.toLinearMap.restrictScalars A ∘ₗ Finsupp.mapRange.linearMap I.mkQ) (Submodule.mkQ_surjective _)
    refine ⟨J, φ, ?_, fun v hv j => ?_⟩
    · rw [hφ]; exact β.repr.symm.surjective.comp (Finsupp.mapRange_surjective _ (map_zero _) I.mkQ_surjective)
    · have := β.repr.symm.map_eq_zero_iff.1 ((LinearMap.congr_fun hφ v).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hv))
      exact (Submodule.Quotient.mk_eq_zero I).1 (DFunLike.congr_fun this j)
  have inj : ∀ (n : ℕ) v, φ v ∈ (I ^ n • ⊤ : Submodule A M) → v ∈ (I ^ n • ⊤ : Submodule A (J →₀ A)) := fun n v hv => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨r, e, he, H⟩ := h n
      obtain ⟨w, rfl⟩ : ∃ w : Fin r → J →₀ A, ∑ i, e i • w i = v := by
        refine Submodule.smul_induction_on (ih (Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ) hv)) (fun a ha w _ => ?_) ?_
        · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (he ▸ ha)
          exact ⟨fun i => c i • w, by simp [Finset.sum_smul, smul_smul, mul_comm]⟩
        · rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩; exact ⟨w + w', by simp [Finset.sum_add_distrib]⟩
      rw [pow_succ, Submodule.mul_smul]
      exact sum_mem fun i _ => Submodule.smul_mem_smul (he ▸ Ideal.subset_span ⟨i, rfl⟩)
        ((finsupp_mem_smul _ _).2 (h2 _ (H (fun i => φ (w i)) (by simpa using hv) i)))
  have zero : ∀ {N : Type} [AddCommGroup N] [Module A N] (f : (J →₀ A) →ₗ[A] N) z,
      AdicCompletion.map I f (AdicCompletion.mk I _ z) = 0 → ∀ n, f (z n) ∈ (I ^ n • ⊤ : Submodule A N) :=
    fun f z h n => (Submodule.Quotient.mk_eq_zero _).1 (congrArg (·.1 n) h)
  let E := LinearEquiv.ofBijective ((AdicCompletion.map I φ).restrictScalars A)
    ⟨(injective_iff_map_eq_zero _).2 ((AdicCompletion.mk_surjective I _).forall.2 fun z hz =>
      AdicCompletion.ext fun n => (Submodule.Quotient.mk_eq_zero _).2 (inj n _ (zero φ z hz n))),
      AdicCompletion.map_surjective_of_mkQ_comp_surjective h1⟩
  obtain ⟨ι, hι⟩ : ∃ ι : M →ₗ[A] AdicCompletion I (J →₀ A), Function.Injective ι :=
    ⟨E.symm.toLinearMap ∘ₗ AdicCompletion.of I M, E.symm.injective.comp (AdicCompletion.of_injective I M)⟩
  obtain ⟨z, hz⟩ := AdicCompletion.mk_surjective I _ (ι b)
  rw [← map_eq_zero_iff ι hι, ← hz]
  refine AdicCompletion.ext fun n => (Submodule.Quotient.mk_eq_zero _).2 ((finsupp_mem_smul _ _).2 fun j =>
    ((I ^ n).mul_top.le (zero (Finsupp.lapply j) z ?_ n)))
  rw [hz]
  exact (AdicCompletion.ofLinearEquiv I A).symm.map_eq_zero_iff.1 (hb ((AdicCompletion.ofLinearEquiv I A).symm.toLinearMap ∘ₗ
    (AdicCompletion.map I (Finsupp.lapply j)).restrictScalars A ∘ₗ ι))

end ArtinSoluble.CA
