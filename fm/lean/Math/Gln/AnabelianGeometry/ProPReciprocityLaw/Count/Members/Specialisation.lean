import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count.Members
open Filter Matrix

variable {k K G : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem inv_map (X : Mat r k) : (X.map (algebraMap k K))⁻¹ = X⁻¹.map (algebraMap k K) := by
  rw [inv_def, inv_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_adjugate]
  ext
  simp

theorem map_mul_mul (s : K →ₗ[k] k) (P Q : Mat r k) (Y : Mat r K) :
    (P.map (algebraMap k K) * Y * Q.map (algebraMap k K)).map s = P * Y.map s * Q := by
  ext a b
  simp only [map_apply, mul_apply, map_sum, mul_comm _ (algebraMap k K _), ← Algebra.smul_def,
    map_smul, smul_eq_mul, mul_comm _ (Q _ _)]

structure IsSpecialisation (s : K →ₗ[k] k) (A : Subalgebra k K) : Prop where
  map_one : s 1 = 1
  map_mul : ∀ x ∈ A, ∀ y ∈ A, s (x * y) = s x * s y

theorem IsSpecialisation.apply_map {s : K →ₗ[k] k} {A : Subalgebra k K} (h : IsSpecialisation s A)
    (μ : Mat r K →ₗ[K] K) (hμ : ∀ a b, μ (single a b 1) ∈ A) {Y : Mat r K} (hY : ∀ a b, Y a b ∈ A) :
    s (μ ((Y.map s).map (algebraMap k K))) = s (μ Y) := by
  have expand (Y : Mat r K) : μ Y = ∑ a, ∑ b, Y a b * μ (single a b 1) := by
    conv_lhs => rw [matrix_eq_sum_single Y]
    simp only [map_sum, ← smul_eq_mul, ← map_smul, smul_single]
    simp
  rw [expand, expand Y]
  simp only [map_sum, h.map_mul _ (hY _ _) _ (hμ _ _), map_apply, ← Algebra.smul_def, map_smul,
    smul_eq_mul]

theorem exists_eq_smul_of_map {X Y : Mat r k} {c : K}
    (h : X.map (algebraMap k K) = c • Y.map (algebraMap k K)) : ∃ c : k, X = c • Y := by
  obtain ⟨s, hs⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero' K)
  refine ⟨s c, ext fun a b => ?_⟩
  simpa [Algebra.algebraMap_eq_smul_one, hs, mul_comm] using congrArg (fun Z : Mat r K => s (Z a b)) h

variable [IsAlgClosed k]

theorem nonempty_algHom (A : Type) [CommRing A] [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] :
    Nonempty (A →ₐ[k] k) := by
  obtain ⟨m, _⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k m)⟩

variable (k) in
theorem exists_isSpecialisation {I : Type} [Finite I] (X : I → Mat r K) :
    ∃ (s : K →ₗ[k] k) (A : Subalgebra k K), IsSpecialisation s A ∧ ∀ i a b, X i a b ∈ A := by
  let A := Algebra.adjoin k (Set.range fun x : I × Fin r × Fin r => X x.1 x.2.1 x.2.2)
  have : Algebra.FiniteType k A := .adjoin_of_finite (Set.finite_range _)
  obtain ⟨φ⟩ := nonempty_algHom (k := k) A
  obtain ⟨s, hs⟩ := LinearMap.exists_extend (p := A.toSubmodule) φ.toLinearMap
  have eq (x : A) : s x = φ x := LinearMap.congr_fun hs x
  refine ⟨s, A, ⟨(eq 1).trans φ.map_one, fun x hx y hy => ?_⟩,
    fun i a b => Algebra.subset_adjoin ⟨(i, a, b), rfl⟩⟩
  rw [eq ⟨x, hx⟩, eq ⟨y, hy⟩, ← map_mul, ← eq]
  rfl

variable {F : Filter G} {ρ ρ' : G → Mat r k}

theorem isFull_map (h : IsFull F ρ) : IsFull F fun σ => (ρ σ).map (algebraMap k K) := by
  intro U traceless stable
  by_contra! ⟨ne, X, hX, notMem⟩
  obtain ⟨Z, hZ, a, b, one⟩ : ∃ Z ∈ U, ∃ a b, Z a b = 1 := by
    obtain ⟨Z, hZ, ne⟩ := U.exists_mem_ne_zero_of_ne_bot ne
    obtain ⟨a, b, ne⟩ : ∃ a b, Z a b ≠ 0 := by simpa [← Matrix.ext_iff] using ne
    exact ⟨_, U.smul_mem (Z a b)⁻¹ hZ, a, b, inv_mul_cancel₀ ne⟩
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_eq_one K (x := U.mkQ X) (by simpa using notMem)
  obtain ⟨s, A, hs, mem⟩ := exists_isSpecialisation k ![X, Z, of fun a b => μ (U.mkQ (single a b 1))]
  have trace {Y : Mat r K} (hY : Y.trace = 0) : (Y.map s).trace = 0 := by
    rw [← AddMonoidHom.map_trace, hY, map_zero]
  rcases h ((U.restrictScalars k ⊓ A.toSubmodule.matrix).map s.mapMatrix)
    (by rintro _ ⟨Y, hY, rfl⟩; exact trace (traceless Y hY.1))
    (stable.mono fun σ hσ => by
      rintro _ ⟨Y, ⟨hU, hA⟩, rfl⟩
      simp only [inv_map] at hσ
      have mem (P : Mat r k) : P.map (algebraMap k K) ∈ A.matrix := fun _ _ => A.algebraMap_mem _
      exact ⟨_, ⟨hσ Y hU, A.matrix.mul_mem (A.matrix.mul_mem (mem _) hA) (mem _)⟩,
        map_mul_mul s _ _ Y⟩) with bot | all
  · have zero : Z.map s = 0 := bot.le ⟨Z, ⟨hZ, mem 1⟩, rfl⟩
    simpa [one, hs.map_one] using congrFun₂ zero a b
  · obtain ⟨Y, ⟨hU, hA⟩, (eq : Y.map s = X.map s)⟩ := all _ (trace hX)
    have := hs.apply_map (μ ∘ₗ U.mkQ) (mem 2) (Y := Y) hA
    rw [eq, hs.apply_map (μ ∘ₗ U.mkQ) (mem 2) (Y := X) (mem 0), LinearMap.comp_apply, hμ] at this
    simp [hs.map_one, (Submodule.Quotient.mk_eq_zero U).2 hU] at this

theorem isLinked_of_map
    (h : IsLinked F (fun σ => (ρ σ).map (algebraMap k K)) fun σ => (ρ' σ).map (algebraMap k K)) :
    IsLinked F ρ ρ' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨s, A, hs, mem⟩ := exists_isSpecialisation k
    fun x : Fin 2 × Fin r × Fin r => ![f, f.symm] x.1 (single x.2.1 x.2.2 1)
  let lower (f : Mat r K ≃ₗ[K] Mat r K) : Module.End k (Mat r k) :=
    s.mapMatrix ∘ₗ f.toLinearMap.restrictScalars k ∘ₗ (Algebra.linearMap k K).mapMatrix
  have lower_apply (f X) : lower f X = (f (X.map (algebraMap k K))).map s := rfl
  have inverse : lower f.symm ∘ₗ lower f = .id := (stdBasis k _ _).ext fun (a, b) => by
    rw [stdBasis_eq_single, LinearMap.comp_apply, lower_apply, lower_apply, map_single, map_one]
    ext c d
    refine (hs.apply_map (entryLinearMap K K c d ∘ₗ f.symm.toLinearMap)
      (fun a b => mem (1, a, b) c d) (Y := f (single a b 1)) (mem (0, a, b))).trans ?_
    simp [single_apply, apply_ite s, hs.map_one]
  refine ⟨.ofInjectiveEndo (lower f) (LinearMap.injective_of_comp_eq_id _ _ inverse),
    hf.mono fun σ hσ X => ?_⟩
  simp only [inv_map] at hσ
  simp only [LinearEquiv.coe_ofInjectiveEndo, lower_apply]
  rw [Matrix.map_mul, Matrix.map_mul, hσ, map_mul_mul]

end MainClauses.AnabelianReciprocity.ProP.Count.Members
