import Mathlib
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
namespace ArtinGaloisProofs.SplitPrimesGaloisFields

theorem ram_z (K : Type) [Field K] [NumberField K] (r : Ideal (𝓞 K)) [r.IsPrime] :
    r.ramificationIdx ℤ = r.ramificationIdx (𝓞 ℚ) := by
  have e2 := Ideal.ramificationIdx_tower (R := ℤ) (q := r.under (𝓞 ℚ)) (r := r)
  haveI : Algebra.FormallyUnramified ℤ (𝓞 ℚ) :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId ℤ (𝓞 ℚ)) (fun x => ⟨Rat.ringOfIntegersEquiv x, by
      have := map_intCast Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv x)
      simp only [Int.cast_id, RingEquiv.symm_apply_apply] at this
      simpa [Algebra.ofId_apply] using this.symm⟩)
  have e3 : (r.under (𝓞 ℚ)).ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one _ _
  rw [e2, e3, one_mul]

theorem surj_q : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := fun x => ⟨Rat.ringOfIntegersEquiv x, by
      have := map_intCast Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv x)
      simp only [Int.cast_id, RingEquiv.symm_apply_apply] at this
      simpa using this.symm⟩

theorem inr_q (q : Ideal (𝓞 ℚ)) [q.IsMaximal] : q.inertiaDeg ℤ = 1 := by
  have : (q.under ℤ).IsMaximal := inferInstance
  rw [Ideal.inertiaDeg_eq_of_isMaximal (q.under ℤ) q]
  letI : Field (ℤ ⧸ q.under ℤ) := Ideal.Quotient.field _
  letI : Field (𝓞 ℚ ⧸ q) := Ideal.Quotient.field _
  have hs : Function.Surjective (algebraMap (ℤ ⧸ q.under ℤ) (𝓞 ℚ ⧸ q)) := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨n, rfl⟩ := surj_q x
    exact ⟨Ideal.Quotient.mk _ n, rfl⟩
  have ht : (⊥ : Subalgebra (ℤ ⧸ q.under ℤ) (𝓞 ℚ ⧸ q)) = ⊤ := by
    rw [eq_top_iff]; intro y _; obtain ⟨x, rfl⟩ := hs y; exact Subalgebra.algebraMap_mem _ x
  exact Subalgebra.bot_eq_top_iff_finrank_eq_one.1 ht

theorem inr_z (K : Type) [Field K] [NumberField K] (r : Ideal (𝓞 K)) [r.IsPrime] (hr : r ≠ ⊥) :
    r.inertiaDeg ℤ = r.inertiaDeg (𝓞 ℚ) := by
  have e2 := Ideal.inertiaDeg_tower (R := ℤ) (q := r.under (𝓞 ℚ)) (r := r)
  have h0 : r.under (𝓞 ℚ) ≠ ⊥ := fun h => hr (Ideal.eq_bot_of_comap_eq_bot h)
  have : (r.under (𝓞 ℚ)).IsMaximal := Ideal.IsPrime.isMaximal inferInstance h0
  rw [e2, inr_q, one_mul]

theorem star_root {η : ℂ} {m : ℕ} (hm : 0 < m) (h : η ^ m = 1) : star (η + η ^ (m - 1)) = η + η ^ (m - 1) := by
  have hn : ‖η‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h hm.ne'
  have h0 : η ≠ 0 := by rintro rfl; simp at hn
  have hi : η ^ (m - 1) = η⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hm, h])
  have hs : star η = η⁻¹ := by
    rw [Complex.inv_def, ← Complex.norm_mul_self_eq_normSq, hn]; simp
  rw [hi, star_add, hs, star_inv₀, hs, inv_inv, add_comm]

theorem tr {x : AlgebraicClosure ℚ} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) :
    IsTotallyReal (IntermediateField.adjoin ℚ {x + x ^ (m - 1)}) := by
  set C := IntermediateField.adjoin ℚ {x + x ^ (m - 1)}
  constructor
  intro v
  rw [InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  set φ := v.embedding
  letI : Algebra C ℂ := φ.toAlgebra
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic C (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := ℚ) C
  let ψ : AlgebraicClosure ℚ →ₐ[C] ℂ := IsAlgClosed.lift
  have hψ : ∀ c : C, ψ (c : AlgebraicClosure ℚ) = φ c := fun c => ψ.commutes c
  have key : ∀ y (hy : y ∈ ({x + x ^ (m - 1)} : Set (AlgebraicClosure ℚ))),
      (NumberField.ComplexEmbedding.conjugate φ).toRatAlgHom ⟨y, IntermediateField.subset_adjoin _ _ hy⟩ =
        φ.toRatAlgHom ⟨y, IntermediateField.subset_adjoin _ _ hy⟩ := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    simp only [RingHom.toRatAlgHom_apply, NumberField.ComplexEmbedding.conjugate_coe_eq]
    rw [← hψ]
    simp only [map_add, map_pow]
    have h1 : (ψ x) ^ m = 1 := by rw [← map_pow, hx, map_one]
    have := star_root hm h1
    rw [star_add, star_pow] at this
    exact this
  have := IntermediateField.adjoin_algHom_ext ℚ key
  ext c
  exact congrArg (fun g => g c) this

end ArtinGaloisProofs.SplitPrimesGaloisFields
