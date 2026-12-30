import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym.Nash
open TensorProduct Algebra.TensorProduct

variable {A K S C : Type} [CommRing A] [Field K] [Algebra A K] [CommRing S] [Algebra A S] [Field C]

theorem exists_compositum [IsDomain A] [FaithfulSMul A K] [IsDomain S] [Module.Flat A S] (O : ValuationSubring K)
    (x : O →+* C) [IsLocalHom x] (e : S →+* C)
    (hx : ∀ a, ∃ h : algebraMap A K a ∈ O, x ⟨_, h⟩ = e (algebraMap A S a)) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra A L) (j : S →ₐ[A] L) (Φ : K →ₐ[A] L),
      Function.Injective j ∧ ∀ f s, j s = Φ f → ∃ h : f ∈ O, x ⟨f, h⟩ = e s := by
  have : Module.Flat A K := by
    let := FractionRing.liftAlgebra A K
    exact .trans A (FractionRing A) K
  let := (e.comp (algebraMap A S)).toAlgebra
  let R : Subalgebra A K := ⟨O.toSubsemiring, fun a => (hx a).1⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : S ⊗[A] R →ₐ[A] C, ∀ s r, χ (s ⊗ₜ r) = e s * x ⟨r.1, r.2⟩ :=
    ⟨productMap ⟨e, fun _ => rfl⟩ ⟨x, fun a => (hx a).2⟩, fun _ _ => rfl⟩
  let i : S ⊗[A] R →+* S ⊗[A] K := (Algebra.TensorProduct.map (.id A S) R.val).toRingHom
  have hi : Function.Injective i :=
    Module.Flat.lTensor_preserves_injective_linearMap R.val.toLinearMap Subtype.val_injective
  have := RingHom.ker_isPrime χ
  obtain ⟨P, hP, hPχ⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker χ) (Ideal.comap_bot_le_of_injective i hi)
  obtain ⟨Q, hQ, rfl⟩ := Ideal.exists_minimalPrimes_comap_eq i P hP
  obtain ⟨L, _, _, _, π, hπ⟩ : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra A L)
      (π : S ⊗[A] K →ₐ[A] L), ∀ w, π w = 0 → w ∈ Q := by
    have := hQ.1.1
    exact ⟨AlgebraicClosure Q.ResidueField, inferInstance, inferInstance, inferInstance,
      (IsScalarTower.toAlgHom A Q.ResidueField _).comp (IsScalarTower.toAlgHom A _ _), fun w h =>
        Ideal.algebraMap_residueField_eq_zero.1 ((map_eq_zero (algebraMap _ (AlgebraicClosure _))).1 h)⟩
  refine ⟨L, ‹_›, ‹_›, ‹_›, π.comp includeLeft, π.comp includeRight,
    (injective_iff_map_eq_zero _).2 fun s hs => ?_, fun f s (h : π (s ⊗ₜ 1) = π (1 ⊗ₜ f)) => ?_⟩
  · by_contra h
    refine (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hQ).notMem_of_mem_left (hπ _ hs)
      (mem_nonZeroDivisors_iff_left.2 fun w hw => ?_)
    exact (Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h)).right_eq_zero_of_smul
      ((Algebra.smul_def s w).trans hw)
  have key (a b : O) (hab : f * a = b) : e s * x a = x b := by
    have := @hPχ (s ⊗ₜ ⟨a.1, a.2⟩ - 1 ⊗ₜ ⟨b.1, b.2⟩) <| hπ _ <| by
      simpa [← map_mul, i, hab, sub_eq_zero] using congr($h * π (1 ⊗ₜ a.1))
    simpa [hχ, sub_eq_zero] using this
  have hf : f ∈ O := by
    by_contra hf
    have h₀ : f ≠ 0 := fun h => hf (h ▸ O.zero_mem)
    have := key ⟨_, (O.mem_or_inv_mem f).resolve_left hf⟩ 1 (mul_inv_cancel₀ h₀)
    obtain ⟨b, hb⟩ := (isUnit_of_map_unit x _ (.of_mul_eq_one_right _ (this.trans x.map_one))).exists_right_inv
    exact hf ((inv_mul_eq_one₀ h₀).1 congr($hb.1) ▸ b.2)
  exact ⟨hf, by simpa using (key 1 ⟨f, hf⟩ (mul_one f)).symm⟩

theorem exists_embedding [Algebra.IsAlgebraic A K] [FaithfulSMul A K] [IsAlgClosed C] {L : Type} [Field L]
    [Algebra A L] (ψ : K →ₐ[A] L) (α : S →ₐ[A] L) (β : S →+* C) (h : ∀ s, α s = 0 ↔ β s = 0) :
    ∃ η : K →+* C, (∀ a, η (algebraMap A K a) = β (algebraMap A S a)) ∧
      ∀ f g r s, η f * β r = η g * β s → ψ f * α r = ψ g * α s := by
  obtain ⟨γ, hγ⟩ : ∃ γ : α.range →+* C, ∀ s, γ (α.rangeRestrict s) = β s :=
    ⟨α.rangeRestrict.toRingHom.liftOfSurjective α.rangeRestrict_surjective
      ⟨β, fun s hs => (h s).1 (congrArg Subtype.val hs)⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  have hinj : Function.Injective γ := (injective_iff_map_eq_zero _).2 <|
    α.rangeRestrict_surjective.forall.2 fun s hs => Subtype.ext ((h s).2 (hγ s ▸ hs))
  let := γ.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective α.range C).2 hinj
  let B := Subalgebra.algebraicClosure α.range L
  have : Algebra.IsAlgebraic α.range B := B.isAlgebraic_iff.1 fun _ h => h
  let e : B →ₐ[α.range] C := IsAlgClosed.lift
  have he : Function.Injective e := (injective_iff_map_eq_zero _).2 fun b hb => by
    by_contra h₀
    obtain ⟨r, hr, c, hc⟩ := (this.isAlgebraic b).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h₀)
    simpa [hb, hr] using congr(e $hc)
  let φ : K →+* B := ψ.toRingHom.codRestrict B fun f =>
    ((Algebra.IsAlgebraic.isAlgebraic f).algHom ψ).extendScalars fun a b hab =>
      FaithfulSMul.algebraMap_injective A K (ψ.injective (by simpa using congr($hab.1)))
  have hβ (s) : e (algebraMap _ _ (α.rangeRestrict s)) = β s := (e.commutes _).trans (hγ s)
  refine ⟨e.toRingHom.comp φ, fun a => ?_, fun f g r s (H : e (φ f) * _ = e (φ g) * _) => ?_⟩
  · rw [← hβ]
    exact congrArg e (Subtype.ext ((ψ.commutes a).trans (α.commutes a).symm))
  · rw [← hβ, ← hβ, ← map_mul, ← map_mul] at H
    exact congrArg Subtype.val (he H)

end MainClauses.AnabelianReciprocity.Forms.Prym.Nash
