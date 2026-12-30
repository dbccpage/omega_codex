import Mathlib

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open NumberField
open scoped Pointwise

variable {F A : Type} [Field F] [Field A] [Algebra F A]

theorem coe_galois_smul_ringOfIntegers (g : A ≃ₐ[F] A) (b : 𝓞 A) : ((g • b : 𝓞 A) : A) = g (b : A) := rfl

theorem coe_algebraMap_ringOfIntegers (a : 𝓞 F) : ((algebraMap (𝓞 F) (𝓞 A) a : 𝓞 A) : A) = algebraMap F A (a : F) := rfl

theorem smulCommClass_galois_ringOfIntegers₂ : SMulCommClass (A ≃ₐ[F] A) (𝓞 F) (𝓞 A) := by
  refine ⟨fun g a b => ?_⟩
  ext
  simp only [Algebra.smul_def, coe_galois_smul_ringOfIntegers, map_mul]
  rw [show algebraMap (𝓞 A) A (algebraMap (𝓞 F) (𝓞 A) a) = algebraMap F A (a : F) from rfl,
    AlgEquiv.commutes]

theorem isInvariant_ringOfIntegers_of_isGalois [IsGalois F A] : Algebra.IsInvariant (𝓞 F) (𝓞 A) (A ≃ₐ[F] A) := by
  refine ⟨fun b hb => ?_⟩
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (b : A)).2
    fun g => congrArg (fun t : 𝓞 A => (t : A)) (hb g)
  have hi : IsIntegral ℤ x := by
    have : IsIntegral ℤ (b : A) := RingOfIntegers.isIntegral_coe b
    rw [← hx] at this
    exact (isIntegral_algHom_iff (algebraMap F A).toIntAlgHom (algebraMap F A).injective).1 this
  exact ⟨⟨x, hi⟩, RingOfIntegers.ext hx⟩

theorem continuousSMul_galois_ringOfIntegers₂ [IsGalois F A] [TopologicalSpace (𝓞 A)] [DiscreteTopology (𝓞 A)] :
    ContinuousSMul (A ≃ₐ[F] A) (𝓞 A) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro b
  have := stabilizer_isOpen_of_isIntegral (K := F) (b : A)
  convert this using 1
  ext g
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
  exact ⟨fun h => congrArg (fun t : 𝓞 A => (t : A)) h, fun h => RingOfIntegers.ext h⟩

theorem exists_galois_smul_mem_iff_of_primes_over [IsGalois F A] (P P' : Ideal (𝓞 A)) [P.IsPrime] [P'.IsPrime]
    (h : ∀ a : 𝓞 F, algebraMap _ _ a ∈ P ↔ algebraMap _ _ a ∈ P') :
    ∃ g : A ≃ₐ[F] A, ∀ b : 𝓞 A, g • b ∈ P' ↔ b ∈ P := by
  let : TopologicalSpace (𝓞 A) := ⊥
  have : DiscreteTopology (𝓞 A) := ⟨rfl⟩
  have := smulCommClass_galois_ringOfIntegers₂ (F := F) (A := A)
  have := isInvariant_ringOfIntegers_of_isGalois (F := F) (A := A)
  have := continuousSMul_galois_ringOfIntegers₂ (F := F) (A := A)
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := 𝓞 F) (G := A ≃ₐ[F] A) P P' (Ideal.ext h)
  exact ⟨g, fun b => by rw [hg, Ideal.smul_mem_pointwise_smul_iff]⟩

theorem exists_galois_lift_residue_aut [IsGalois F A] (P : Ideal (𝓞 A)) [P.IsPrime] (e : (𝓞 A ⧸ P) ≃+* (𝓞 A ⧸ P))
    (he : ∀ a : 𝓞 F, e (Ideal.Quotient.mk P (algebraMap _ _ a)) = Ideal.Quotient.mk P (algebraMap _ _ a)) :
    ∃ g : A ≃ₐ[F] A, ∀ b : 𝓞 A, Ideal.Quotient.mk P (g • b) = e (Ideal.Quotient.mk P b) := by
  let : TopologicalSpace (𝓞 A) := ⊥
  have : DiscreteTopology (𝓞 A) := ⟨rfl⟩
  have := smulCommClass_galois_ringOfIntegers₂ (F := F) (A := A)
  have := isInvariant_ringOfIntegers_of_isGalois (F := F) (A := A)
  have := continuousSMul_galois_ringOfIntegers₂ (F := F) (A := A)
  let e' : (𝓞 A ⧸ P) ≃ₐ[𝓞 F ⧸ P.under (𝓞 F)] (𝓞 A ⧸ P) :=
    { e with
      commutes' := fun r => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact he a }
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := A ≃ₐ[F] A) (P.under (𝓞 F)) P e'
  refine ⟨g, fun b => ?_⟩
  have := AlgEquiv.congr_fun hg (Ideal.Quotient.mk P b)
  rw [Ideal.Quotient.stabilizerHom_apply] at this
  exact this

end AbsoluteGrothendieck.FrobeniusInertiaGalois
