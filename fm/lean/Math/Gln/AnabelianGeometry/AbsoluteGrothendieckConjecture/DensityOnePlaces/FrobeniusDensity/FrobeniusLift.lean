import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.FrobeniusElementKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.QuotientExtension

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.FrobeniusDensity₂
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm Chi)
open NumberField IsDedekindDomain AbsoluteGrothendieck.GenusZeroProLGluing

theorem dn_lift (l : ℕ) [Fact l.Prime] {k : Type} [Field k] [NumberField k] {v : HeightOneSpectrum (𝓞 k)}
    {K : Type} [Field K] [Algebra k K] {w : Valuation K (WithZero (Multiplicative ℤ))} {Ω : Type} [Field Ω]
    [Algebra K Ω] {ι : Kb k →+* Ω} (h1 : Imm v K w) (h2 : IsEmbeddingOverBase K ι) (hl : (l : 𝓞 k) ∉ v.asIdeal)
    (L : IntermediateField k (Kb k)) [FiniteDimensional k L] [IsGalois k L] [NumberField L] (j : ℕ) :
    ∃ δ ∈ EmbeddingDecompositionGroup K ι, Chi δ (l ^ j) (Nat.card (𝓞 k ⧸ v.asIdeal)) ∧ ∃ Q' : Ideal (𝓞 L), Q'.IsPrime ∧
      Q'.under (𝓞 k) = v.asIdeal ∧ IsArithFrobAt (𝓞 k) (AlgEquiv.restrictNormalHom L δ) Q' := by
  have hp : l.Prime := Fact.out
  have : NeZero (l ^ j) := ⟨pow_ne_zero j hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Kb k) (l ^ j)
  let L0 := FiniteGaloisIntermediateField.adjoin k ({ζ} : Set (Kb k))
  let L' : IntermediateField k (Kb k) := L ⊔ L0.toIntermediateField
  have hm : ζ ∈ L' := (le_sup_right : L0.toIntermediateField ≤ L') (FiniteGaloisIntermediateField.subset_adjoin k _ rfl)
  have : FiniteDimensional k L' := IntermediateField.finiteDimensional_sup _ _
  have : IsGalois k L' := isGalois_iff.2 ⟨inferInstance, IntermediateField.normal_sup k (Kb k) _ _⟩
  have : NumberField L' := NumberField.of_module_finite k _
  obtain ⟨Q, q1, q2, δ, hδ, hF⟩ := dn_key k v K w Ω ι h1 h2 L'
  have z1 : (⟨ζ, hm⟩ : L') ^ l ^ j = 1 := Subtype.ext hζ.pow_eq_one
  let z : 𝓞 L' :=
    ⟨⟨ζ, hm⟩, IsIntegral.of_pow (NeZero.pos (l ^ j)) (by rw [z1]; exact isIntegral_one)⟩
  have z2 : z ^ l ^ j = 1 := Subtype.ext z1
  have hQ : ((l ^ j : ℕ) : 𝓞 L') ∉ Q := by
    intro h
    rw [Nat.cast_pow] at h
    apply hl
    rw [← q2, Ideal.mem_comap, map_natCast]
    exact q1.mem_of_pow_mem j h
  have h3 := hF.apply_of_pow_eq_one z2 hQ
  rw [q2] at h3
  have h4 := algebraMap_galRestrict_apply (𝓞 k) (AlgEquiv.restrictNormalHom L' δ) z
  have h5 : δ ζ = ζ ^ Nat.card (𝓞 k ⧸ v.asIdeal) := by
    have h6 : (galRestrict (𝓞 k) k L' (𝓞 L')
      (AlgEquiv.restrictNormalHom L' δ)) z = z ^ Nat.card (𝓞 k ⧸ v.asIdeal) := h3
    rw [h6, map_pow] at h4
    have h7 := congrArg (algebraMap L' (Kb k)) h4
    rw [map_pow] at h7
    exact (AlgEquiv.restrictNormal_commutes δ L' ⟨ζ, hm⟩).symm.trans h7.symm
  let i : 𝓞 L →+* 𝓞 L' := RingOfIntegers.mapRingHom (IntermediateField.inclusion (le_sup_left : L ≤ L')).toRingHom
  have hu : (Q.comap i).under (𝓞 k) = v.asIdeal := by
    rw [← q2]
    ext a
    simp only [Ideal.mem_comap, Ideal.under]
    have : i (algebraMap (𝓞 k) (𝓞 L) a) = algebraMap (𝓞 k) (𝓞 L') a := RingOfIntegers.ext (Subtype.ext rfl)
    rw [this]
  refine ⟨δ, hδ, fun ξ hξ => ?_, Q.comap i, Ideal.comap_isPrime i Q, hu, fun a => ?_⟩
  · obtain ⟨n, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
    rw [map_pow, h5, ← pow_mul, ← pow_mul, mul_comm]
  · have e : i ((AlgEquiv.restrictNormalHom L δ) • a) =
        galRestrict (𝓞 k) k L' (𝓞 L') (AlgEquiv.restrictNormalHom L' δ) (i a) := by
      refine RingOfIntegers.ext (Eq.trans ?_
        (algebraMap_galRestrict_apply (𝓞 k) (AlgEquiv.restrictNormalHom L' δ) (i a)).symm)
      exact Subtype.ext ((AlgEquiv.restrictNormal_commutes δ L (a : L)).trans
        (AlgEquiv.restrictNormal_commutes δ L' (i a : L')).symm)
    have h8 := hF (i a)
    show (AlgEquiv.restrictNormalHom L δ) • a - a ^ Nat.card (𝓞 k ⧸ (Q.comap i).under (𝓞 k)) ∈ Q.comap i
    rw [Ideal.mem_comap, map_sub, map_pow, e, hu, ← q2]
    exact h8

end AbsoluteGrothendieck.ProLQuotientsDensityOne.FrobeniusDensity₂
