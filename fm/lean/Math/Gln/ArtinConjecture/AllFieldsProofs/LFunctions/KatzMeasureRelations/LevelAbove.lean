import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.LevelAboveStatement

set_option autoImplicit false
set_option linter.style.haveILetI false

open scoped NumberField Pointwise
open NumberField IsDedekindDomain ArtinSoluble ArtinSoluble.Z

noncomputable section
namespace ArtinAllFieldsLemmas.ExtensionFieldLevel

lemma coe_smul (g : GQ) (x : AlgebraicIntegers₃) : ((g • x : AlgebraicIntegers₃) : Qb) = g (x : Qb) := rfl

lemma smul_alg {k : IntermediateField ℚ Qb} {g : GQ} (hg : g ∈ k.fixingSubgroup) (a : 𝓞 k) :
    g • algebraMap (𝓞 k) AlgebraicIntegers₃ a = algebraMap (𝓞 k) AlgebraicIntegers₃ a := by
  apply NumberField.RingOfIntegers.ext
  rw [coe_smul]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ (a : k).2

lemma trans_primes (k : IntermediateField ℚ Qb) (P Q : Ideal AlgebraicIntegers₃) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) : ∃ g ∈ k.fixingSubgroup, Q = g • P := by
  haveI : SMulCommClass k.fixingSubgroup (𝓞 k) AlgebraicIntegers₃ := ⟨fun g a x => by
    rw [Algebra.smul_def, Algebra.smul_def, Subgroup.smul_def, Subgroup.smul_def, smul_mul',
      smul_alg g.2]⟩
  haveI : Algebra.IsInvariant (𝓞 k) AlgebraicIntegers₃ k.fixingSubgroup := ⟨fun x hx => by
    have hk : (x : Qb) ∈ k := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
      exact fun g hg => congrArg (fun y : AlgebraicIntegers₃ => (y : Qb)) (hx ⟨g, hg⟩)
    have hi : IsIntegral ℤ (⟨x, hk⟩ : k) :=
      (isIntegral_algHom_iff (k.val.restrictScalars ℤ) k.val.injective).1 x.2
    exact ⟨⟨⟨x, hk⟩, hi⟩, NumberField.RingOfIntegers.ext rfl⟩⟩
  haveI : CompactSpace k.fixingSubgroup :=
    isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed k).isCompact
  letI : TopologicalSpace AlgebraicIntegers₃ := ⊥
  haveI : DiscreteTopology AlgebraicIntegers₃ := ⟨rfl⟩
  haveI : ContinuousSMul k.fixingSubgroup AlgebraicIntegers₃ := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have h := stabilizer_isOpen_of_isIntegral (K := ℚ) (L := Qb) (x : Qb)
    have := h.preimage (continuous_subtype_val (p := fun g => g ∈ k.fixingSubgroup))
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_preimage]
    exact ⟨fun h => congrArg (fun y : AlgebraicIntegers₃ => (y : Qb)) h, fun h => NumberField.RingOfIntegers.ext h⟩
  obtain ⟨g, hg⟩ :=
    Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := k.fixingSubgroup) P Q h
  exact ⟨g, g.2, hg⟩

lemma exists_over (k : IntermediateField ℚ Qb) [NumberField k] (w : ArtinAllFieldsProofs.Z.FinitePlaceType k) :
    ∃ v : QPlace, v.ideal.under (𝓞 k) = w.asIdeal := by
  haveI := w.isMaximal
  haveI : Algebra.IsIntegral (𝓞 k) AlgebraicIntegers₃ :=
    ⟨fun x => (NumberField.RingOfIntegers.isIntegral x).tower_top⟩
  have hinj : Function.Injective (algebraMap (𝓞 k) AlgebraicIntegers₃) := fun a b h =>
    NumberField.RingOfIntegers.ext (Subtype.ext (congrArg (fun y : AlgebraicIntegers₃ => (y : Qb)) h))
  obtain ⟨Q, hQ, hQw⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := AlgebraicIntegers₃) w.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  exact ⟨⟨Q, hQ⟩, hQw⟩

lemma comap_under {K K₁ : IntermediateField ℚ Qb} (h : K ≤ K₁) (P : Ideal AlgebraicIntegers₃) :
    letI : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
    (P.under (𝓞 K₁)).comap (algebraMap (𝓞 K) (𝓞 K₁)) = P.under (𝓞 K) := by
  letI : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have e : (algebraMap (𝓞 K₁) AlgebraicIntegers₃).comp (algebraMap (𝓞 K) (𝓞 K₁)) = algebraMap (𝓞 K) AlgebraicIntegers₃ :=
    RingHom.ext fun a => NumberField.RingOfIntegers.ext rfl
  simp only [Ideal.under_def, Ideal.comap_comap, e]

end ArtinAllFieldsLemmas.ExtensionFieldLevel

open ArtinAllFieldsLemmas.ExtensionFieldLevel in
theorem ArtinAllFieldsProofs.Z.G.headLevelAbove_holds : ArtinAllFieldsProofs.Z.G.HeadLevelAbove := by
  unfold ArtinAllFieldsProofs.Z.G.HeadLevelAbove
  intro K K₁ _ _ h
  letI : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro S hS
  ext Q
  simp only [ArtinAllFieldsProofs.Z.G.levelOf, ArtinAllFieldsProofs.Z.above, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, hQ⟩
    haveI := Q.isMaximal
    have e : Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K₁)) = v.ideal.under (𝓞 K) := by
      rw [← hQ]; exact comap_under h v.ideal
    have ne : v.ideal.under (𝓞 K) ≠ ⊥ := e ▸ fun h0 => Q.ne_bot (Ideal.eq_bot_of_comap_eq_bot h0)
    exact ⟨⟨v.ideal.under (𝓞 K), inferInstance, ne⟩, ⟨v, hv, rfl⟩, e⟩
  · rintro ⟨w, ⟨v, hv, hw⟩, hQ⟩
    obtain ⟨v', hv'⟩ := exists_over K₁ Q
    haveI := v.isMaximal.isPrime
    haveI := v'.isMaximal.isPrime
    have e : v.ideal.under (𝓞 K) = v'.ideal.under (𝓞 K) := by
      rw [hw, ← hQ, ← hv']; exact comap_under h v'.ideal
    obtain ⟨g, hg, he⟩ := trans_primes K v.ideal v'.ideal e
    exact ⟨g • v, hS.stable g hg v hv, by rw [QPlace.smul_ideal, ← he, hv']⟩
