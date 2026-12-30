import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.BijectiveInduction
set_option autoImplicit false
open scoped Classical Pointwise
open Matrix NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.BaseChangeIntermediate
variable {K : Type} [Field K] [NumberField K]

theorem finEmb (M : Type) [Field M] [NumberField M] : Finite (K →+* M) :=
  Finite.of_injective (fun s => s.toRatAlgHom) fun _ _ h => RingHom.ext fun x => AlgHom.congr_fun h x

def embeddingEnumeration₂ (M : Type) [Field M] [NumberField M] : Fin (@Fintype.card (K →+* M) (@Fintype.ofFinite _ (finEmb M))) ≃ (K →+* M) :=
  letI := @Fintype.ofFinite (K →+* M) (finEmb M)
  (Fintype.equivFin (K →+* M)).symm

theorem embImage {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] (s₀ : K →+* M) {N : Type} [Field N] (σ₁ : K →+* N)
    (σ₂ : M →+* N) : ∃ τ : K →+* M, σ₂.comp τ = σ₁ := by
  have : CharZero N := charZero_of_injective_ringHom σ₂.injective
  have key : ∀ x, ∃ y, σ₂ y = σ₁ x := fun x => by
    have hi : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    have he : minpoly ℚ (s₀ x) = minpoly ℚ x := minpoly.algHom_eq s₀.toRatAlgHom s₀.injective x
    have hs : ((minpoly ℚ x).map (algebraMap ℚ M)).Splits := he ▸ Normal.splits inferInstance (s₀ x)
    have hr : σ₁ x ∈ ((minpoly ℚ x).map (algebraMap ℚ N)).roots := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hi)), Polynomial.IsRoot, Polynomial.eval_map,
        ← Polynomial.aeval_def]
      exact (Polynomial.aeval_algHom_apply σ₁.toRatAlgHom x _).trans (by rw [minpoly.aeval, map_zero])
    rw [← show σ₂.comp (algebraMap ℚ M) = algebraMap ℚ N from Subsingleton.elim _ _, ← Polynomial.map_map,
      hs.roots_map σ₂, Multiset.mem_map] at hr
    obtain ⟨y, -, hy⟩ := hr
    exact ⟨y, hy⟩
  choose τ hτ using key
  refine ⟨⟨⟨⟨τ, σ₂.injective (by simp [hτ])⟩, fun a b => σ₂.injective (by simp [hτ])⟩, σ₂.injective (by simp [hτ]),
    fun a b => σ₂.injective (by simp [hτ])⟩, RingHom.ext hτ⟩

def galoisMackeyDecomposition (M : DworkFamily.St.Fld) [NumberField M] [IsGalois ℚ M] [Algebra K M] : Dec ℚ K M where
  r := _
  M _ := M
  nf _ := inferInstance
  a₁ i := (embeddingEnumeration₂ M i).toAlgebra
  a₂ _ := Algebra.id M
  comm i x := by simp [RingHom.algebraMap_toAlgebra]
  univ N _ σ₁ σ₂ _ := by
    obtain ⟨τ, hτ⟩ := embImage (algebraMap K M) σ₁ σ₂
    refine ⟨⟨(embeddingEnumeration₂ M).symm τ, σ₂⟩, ⟨?_, RingHom.ext fun _ => rfl⟩, fun p hp => ?_⟩
    · simpa [RingHom.algebraMap_toAlgebra] using hτ
    · obtain ⟨i, f⟩ := p
      obtain ⟨h1, h2⟩ := hp
      have hf : f = σ₂ := h2
      subst hf
      have : i = (embeddingEnumeration₂ M).symm τ := by
        rw [Equiv.eq_symm_apply]
        exact RingHom.ext fun x => f.injective ((RingHom.congr_fun h1 x).trans (RingHom.congr_fun hτ x).symm)
      subst this
      rfl

variable {M : Type} [Field M] [NumberField M]

theorem galLift [IsGalois ℚ M] [Algebra K M] (s : K →+* M) : ∃ g : M ≃ₐ[ℚ] M, ∀ x, g (s x) = algebraMap K M x := by
  let g : M ≃ₐ[ℚ] M := AlgEquiv.ofBijective (AlgHom.liftNormal s.toRatAlgHom M) (AlgHom.normal_bijective ℚ M M _)
  have hg : ∀ x, g (algebraMap K M x) = s x := fun x => AlgHom.liftNormal_commutes s.toRatAlgHom M x
  exact ⟨g.symm, fun x => by rw [← hg, AlgEquiv.symm_apply_apply]⟩

theorem absNormSmul (g : M ≃ₐ[ℚ] M) (I : Ideal (𝓞 M)) : Ideal.absNorm (g • I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv I (g • I) (MulSemiringAction.toRingEquiv _ (𝓞 M) g) rfl).toEquiv).symm

theorem resConj [Algebra K M] (g : M ≃ₐ[ℚ] M) (s : K →+* M) (hs : ∀ x, g (s x) = algebraMap K M x) (a : Dat K)
    (w w' : RamanujanSelberg.Pl M) (h : w'.asIdeal = g • w.asIdeal) (m : ℕ) :
    res M a w' m = (letI := s.toAlgebra; res M a w m) := by
  have hu : w'.under (𝓞 K) = (letI := s.toAlgebra; w.under (𝓞 K)) := by
    refine HeightOneSpectrum.ext ?_
    show Ideal.comap _ w'.asIdeal = Ideal.comap _ w.asIdeal
    ext x
    simp only [Ideal.mem_comap, h, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    refine iff_of_eq (congrArg (· ∈ w.asIdeal) (RingOfIntegers.ext ?_))
    show g.symm (algebraMap K M x) = s x
    rw [← hs, AlgEquiv.symm_apply_apply]
  have hn : Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal := by rw [h, absNormSmul]
  have := (w'.under (𝓞 K)).isMaximal
  have : w'.asIdeal.LiesOver (w'.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have h1 := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 K) (w'.under (𝓞 K)).asIdeal w'.asIdeal
  have h2 : Ideal.absNorm (w'.under (𝓞 K)).asIdeal ^ (letI := s.toAlgebra; w.asIdeal.inertiaDeg (𝓞 K)) =
      Ideal.absNorm w.asIdeal := by
    letI := s.toAlgebra
    rw [hu]
    have := (w.under (𝓞 K)).isMaximal
    have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    exact Ideal.absNorm_pow_inertiaDeg (R := 𝓞 K) (w.under (𝓞 K)).asIdeal w.asIdeal
  have hq : 2 ≤ Ideal.absNorm (w'.under (𝓞 K)).asIdeal := two_le_q (w'.under (𝓞 K))
  have hf := Nat.pow_right_injective hq (h1.trans (hn.trans h2.symm))
  show a (w'.under (𝓞 K)) (w'.asIdeal.inertiaDeg (𝓞 K) * m) = _
  rw [hf, hu]
  rfl

end ArtinGaloisProofs.e_e53
