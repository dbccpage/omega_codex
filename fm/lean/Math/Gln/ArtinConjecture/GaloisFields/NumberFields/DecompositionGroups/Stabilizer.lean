import Gln.ArtinConjecture.GaloisFields.NumberFields.DecompositionGroups.PrimeOfEmbedding
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField DworkFamily.St
open LocalCorrespondence (lf)
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.decComm

variable {F L : Fld} [NumberField F] [NumberField L]

theorem stab_of {G : Type} [Group G] [MulSemiringAction G (𝓞 L)] (P : Ideal (𝓞 L)) (σ : G)
    (hσ : ∀ z : 𝓞 L, σ • z ∈ P ↔ z ∈ P) : σ ∈ MulAction.stabilizer G P := by
  rw [MulAction.mem_stabilizer_iff]
  ext z
  rw [Ideal.pointwise_smul_eq_comap, Ideal.mem_comap]
  show σ⁻¹ • z ∈ P ↔ z ∈ P
  rw [← hσ (σ⁻¹ • z), smul_inv_smul]

theorem commutator_mem_inertia₂ (h : F ≤ L) (p : Ideal (𝓞 F)) [p.IsMaximal] (P : Ideal (𝓞 L)) [P.IsMaximal]
    (hP : letI := ArtinGalois.alg h; P.under (𝓞 F) = p) (a b : letI := ArtinGalois.alg h; L ≃ₐ[F] L)
    (ha : letI := ArtinGalois.alg h; a ∈ MulAction.stabilizer (L ≃ₐ[F] L) P)
    (hb : letI := ArtinGalois.alg h; b ∈ MulAction.stabilizer (L ≃ₐ[F] L) P) :
    letI := ArtinGalois.alg h; a * b * a⁻¹ * b⁻¹ ∈ P.inertia (L ≃ₐ[F] L) := by
  letI := ArtinGalois.alg h
  haveI : P.LiesOver p := ⟨hP.symm⟩
  haveI : SMulCommClass (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) := ⟨fun σ a x => RingOfIntegers.ext (by
    show σ (algebraMap F L (a : F) * (x : L)) = algebraMap F L (a : F) * σ (x : L)
    rw [map_mul, AlgEquiv.commutes])⟩
  letI := Ideal.Quotient.field P
  letI := Ideal.Quotient.field p
  let S := MulAction.stabilizer (L ≃ₐ[F] L) P
  let φ := Ideal.Quotient.stabilizerHom P p (L ≃ₐ[F] L)
  have hk : (⟨a, ha⟩ : S) * ⟨b, hb⟩ * (⟨a, ha⟩ : S)⁻¹ * (⟨b, hb⟩ : S)⁻¹ ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
    have hc : φ ⟨a, ha⟩ * φ ⟨b, hb⟩ = φ ⟨b, hb⟩ * φ ⟨a, ha⟩ := IsCyclic.commGroup.mul_comm _ _
    rw [hc]
    group
  rw [← Ideal.Quotient.map_ker_stabilizer_subtype P p]
  exact ⟨_, hk, rfl⟩

theorem inertia_eq_one₂ (h : F ≤ L) (hgal : letI := ArtinGalois.alg h; IsGalois F L) (u : RamanujanSelberg.Pl F) (hu : ArtinGalois.BrauerParameterFamilies.UnrIn F L h u)
    (P : Ideal (𝓞 L)) [P.IsMaximal] (hP : letI := ArtinGalois.alg h; P.under (𝓞 F) = u.asIdeal)
    (σ : letI := ArtinGalois.alg h; L ≃ₐ[F] L) (hσ : letI := ArtinGalois.alg h; σ ∈ P.inertia (L ≃ₐ[F] L)) : σ = 1 := by
  letI := ArtinGalois.alg h
  haveI := hgal
  haveI : P.LiesOver u.asIdeal := ⟨hP.symm⟩
  haveI : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ (𝓞 F) (𝓞 L) F L
  have hne : P ≠ ⊥ := (Ideal.bot_lt_of_maximal P (RingOfIntegers.not_isField L)).ne'
  have hcard : Nat.card (P.inertia (L ≃ₐ[F] L)) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) u.asIdeal P,
      Ideal.ramificationIdxIn_eq_ramificationIdx u.asIdeal P (L ≃ₐ[F] L)]
    exact hu ⟨P, inferInstance, hne⟩ hP
  have := Subgroup.eq_bot_of_card_eq _ hcard
  exact Subgroup.mem_bot.1 (this ▸ hσ)

section
variable [Algebra F L] (hal : ∀ x : F, ((algebraMap F L x : L) : Qb) = (x : Qb)) [Normal F L]
include hal

theorem R_stab (u : RamanujanSelberg.Pl F) (i : Qb →+* (lf u).Kb) (γ : AbsGaloisRat) (hγF : γ ∈ F.fixingSubgroup) (g : (lf u).W)
    (hγ : RegularReciprocity.St.IsWeilGroupImage i g γ) :
    ArtinGaloisProofs.CyclicStepCharacters.R hal ⟨γ, hγF⟩ ∈ MulAction.stabilizer (L ≃ₐ[F] L) (PI (L := L) u i) := by
  apply stab_of
  intro z
  rw [mem_primeOfEmbedding, mem_primeOfEmbedding]
  have e : (((ArtinGaloisProofs.CyclicStepCharacters.R hal ⟨γ, hγF⟩ • z : 𝓞 L) : L) : Qb) = γ ((z : L) : Qb) :=
    ArtinGaloisProofs.CyclicStepCharacters.R_apply hal _ _
  rw [e, hγ, ← spectralNorm_eq_of_equiv g.1.1]
end

end ArtinGaloisProofs.decComm
