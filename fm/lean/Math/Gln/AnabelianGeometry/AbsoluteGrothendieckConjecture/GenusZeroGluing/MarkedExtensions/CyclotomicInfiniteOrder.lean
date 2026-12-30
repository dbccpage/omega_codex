import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.FrobeniusElementStatementKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.DensityOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.QuotientExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Topology

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm Chi)
open NumberField IsDedekindDomain
variable (l : ℕ) [Fact l.Prime]

theorem isClosed_embeddingDecompositionGroup {k : Type} [Field k] (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] (ι : Kb k →+* Ω) :
    IsClosed (EmbeddingDecompositionGroup K ι : Set (AbsGaloisGroup₂ k)) := by
  have e : (EmbeddingDecompositionGroup K ι : Set (AbsGaloisGroup₂ k)) = ⋂ z ∈ {z : Kb k | ∃ c : K, ι z = algebraMap K Ω c},
      (fun σ : AbsGaloisGroup₂ k => σ z) ⁻¹' {z} := by
    ext σ
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h z ⟨c, hc⟩ => h z c hc, fun h z c hc => h z ⟨c, hc⟩⟩
  rw [e]
  exact isClosed_biInter fun z _ => (AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.ge_ev_lc z).isClosed_fiber z

theorem co_inf (hK : dn_Key_Cut) : dn_Inf l := by
  rintro k _ _ v D ⟨K, _, _, w, Ω, _, _, ι, h1, h2, rfl⟩ hl
  have hp : l.Prime := Fact.out
  have lev : ∀ j : ℕ, ∃ δ ∈ EmbeddingDecompositionGroup K ι, Chi δ (l ^ j) (Nat.card (𝓞 k ⧸ v.asIdeal)) := by
    intro j
    have : NeZero (l ^ j) := ⟨pow_ne_zero j hp.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Kb k) (l ^ j)
    let L := FiniteGaloisIntermediateField.adjoin k ({ζ} : Set (Kb k))
    have hm : ζ ∈ L.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin k _ rfl
    have : NumberField L.toIntermediateField := NumberField.of_module_finite k _
    obtain ⟨Q, q1, q2, δ, hδ, hF⟩ := hK k v K w Ω ι h1 h2 L.toIntermediateField
    have z1 : (⟨ζ, hm⟩ : L.toIntermediateField) ^ l ^ j = 1 := Subtype.ext hζ.pow_eq_one
    let z : 𝓞 L.toIntermediateField :=
      ⟨⟨ζ, hm⟩, IsIntegral.of_pow (NeZero.pos (l ^ j)) (by rw [z1]; exact isIntegral_one)⟩
    have z2 : z ^ l ^ j = 1 := Subtype.ext z1
    have hQ : ((l ^ j : ℕ) : 𝓞 L.toIntermediateField) ∉ Q := by
      intro h
      rw [Nat.cast_pow] at h
      apply hl
      rw [← q2, Ideal.mem_comap, map_natCast]
      exact q1.mem_of_pow_mem j h
    have h3 := hF.apply_of_pow_eq_one z2 hQ
    rw [q2] at h3
    have h4 := algebraMap_galRestrict_apply (𝓞 k) (AlgEquiv.restrictNormalHom L.toIntermediateField δ) z
    have h5 : δ ζ = ζ ^ Nat.card (𝓞 k ⧸ v.asIdeal) := by
      have h6 : (galRestrict (𝓞 k) k L.toIntermediateField (𝓞 L.toIntermediateField)
        (AlgEquiv.restrictNormalHom L.toIntermediateField δ)) z = z ^ Nat.card (𝓞 k ⧸ v.asIdeal) := h3
      rw [h6, map_pow] at h4
      have h7 := congrArg (algebraMap L.toIntermediateField (Kb k)) h4
      rw [map_pow] at h7
      exact (AlgEquiv.restrictNormal_commutes δ L.toIntermediateField ⟨ζ, hm⟩).symm.trans h7.symm
    refine ⟨δ, hδ, fun ξ hξ => ?_⟩
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
    rw [map_pow, h5, ← pow_mul, ← pow_mul, mul_comm]
  have hc : Continuous fun σ : AbsGaloisGroup₂ k => (chi l k σ : ℤ_[l]) :=
    Units.continuous_val.comp (cyclotomicCharacter.continuous l k (Kb k))
  have hcl := ((isClosed_embeddingDecompositionGroup K ι).isCompact.image hc).isClosed
  have hmem : ((Nat.card (𝓞 k ⧸ v.asIdeal) : ℕ) : ℤ_[l]) ∈ (fun σ : AbsGaloisGroup₂ k => (chi l k σ : ℤ_[l])) '' (EmbeddingDecompositionGroup K ι) := by
    rw [← hcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨j, hj⟩ := PadicInt.exists_pow_neg_lt l hε
    obtain ⟨δ, hδ, h⟩ := lev j
    obtain ⟨t, ht⟩ := co_chi l h
    refine ⟨_, ⟨δ, hδ, rfl⟩, lt_of_le_of_lt ?_ hj⟩
    rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    exact ⟨t, by rw [ht, nsmul_eq_mul, Nat.cast_pow]; ring⟩
  obtain ⟨σ, hσ, e⟩ := hmem
  refine ⟨σ, hσ, fun h => ?_⟩
  obtain ⟨n, hn, h3⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h4 := congrArg (Units.val : ℤ_[l]ˣ → ℤ_[l]) h3
  have e' : (chi l k σ : ℤ_[l]) = (Nat.card (𝓞 k ⧸ v.asIdeal) : ℕ) := e
  rw [Units.val_pow_eq_pow_val, e', Units.val_one, ← Nat.cast_pow, Nat.cast_eq_one, Nat.pow_eq_one] at h4
  rcases h4 with h4 | h4
  · exact v.isPrime.ne_top (Ideal.Quotient.subsingleton_iff.1 (Nat.card_eq_one_iff_unique.1 h4).1)
  · omega

end AbsoluteGrothendieck.GenusZeroProLGluing
