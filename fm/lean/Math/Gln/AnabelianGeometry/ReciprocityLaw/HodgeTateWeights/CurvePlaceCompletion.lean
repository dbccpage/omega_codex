import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.CurvePlace
open NumberField IsDedekindDomain IntermediateField

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

section normed
variable {F : Type} [NormedField F] [IsUltrametricDist F] (f : K →+* F)

omit [NumberField K] in
theorem norm_integer_le_one (x : 𝓞 K) : ‖f x‖ ≤ 1 := by
  have h : IsIntegral ℤ (f x) := map_isIntegral_int f x.isIntegral_coe
  exact (Valuation.integer.integers (NormedField.valuation (K := F))).mem_of_integral h.tower_top

variable (hf : ∀ x ∈ v.asIdeal, ‖f (x : K)‖ < 1)
include hf

theorem norm_eq_one_of_notMem {x : 𝓞 K} (hx : x ∉ v.asIdeal) : ‖f x‖ = 1 := by
  refine (norm_integer_le_one f x).antisymm (not_lt.1 fun h => ?_)
  obtain ⟨y, z, hz, e⟩ := v.isMaximal.exists_inv hx
  have e' : f y * f x + f z = 1 := by simpa using congrArg (fun t : 𝓞 K => f t) e
  have h1 := IsUltrametricDist.norm_add_le_max (f y * f x) (f z)
  rw [e', norm_one, norm_mul] at h1
  exact h1.not_gt (max_lt
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_integer_le_one f y)).trans_lt h) (hf z hz))

theorem isEquiv_place : (place (FinitePlace.embedding (K := K) v)).IsEquiv (place f) := by
  have hlt := FinitePlace.norm_lt_one_iff_mem K v
  refine AbsoluteValue.isEquiv_of_lt_one_imp ?_ fun x hx => ?_
  · obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    exact ⟨x, by simpa using h0, ((hlt x).2 hx).ne⟩
  rw [place_apply] at hx ⊢
  obtain ⟨n, d, h | h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq x
  · have hd := (FinitePlace.norm_eq_one_iff_notMem K v d.1).2 d.2
    have hn : ‖f (algebraMap (𝓞 K) K n)‖ < 1 :=
      hf n ((hlt n).1 (by rwa [← h, map_mul, norm_mul, hd, mul_one]))
    rwa [← h, map_mul, norm_mul, norm_eq_one_of_notMem v f hf d.2, mul_one] at hn
  · refine (d.2 ((hlt d.1).1 ?_)).elim
    rw [← h, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (FinitePlace.norm_le_one K v n)).trans_lt hx

theorem exists_extension [CompleteSpace F] : ∃ j : v.adicCompletion K →+* F,
    (∀ x, j (algebraMap K _ x) = f x) ∧ IsUniformInducing j := by
  let w := place (FinitePlace.embedding (K := K) v)
  let e := (FinitePlace.embedding (K := K) v).comp (WithAbs.equiv w).toRingHom
  let g := f.comp (WithAbs.equiv w).toRingHom
  have he : IsUniformInducing e := (AddMonoidHomClass.isometry_of_norm e fun _ => rfl).isUniformInducing
  have hd : DenseRange e := (v.denseRange_algebraMap K).mono <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨(WithAbs.equiv w).symm x, rfl⟩
  have hi := AddMonoidHomClass.isometry_of_norm (f.comp (WithAbs.equiv (place f)).toRingHom)
    fun _ => rfl
  have hg : IsUniformInducing g := AddMonoidHom.isUniformInducing_of_isInducing
    (hi.isEmbedding.comp (isEquiv_place v f hf).isEmbedding_equivWithAbs).isInducing
  exact ⟨IsDenseInducing.extendRingHom he hd hg.uniformContinuous,
    fun x => (he.isDenseInducing hd).extend_eq hg.uniformContinuous.continuous
      ((WithAbs.equiv w).symm x),
    (he.isDenseInducing hd).isUniformInducing_extend he hg⟩

end normed

variable {ℓ : ℕ} [Fact ℓ.Prime] (f : K →+* PadicAlgCl ℓ)

theorem finiteDimensional_adjoin_range : FiniteDimensional ℚ_[ℓ] (adjoin ℚ_[ℓ] (Set.range f)) := by
  let b := Module.finBasis ℚ K
  have h : adjoin ℚ_[ℓ] (Set.range f) = adjoin ℚ_[ℓ] (Set.range (f ∘ b)) := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (Set.range_comp_subset_range _ _))
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩)
  rw [h]
  exact finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem exists_completion_equiv (hf : ∀ x ∈ v.asIdeal, ‖f (x : K)‖ < 1) :
    ∃ j : v.adicCompletion K ≃+* adjoin ℚ_[ℓ] (Set.range f),
      ∀ x, (j (algebraMap K _ x) : PadicAlgCl ℓ) = f x := by
  have := finiteDimensional_adjoin_range f
  set k := adjoin ℚ_[ℓ] (Set.range f)
  have : CompleteSpace k := FiniteDimensional.complete ℚ_[ℓ] k
  obtain ⟨j, hj, hu⟩ := exists_extension v (f.codRestrict k fun x => subset_adjoin _ _ ⟨x, rfl⟩) hf
  let j' := (algebraMap k (PadicAlgCl ℓ)).comp j
  have hj' (x) : j' (algebraMap K _ x) = f x := congrArg Subtype.val (hj x)
  have hc : IsClosed (Set.range j') :=
    (isUniformEmbedding_subtype_val.isUniformInducing.comp hu).isComplete_range.isClosed
  have hle : k.toSubfield ≤ j'.fieldRange := by
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact (Padic.denseRange_ratCast ℓ).induction_on x
        (hc.preimage (continuous_algebraMap ℚ_[ℓ] _)) fun q => ⟨q, by simp only [map_ratCast]⟩
    · exact ⟨_, hj' x⟩
  exact ⟨.ofBijective j ⟨j.injective, fun y => (hle y.2).imp fun _ => Subtype.ext⟩, hj'⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.CurvePlace
