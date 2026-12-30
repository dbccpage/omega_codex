import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinAllFields.EisensteinLadder.Sds
open ArtinSoluble IsLocalRing Function
variable (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]

theorem exists_blowUp : ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsNoetherianRing A) (f : R →+* A) (t : A),
    Injective f ∧ ¬ IsUnit t ∧ maximalIdeal R ≤ (Ideal.span {t}).comap f := by
  obtain ⟨V, _, _, _, g, inj, _⟩ : ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (g : R →+* V), Injective g ∧ IsLocalHom g := by
    obtain ⟨V, h, l⟩ := exists_factor_valuationRing (algebraMap R (FractionRing R))
    exact ⟨V, inferInstance, inferInstance, inferInstance, (algebraMap R _).codRestrict V.toSubring h,
      fun _ _ e => IsFractionRing.injective R (FractionRing R) congr($(e).1), l⟩
  let := g.toAlgebra
  have fg := (maximalIdeal R).fg_of_isNoetherianRing
  obtain ⟨t, ht⟩ := (IsBezout.isPrincipal_of_FG _ (fg.map g)).principal
  choose! c hc using fun y (h : y ∈ maximalIdeal R) => Ideal.mem_span_singleton.1 (ht.le (Ideal.mem_map_of_mem g h))
  obtain ⟨s, hs⟩ := fg
  let A := Algebra.adjoin R (insert t (c '' s))
  exact ⟨A, inferInstance, inferInstance, isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, (s.finite_toSet.image c).insert t, rfl⟩),
    algebraMap R A, ⟨t, Algebra.subset_adjoin (.inl rfl)⟩, fun _ _ e => inj congr($(e).1),
    fun u => map_maximalIdeal_le g (ht.ge (Ideal.mem_span_singleton_self t)) (u.map A.val),
    hs.ge.trans (Ideal.span_le.2 fun y hy => Ideal.mem_comap.2 <| Ideal.mem_span_singleton.2
      ⟨⟨c y, Algebra.subset_adjoin (.inr ⟨y, hy, rfl⟩)⟩, Subtype.ext (hc y (hs.le (Ideal.subset_span hy)))⟩)⟩

theorem pow_le_span {t x : R} (ht : t ∈ maximalIdeal R) (h : maximalIdeal R ≤ (Ideal.span {t}).radical) (hx : x ≠ 0) :
    ∃ k : ℕ, maximalIdeal R ^ k ≤ Ideal.span {x} := by
  have le := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes_of_isLocalRing (Ideal.span {t})
    ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).2 ht⟩, fun P hP _ => h.trans (hP.1.radical_le_iff.2 hP.2)⟩
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.2 (by rw [← maximalIdeal_height_eq_ringKrullDim]; exact_mod_cast le)
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (Ideal.fg_of_isNoetherianRing _)
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun P hP => (eq_maximalIdeal (hP.2.isMaximal_of_ne_bot fun e => hx (e.le (hP.1 (Ideal.mem_span_singleton_self x))))).ge

theorem exists_complete : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : CA.IsCNL B) (f : R →+* B),
    Injective f ∧ maximalIdeal B = (maximalIdeal R).map f := by
  obtain ⟨q, _, hq⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective (f := algebraMap R (AdicCompletion (maximalIdeal R) R))
    (AdicCompletion.of_injective _ _) ⊥ (by rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl)
  have := CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  refine ⟨_ ⧸ q, inferInstance, inferInstance, this, (Ideal.Quotient.mk q).comp (algebraMap R _),
    (injective_iff_map_eq_zero _).2 fun _ h => hq.le (Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 h)), ?_⟩
  rw [← Ideal.map_map, ← AdicCompletion.maximalIdeal_eq_map, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]

theorem exists_dominate : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : CA.IsCNL B) (f : R →+* B),
    Injective f ∧ maximalIdeal R ≤ (maximalIdeal B).comap f ∧ ∀ x ≠ 0, ∃ k : ℕ, maximalIdeal B ^ k ≤ Ideal.span {x} := by
  obtain ⟨A, _, _, _, f, t, inj, nu, le⟩ := exists_blowUp R
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes (Ideal.span_singleton_ne_top nu)
  have := hP.1.1
  obtain ⟨B, _, _, _, g, inj', e⟩ := exists_complete (Localization.AtPrime P)
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at e
  have mem {a} (h : a ∈ Ideal.span {t}) := e.ge (Ideal.mem_map_of_mem g (Ideal.mem_map_of_mem _ (hP.1.2 h)))
  refine ⟨B, inferInstance, inferInstance, inferInstance, (g.comp (algebraMap A _)).comp f,
    (inj'.comp (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)).comp inj, fun _ h => mem (le h),
    fun x => pow_le_span B (mem (Ideal.mem_span_singleton_self t)) ?_⟩
  rw [e, ← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ P _ hP]
  exact (Ideal.map_radical_le g).trans (by simp [Ideal.map_span])

end ArtinAllFields.EisensteinLadder.Sds
