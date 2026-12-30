import Gln.AnabelianGeometry.CoveringTowers.Algebra.Serre

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.RegularLocal

open IsLocalRing

section

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

private theorem isPrincipal_of_isStablyFree (I : Ideal R) [Module.IsStablyFree R I] :
    I.IsPrincipal := by
  obtain rfl | hI := eq_or_ne I ⊥
  · infer_instance
  obtain ⟨c, hc⟩ := Submodule.nonzero_mem_of_bot_lt hI.bot_lt
  obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod R I
  let i : I × N →ₗ[R] R × N := I.subtype.prodMap .id
  let j (a : I) : R × N →ₗ[R] I × N := (LinearMap.toSpanSingleton R I a).prodMap .id
  have e : (R × N) ≃ₗ[R] I × N := .ofFinrankEq _ _ <| le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (f := j c)
      ((smul_left_injective R hc).prodMap Function.injective_id))
    (LinearMap.finrank_le_finrank_of_injective (f := i)
      (I.injective_subtype.prodMap Function.injective_id))
  let φ := i ∘ₗ e.toLinearMap
  refine ⟨φ.det, le_antisymm (fun a ha => Ideal.mem_span_singleton.2 ?_)
    (I.span_singleton_le_iff_mem.2 ?_)⟩
  · refine ⟨(e.symm.toLinearMap ∘ₗ j ⟨a, ha⟩).det, ?_⟩
    have : φ ∘ₗ e.symm.toLinearMap ∘ₗ j ⟨a, ha⟩ = (LinearMap.toSpanSingleton R R a).prodMap .id :=
      LinearMap.ext fun _ => by simp [φ, i, j]
    rw [← LinearMap.det_comp, this, LinearMap.det_prodMap]
    simp
  · let b := Module.finBasis R (R × N)
    obtain ⟨ψ, hψ⟩ : ∃ ψ, φ ∘ₗ ψ = φ.det • .id :=
      ⟨Matrix.toLin b b (LinearMap.toMatrix b b φ).adjugate, (LinearMap.toMatrix b b).injective <| by
        simp [LinearMap.toMatrix_comp b b b, Matrix.mul_adjugate]⟩
    have : ((φ ∘ₗ ψ) (1, 0)).1 ∈ I := (e _).1.2
    simpa [hψ] using this

private theorem projective_of_height_eq_one
    (h : ∀ (m : Ideal R) [m.IsMaximal], UniqueFactorizationMonoid (Localization.AtPrime m))
    (q : Ideal R) [hq : q.IsPrime] (h1 : q.height = 1) : Module.Projective R q := by
  have := Module.finitePresentation_of_finite R q
  refine Module.projective_of_localization_maximal' (fun m _ => Localization.AtPrime m)
    (fun m _ => q.map (algebraMap R (Localization.AtPrime m))) (fun m _ => Algebra.idealMap _ q)
    fun m _ => ?_
  have : (q.map (algebraMap R (Localization.AtPrime m))).IsPrincipal := by
    by_cases hd : Disjoint (m.primeCompl : Set R) q
    · have := IsLocalization.isPrime_of_isPrime_disjoint _ (Localization.AtPrime m) q hq hd
      exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
        ((IsLocalization.height_map_of_disjoint _ q hd).trans h1)
    · rw [← IsLocalization.map_algebraMap_ne_top_iff_disjoint _ (Localization.AtPrime m),
        not_not] at hd
      exact hd ▸ inferInstance
  exact .of_equiv (Ideal.isoBaseOfIsPrincipal
    (Ideal.map_ne_bot_of_ne_bot (Ideal.ne_bot_of_height_eq_one h1)))

end

theorem uniqueFactorizationMonoid (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    UniqueFactorizationMonoid R := by
  induction hd : ringKrullDim R using WellFoundedLT.induction generalizing R with | _ d ih
  by_cases hF : IsField R
  · let := hF.toField
    infer_instance
  obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 (maximalIdeal_not_le_sq hF)
  have := isDomain R
  have hp := prime_of_notMem_sq hx hx'
  let S := Localization.Away x
  have : IsDomain S := IsLocalization.Away.isDomain S hp.ne_zero
  have hS (m : Ideal S) [hm : m.IsMaximal] : UniqueFactorizationMonoid (Localization.AtPrime m) := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (.powers x)
      (Localization.AtPrime m) m
    have := of_isLocalization (m.under R) (Localization.AtPrime m)
    refine ih _ ?_ _ rfl
    rw [← hd, IsLocalization.AtPrime.ringKrullDim_eq_height (m.under R),
      ← maximalIdeal_height_eq_ringKrullDim, WithBot.coe_lt_coe]
    exact Ideal.height_strict_mono_of_isPrime ((le_maximalIdeal_of_isPrime _).lt_of_not_ge fun h =>
      hm.ne_top (m.eq_top_of_isUnit_mem (h hx) (IsLocalization.Away.algebraMap_isUnit x)))
  refine (UniqueFactorizationMonoid.iff_of_isLocalizationAway_of_prime hp S).2
    (.of_forall_isPrincipal_of_height_eq_one fun q _ h1 => ?_)
  have := projective_of_height_eq_one hS q h1
  have e := (IsLocalizedModule.isBaseChange (.powers x) S (Algebra.idealMap S (q.under R))).equiv ≪≫ₗ
    .ofEq _ _ (IsLocalization.map_under (.powers x) S q)
  have := Module.Projective.of_equiv e.symm
  obtain ⟨n, hn⟩ := exists_projectiveDimensionLE R (q.under R)
  have := hn.isStablyFree_baseChange S
  have := Module.IsStablyFree.equiv e
  exact isPrincipal_of_isStablyFree q

end MainClauses.AnabelianReciprocity.Tower.RegularLocal
