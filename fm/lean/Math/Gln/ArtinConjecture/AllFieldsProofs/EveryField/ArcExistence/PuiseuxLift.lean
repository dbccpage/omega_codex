import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.NewtonPuiseuxRoot
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial PowerSeries IntermediateField

namespace ArtinAllFieldsProofs.ArcExistence

namespace PuiseuxLift

open NewtonPuiseuxRoot

theorem ex_injective {k : Type} [Field k] (e : ℕ) (he : e ≠ 0) :
    Function.Injective (ex e he : k⟦X⟧ →+* k⟦X⟧) := by
  intro a b hab
  ext n
  have := congrArg (PowerSeries.coeff (e * n)) hab
  rwa [coeff_ex, coeff_ex, if_pos (dvd_mul_right e n), if_pos (dvd_mul_right e n),
    Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero he)] at this

theorem lift_domain {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {S T : Type} [CommRing S] [IsDomain S] [CommRing T] [IsDomain T] [Algebra S T]
    [Module.Finite S T] (hST : Function.Injective (algebraMap S T))
    (ψ : S →+* k⟦X⟧) (hψ : Function.Injective ψ) :
    ∃ (e : ℕ) (he : e ≠ 0) (β : T →+* k⟦X⟧), β.comp (algebraMap S T) = (ex e he).comp ψ := by
  classical
  haveI hK0 : CharZero (LaurentSeries k) :=
    charZero_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective
  let K := LaurentSeries k
  let Ω := AlgebraicClosure K
  let am : k⟦X⟧ →+* K := algebraMap k⟦X⟧ K
  have am_inj : Function.Injective am := IsFractionRing.injective k⟦X⟧ K
  let φ : S →+* K := am.comp ψ
  letI : Algebra S Ω := ((algebraMap K Ω).comp φ).toAlgebra
  have hSΩ : Function.Injective (algebraMap S Ω) :=
    (algebraMap K Ω).injective.comp (am_inj.comp hψ)
  have : Module.IsTorsionFree S Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr hSΩ
  have : Module.IsTorsionFree S T := Module.isTorsionFree_iff_algebraMap_injective.mpr hST
  have : Algebra.IsAlgebraic S T := inferInstance
  let lam : T →ₐ[S] Ω := IsAlgClosed.lift
  have hlamS : ∀ a : S, lam (algebraMap S T a) = algebraMap K Ω (φ a) := fun a => lam.commutes a
  obtain ⟨G, hG⟩ := (Module.Finite.fg_top : (⊤ : Submodule S T).FG)
  let F : IntermediateField K Ω := IntermediateField.adjoin K ((lam : T → Ω) '' (G : Set T))
  have hmem : ∀ t : T, lam t ∈ F := by
    intro t
    have ht : t ∈ Submodule.span S (G : Set T) := by rw [hG]; exact Submodule.mem_top
    induction ht using Submodule.span_induction with
    | mem x hx => exact IntermediateField.subset_adjoin K _ ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact zero_mem F
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, hlamS]
      exact mul_mem (IntermediateField.algebraMap_mem F (φ a)) hx
  have hcompS : (algebraMap K Ω).comp φ = lam.toRingHom.comp (algebraMap S T) :=
    RingHom.ext fun a => (hlamS a).symm
  have hint : ∀ t : T, IsIntegral K (lam t) := fun t =>
    IsIntegral.map_of_comp_eq φ lam.toRingHom hcompS (Algebra.IsIntegral.isIntegral t)
  have : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨x, _, rfl⟩; exact hint x)
  obtain ⟨θ0, hθ0⟩ := Field.exists_primitive_element K F
  have hθ0alg : IsAlgebraic k⟦X⟧ θ0 :=
    (IsFractionRing.isAlgebraic_iff k⟦X⟧ K F).2 (Algebra.IsAlgebraic.isAlgebraic θ0)
  obtain ⟨y, hy0, hyint⟩ := hθ0alg.exists_integral_multiple
  let θ : F := y • θ0
  have hθK : K⟮θ⟯ = ⊤ := by
    rw [eq_top_iff, ← hθ0, IntermediateField.adjoin_simple_le_iff]
    have hyK : algebraMap K F (am y) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap K F).injective]
      exact fun h => hy0 (am_inj (h.trans (map_zero am).symm))
    have hθ0eq : θ0 = (algebraMap K F (am y))⁻¹ * θ := by
      show θ0 = (algebraMap K F (am y))⁻¹ * (y • θ0)
      rw [Algebra.smul_def, ← mul_assoc, IsScalarTower.algebraMap_apply k⟦X⟧ K F,
        inv_mul_cancel₀ hyK, one_mul]
    rw [hθ0eq]
    exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.mem_adjoin_simple_self K θ)
  let m0 := minpoly k⟦X⟧ θ
  have hbaseMonic : m0.Monic := minpoly.monic hyint
  have hyp445 : 0 < m0.natDegree := minpoly.natDegree_pos hyint
  obtain ⟨e, he, r, hr⟩ := exists_newtonPuiseux_root m0.natDegree m0 hbaseMonic rfl hyp445
  have hg_inj : Function.Injective (am.comp (ex e he)) := am_inj.comp (ex_injective e he)
  let ρ : K →+* K := IsFractionRing.lift hg_inj
  have hρam : ∀ x, ρ (am x) = am (ex e he x) := fun x => IsFractionRing.lift_algebraMap hg_inj x
  have hθintK : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hmin : minpoly K θ = m0.map am := minpoly.isIntegrallyClosed_eq_field_fractions' K hyint
  have hroot : (minpoly K θ).eval₂ ρ (am r) = 0 := by
    have hcomp : ρ.comp am = am.comp (ex e he) := RingHom.ext hρam
    rw [hmin, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hr, map_zero]
  let eqv : F ≃ₐ[K] AdjoinRoot (minpoly K θ) :=
    ((IntermediateField.topEquiv).symm.trans (IntermediateField.equivOfEq hθK.symm)).trans
      (IntermediateField.adjoinRootEquivAdjoin K hθintK).symm
  let χ : F →+* K := (AdjoinRoot.lift ρ (am r) hroot).comp (eqv : F →+* AdjoinRoot (minpoly K θ))
  have hχ : ∀ c : K, χ (algebraMap K F c) = ρ c := by
    intro c
    show AdjoinRoot.lift ρ (am r) hroot (eqv (algebraMap K F c)) = ρ c
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.lift_of hroot
  let lamF : T →+* F := lam.toRingHom.codRestrict F hmem
  let β0 : T →+* K := χ.comp lamF
  have hβ0S : ∀ a : S, β0 (algebraMap S T a) = am (ex e he (ψ a)) := by
    intro a
    have h1 : lamF (algebraMap S T a) = algebraMap K F (φ a) := by
      apply Subtype.ext
      show lam (algebraMap S T a) = algebraMap K Ω (φ a)
      exact hlamS a
    show χ (lamF (algebraMap S T a)) = am (ex e he (ψ a))
    rw [h1, hχ]
    exact hρam (ψ a)
  have hcomp2 : (algebraMap k⟦X⟧ K).comp ((ex e he).comp ψ) = β0.comp (algebraMap S T) :=
    RingHom.ext fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hβ0S]
  have hrange : ∀ t : T, β0 t ∈ am.range := by
    intro t
    have hi : IsIntegral k⟦X⟧ (β0 t) :=
      IsIntegral.map_of_comp_eq ((ex e he).comp ψ) β0 hcomp2 (Algebra.IsIntegral.isIntegral t)
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    exact ⟨z, hz⟩
  let β0' : T →+* am.range := β0.codRestrict am.range hrange
  have hbij : Function.Bijective am.rangeRestrict :=
    ⟨fun a b h => am_inj (congrArg Subtype.val h), am.rangeRestrict_surjective⟩
  let E := RingEquiv.ofBijective am.rangeRestrict hbij
  have key : ∀ t, am (E.symm (β0' t)) = β0 t := by
    intro t
    have := congrArg Subtype.val (E.apply_symm_apply (β0' t))
    exact this
  refine ⟨e, he, E.symm.toRingHom.comp β0', ?_⟩
  refine RingHom.ext fun a => am_inj ?_
  show am (E.symm (β0' (algebraMap S T a))) = am (ex e he (ψ a))
  rw [key, hβ0S]

theorem lift_arc {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {R B : Type} [CommRing R] [CommRing B] [IsDomain B] (s : R →+* B) (hs : s.Finite)
    (α : R →+* k⟦X⟧) (hk : RingHom.ker s ≤ RingHom.ker α) :
    ∃ (e : ℕ) (he : e ≠ 0) (β : B →+* k⟦X⟧), β.comp s = (ex e he).comp α := by
  classical
  letI : Algebra R B := s.toAlgebra
  have : Module.Finite R B := hs
  have hP : (RingHom.ker α).IsPrime := RingHom.ker_isPrime α
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker α) (⊥ : Ideal B)
    (by
      intro x hx
      apply hk
      rw [Ideal.mem_comap, Ideal.mem_bot] at hx
      exact hx)
  have hle : RingHom.ker α ≤ Q.comap s := le_of_eq hQP.symm
  let fq : R ⧸ RingHom.ker α →+* B ⧸ Q := Ideal.quotientMap Q s hle
  have hf_inj : Function.Injective fq := Ideal.quotientMap_injective' (le_of_eq hQP)
  letI : Algebra (R ⧸ RingHom.ker α) (B ⧸ Q) := fq.toAlgebra
  have hcm : fq.comp (Ideal.Quotient.mk (RingHom.ker α)) = (Ideal.Quotient.mk Q).comp s :=
    Ideal.quotientMap_comp_mk hle
  have hfin : fq.Finite := by
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (RingHom.ker α))
    rw [hcm]
    exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hs
  have : Module.Finite (R ⧸ RingHom.ker α) (B ⧸ Q) := hfin
  obtain ⟨e, he, β1, hβ1⟩ := lift_domain (k := k) (S := R ⧸ RingHom.ker α) (T := B ⧸ Q) hf_inj
    (RingHom.kerLift α) (RingHom.kerLift_injective α)
  refine ⟨e, he, β1.comp (Ideal.Quotient.mk Q), RingHom.ext fun x => ?_⟩
  have h1 := congrArg (fun g => g (Ideal.Quotient.mk (RingHom.ker α) x)) hβ1
  have h2 : fq (Ideal.Quotient.mk (RingHom.ker α) x) = Ideal.Quotient.mk Q (s x) :=
    congrArg (fun g => g x) hcm
  simp only [RingHom.comp_apply] at h1 ⊢
  rw [← h2]
  rw [RingHom.kerLift_mk] at h1
  exact h1

end PuiseuxLift
end ArtinAllFieldsProofs.ArcExistence
