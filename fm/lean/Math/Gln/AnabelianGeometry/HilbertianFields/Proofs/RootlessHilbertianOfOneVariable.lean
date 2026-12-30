import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial Filter

theorem exists_irreducible_forcing_no_roots (hsep : HilbertianFields.GenericallySeparableIffSeparable) (hscl : HilbertianFields.MonicLiftOfScaledMinpoly) (hprm : HilbertianFields.SplittingFieldPrimitiveElement) (K : Type) [Field K] (H : Finset K[X][X])
    (hH : ∀ h ∈ H, h.Monic ∧ IsGenericallySeparable h ∧ ∀ x, ¬ h.IsRoot x) :
    ∃ f : K[X][X], f.Monic ∧ Irreducible f ∧ (f.map (algebraMap _ (RatFunc K))).Separable ∧
      ∀ (Ω : Type) [Field Ω] (φ : K[X] →+* Ω), Function.Injective φ → Irreducible (f.map φ) →
        ∀ h ∈ H, ∀ x : Ω, h.eval₂ φ x ≠ 0 := by
  classical
  have hι : Function.Injective (algebraMap K[X] (RatFunc K)) := IsFractionRing.injective _ _
  obtain ⟨θ, hθ, hP⟩ := hprm (RatFunc K) (H.image (Polynomial.map (algebraMap K[X] (RatFunc K)))) (by
    intro h hh
    obtain ⟨h', hh', rfl⟩ := Finset.mem_image.1 hh
    exact (hsep _ _ _ h' hι).1 (hH h' hh').2.1)
  obtain ⟨f, d, hd, hfm, hfs, hf⟩ := hscl K[X] (RatFunc K) (AlgebraicClosure (RatFunc K)) (algebraMap _ _) θ hι
    (fun z => ⟨z.num, z.denom, (RatFunc.num_div_denom z).symm⟩) hθ
  have hint : IsIntegral (RatFunc K) (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))
      (algebraMap K[X] (RatFunc K) d) * θ) := Algebra.IsIntegral.isIntegral _
  have hirr : Irreducible f :=
    Monic.irreducible_of_irreducible_map (algebraMap K[X] (RatFunc K)) f hfm (by
      rw [hf]; exact minpoly.irreducible hint)
  refine ⟨f, hfm, hirr, (hsep _ _ _ f hι).1 hfs, ?_⟩
  intro Ω _ φ hφ hI h hh x hx
  obtain ⟨ψ, hψ⟩ : ∃ ψ : RatFunc K →+* Ω, ψ.comp (algebraMap K[X] (RatFunc K)) = φ :=
    ⟨IsFractionRing.lift hφ, RingHom.ext fun p => IsFractionRing.lift_algebraMap hφ p⟩
  letI : Algebra (RatFunc K) Ω := ψ.toAlgebra
  have hal : algebraMap (RatFunc K) Ω = ψ := rfl
  have hJ := hP (algebraMap K[X] (RatFunc K) d) Ω ((map_ne_zero_iff _ hι).2 hd) (by
    rw [← hf, hal, Polynomial.map_map, hψ]
    exact hI)
  have hr : aeval x (h.map (algebraMap K[X] (RatFunc K))) = 0 := by
    rw [aeval_def, eval₂_map, hal, hψ]
    exact hx
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.1 (hJ _ (Finset.mem_image_of_mem _ hh) _ hr)
  rw [← hz, aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap (RatFunc K) Ω).injective,
    coe_aeval_eq_eval, eval_map] at hr
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨h, (hH h hh).1, hr⟩ : IsIntegral K[X] z)
  rw [eval₂_at_apply, map_eq_zero_iff _ hι] at hr
  exact (hH h hh).2.2 r hr

theorem exists_ultrafilter_avoiding_polynomial_zeros (K : Type) [Field K] (A : Set K) (hA : A.Infinite) : ∃ U : Ultrafilter K, (∀ᶠ a in (U : Filter K), a ∈ A) ∧
    ∀ p : K[X], p ≠ 0 → ∀ᶠ a in (U : Filter K), p.eval a ≠ 0 := by
  classical
  haveI hne : (cofinite ⊓ principal A).NeBot := by
    rw [← frequently_mem_iff_neBot]
    exact frequently_cofinite_iff_infinite.2 hA
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (cofinite ⊓ principal A)
  refine ⟨U, (hU.trans inf_le_right) (mem_principal_self _), fun p hp => ?_⟩
  refine Eventually.filter_mono (hU.trans inf_le_left) (eventually_cofinite.2 ?_)
  refine Set.Finite.subset p.roots.toFinset.finite_toSet fun a ha => ?_
  have h0 : p.eval a = 0 := by simpa using ha
  simpa [hp] using h0

theorem exists_ringHom_polynomial_values (K : Type) [Field K] : ∃ ev : K[X] →+* (K → K),
    ∀ a, (Pi.evalRingHom (fun _ : K => K) a).comp ev = evalRingHom a :=
  ⟨{ toFun := fun p a => p.eval a
     map_one' := by funext a; simp
     map_mul' := fun p q => by funext a; simp
     map_zero' := by funext a; simp
     map_add' := fun p q => by funext a; simp }, fun a => RingHom.ext fun _ => rfl⟩

theorem rootlessHilbertianOfOneVariable_of_primitiveElement (hsep : HilbertianFields.GenericallySeparableIffSeparable) (hlos : HilbertianFields.LosTheoremIrreducibility) (hscl : HilbertianFields.MonicLiftOfScaledMinpoly) (hprm : HilbertianFields.SplittingFieldPrimitiveElement) : HilbertianFields.RootlessHilbertianOfOneVariable := by
  classical
  intro K _ hone H g hg hH
  obtain ⟨f, hfm, hirr, hfs, hf⟩ := exists_irreducible_forcing_no_roots hsep hscl hprm K H hH
  obtain ⟨U, hU2, hU1⟩ := exists_ultrafilter_avoiding_polynomial_zeros K _ (hone f hfm hirr hfs)
  obtain ⟨ev, hev⟩ := exists_ringHom_polynomial_values K
  have hev' : ∀ p a, ev p a = p.eval a := fun p a => RingHom.congr_fun (hev a) p
  have hφ : Function.Injective ((ultrapowerMk₂ U).comp ev) := by
    intro p q hpq
    by_contra h0
    obtain ⟨a, ha, hb⟩ := ((hU1 _ (sub_ne_zero.2 h0)).and ((ultrapower_eq_iff U (ev p) (ev q)).1 hpq)).exists
    rw [hev', hev'] at hb
    exact ha (by rw [eval_sub, hb, sub_self])
  have hI0 : Irreducible ((f.map ev).map (ultrapowerMk₂ U)) := by
    refine (hlos K K U (f.map ev)).2 (hU2.mono fun a ha => ?_)
    rw [Polynomial.map_map, hev]
    exact ha
  rw [Polynomial.map_map] at hI0
  have hI := hf (FieldUltrapower₂ U K) ((ultrapowerMk₂ U).comp ev) hφ hI0
  by_contra hcon
  have h1 : ∀ᶠ a in (U : Filter K), ∃ h ∈ H, ∃ x, h.evalEval a x = 0 := by
    refine (hU1 g hg).mono fun a ha => ?_
    by_contra h2
    exact hcon ⟨a, ha, fun h hh x hx => h2 ⟨h, hh, x, hx⟩⟩
  obtain ⟨h, hh, h2⟩ : ∃ h ∈ H, ∀ᶠ a in (U : Filter K), ∃ x, h.evalEval a x = 0 := by
    by_contra h3
    have h4 : ∀ᶠ a in (U : Filter K), ∀ h ∈ H, ¬ ∃ x, h.evalEval a x = 0 :=
      (eventually_all_finset H).2 fun h hh => Ultrafilter.eventually_not.2 fun h5 => h3 ⟨h, hh, h5⟩
    obtain ⟨a, ⟨h, hh, h5⟩, h6⟩ := (h1.and h4).exists
    exact h6 h hh h5
  obtain ⟨x, hx⟩ : ∃ x : K → K, ∀ᶠ a in (U : Filter K), h.evalEval a (x a) = 0 :=
    ⟨fun a => if h3 : ∃ x, h.evalEval a x = 0 then h3.choose else 0, h2.mono fun a ha => by
      simp only [dif_pos ha]
      exact ha.choose_spec⟩
  have h5 : ultrapowerMk₂ U (h.eval₂ ev x) = ultrapowerMk₂ U 0 := by
    refine (ultrapower_eq_iff U _ _).2 (hx.mono fun a ha => ?_)
    have h3 := Polynomial.hom_eval₂ h ev (Pi.evalRingHom (fun _ : K => K) a) x
    rw [hev, eval₂_eq_eval_map (evalRingHom a), map_evalRingHom_eval] at h3
    exact h3.trans ha
  exact hI h hh (ultrapowerMk₂ U x) ((Polynomial.hom_eval₂ h ev (ultrapowerMk₂ U) x).symm.trans (h5.trans (ultrapowerMk₂ U).map_zero))

end HilbertianFields.HilbertianProofs
