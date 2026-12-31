import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial Filter

theorem GenericIrreducibility₂.irreducible_map_ultrapower_of_generic (irr : HilbertianFields.IrreducibleOverPrimaryExtension) (scale₃ : HilbertianFields.MonicLiftOfScaledMinpoly) {K R F Ω : Type} [Field K] [CommRing R] [Algebra K R] [Field F]
    [Algebra R F] [IsFractionRing R F] [Field Ω] (U : Ultrafilter (R →ₐ[K] K)) (j : R →+* ((R →ₐ[K] K) → K))
    (hj : ∀ φ, (Pi.evalRingHom (fun _ => K) φ).comp j = φ.toRingHom) (π : ((R →ₐ[K] K) → K) →+* Ω)
    (sur : Function.Surjective π) (hπ : ∀ x y, π x = π y ↔ ∀ᶠ i in U, x i = y i) (f : R[X]) (gen : IsGenericUltrafilter K R U)
    (hf : Irreducible (f.map (algebraMap R F))) (hs : (f.map (algebraMap R F)).Separable) :
    Irreducible ((f.map j).map π) := by
  have ja : ∀ g φ, j g φ = φ g := fun g φ => RingHom.congr_fun (hj φ) g
  have inj : Function.Injective (π.comp j) := (injective_iff_map_eq_zero _).2 fun g hg => by
    by_contra n
    obtain ⟨φ, a, b⟩ := ((gen.1 g n).and ((hπ (j g) 0).1 (hg.trans (map_zero π).symm))).exists
    exact a ((ja g φ).symm.trans b)
  let _ : Algebra F Ω := (IsFractionRing.lift inj : F →+* Ω).toAlgebra
  have ee : (algebraMap F Ω).comp (algebraMap R F) = π.comp j :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap inj r
  have i := irr F Ω _ (fun x hx => by
    obtain ⟨h, d, d0, m, s, q⟩ := scale₃ R F Ω (algebraMap R F) x (IsFractionRing.injective R F)
      (fun z => by
        obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
        exact ⟨a, b, rfl⟩) hx
    obtain ⟨z, hz⟩ := sur (algebraMap F Ω (algebraMap R F d) * x)
    have r0 := minpoly.aeval F (algebraMap F Ω (algebraMap R F d) * x)
    rw [← q, aeval_def, eval₂_map, ee, ← hz, ← hom_eval₂, ← map_zero π, hπ] at r0
    obtain ⟨r, hr⟩ := gen.2 h z m s (r0.mono fun φ hφ => by
      rw [IsRoot.def, eval_map, ← hj φ]
      exact (hom_eval₂ h j (Pi.evalRingHom (fun _ => K) φ) z).symm.trans hφ)
    have r2 : algebraMap F Ω (algebraMap R F r) = algebraMap F Ω (algebraMap R F d) * x :=
      (RingHom.congr_fun ee r).trans (((hπ (j r) z).2 (hr.mono fun φ e => (ja r φ).trans e)).trans hz)
    have n0 : algebraMap F Ω (algebraMap R F d) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((_root_.map_ne_zero_iff _ (IsFractionRing.injective R F)).2 d0)
    refine IntermediateField.mem_bot.2 ⟨algebraMap R F r / algebraMap R F d, ?_⟩
    rw [map_div₀, r2, mul_div_cancel_left₀ _ n0]) hf hs
  rwa [Polynomial.map_map, ee, ← Polynomial.map_map] at i

theorem genericUltrafilterKeepsIrreducibility_of_losTheorem (irr : HilbertianFields.IrreducibleOverPrimaryExtension) (los : HilbertianFields.LosTheoremIrreducibility) (scale₃ : HilbertianFields.MonicLiftOfScaledMinpoly) : HilbertianFields.GenericUltrafilterKeepsIrreducibility := by
  intro K R _ _ _ _ U f gen hf hs
  obtain ⟨j, hj⟩ : ∃ j : R →+* ((R →ₐ[K] K) → K), ∀ φ, (Pi.evalRingHom (fun _ => K) φ).comp j = φ.toRingHom :=
    ⟨Pi.ringHom fun φ => φ.toRingHom, fun _ => rfl⟩
  refine ((los _ K U _).1 (GenericIrreducibility₂.irreducible_map_ultrapower_of_generic irr scale₃ U j hj (ultrapowerMk₂ U) Ideal.Quotient.mk_surjective (ultrapower_eq_iff U) f gen hf hs)).mono
    fun φ hφ => ?_
  rwa [Polynomial.map_map, hj] at hφ

end HilbertianFields.HilbertianProofs
