import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem exists_ringHom_extension_of_algebraic {R L M : Type} [CommRing R] [IsDomain R] [Field L] [Field M]
    [IsAlgClosed M] (f : R →+* L) (g : R →+* M) (hf : Function.Injective f)
    (hg : Function.Injective g) (h : ∀ w, ∃ p : R[X], p ≠ 0 ∧ eval₂ f w p = 0) :
    ∃ a : L →+* M, ∀ r, a (f r) = g r := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 hf
  have : FaithfulSMul R M := (faithfulSMul_iff_algebraMap_injective R M).2 hg
  have : Algebra.IsAlgebraic R L := ⟨fun w => h w⟩
  let a : L →ₐ[R] M := IsAlgClosed.lift
  exact ⟨a.toRingHom, fun r => a.commutes r⟩

private def ratPolyToClosure : ℚ[X] →+* RatFuncClosure₂ :=
  (algebraMap (RatFunc ℚ) RatFuncClosure₂).comp (algebraMap ℚ[X] (RatFunc ℚ))

private theorem ratPolyToClosure_injective : Function.Injective ratPolyToClosure :=
  (algebraMap (RatFunc ℚ) RatFuncClosure₂).injective.comp (IsFractionRing.injective ℚ[X] (RatFunc ℚ))

private theorem eq_ratPolyToClosure_of_map_X (φ : ℚ[X] →+* RatFuncClosure₂) (h : φ X = tt) : φ = ratPolyToClosure := by
  refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
  rw [h]; simp [ratPolyToClosure, tt]

private theorem tt_transcendental_over_rat : Transcendental ℚ tt := by
  rw [transcendental_iff_injective]
  have := eq_ratPolyToClosure_of_map_X (aeval tt : ℚ[X] →ₐ[ℚ] RatFuncClosure₂).toRingHom (by simp)
  have h2 := ratPolyToClosure_injective
  rw [← this] at h2
  exact h2

private theorem aeval_injective_of_add_pow_eq_tt (b : Qb) (N : ℕ) (u : RatFuncClosure₂) (h : b + u ^ N = tt) :
    Function.Injective (aeval u : Qb[X] →ₐ[Qb] RatFuncClosure₂) := by
  rw [← transcendental_iff_injective]
  intro hu
  apply tt_transcendental_over_rat
  have h1 : IsAlgebraic Qb tt := by
    rw [← h]
    exact (isAlgebraic_algebraMap b).add (hu.pow N)
  have : Algebra.IsAlgebraic ℚ Qb := algebraicClosure.isAlgebraic ℚ RatFuncClosure₂
  exact h1.restrictScalars ℚ

private theorem exists_ne_zero_eval2_ratPolyToClosure_eq_zero (w : RatFuncClosure₂) : ∃ p : ℚ[X][X], p ≠ 0 ∧ eval₂ ratPolyToClosure w p = 0 := by
  have h : IsAlgebraic (RatFunc ℚ) w := Algebra.IsAlgebraic.isAlgebraic w
  have h2 : IsAlgebraic ℚ[X] w := (IsFractionRing.isAlgebraic_iff ℚ[X] (RatFunc ℚ) RatFuncClosure₂).2 h
  obtain ⟨p, hp, h3⟩ := h2
  refine ⟨p, hp, ?_⟩
  rw [aeval_def, IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) RatFuncClosure₂] at h3
  exact h3

theorem transitivityLemmaFourth_holds : TransitivityLemmaFourth := by
  intro b N u z _ hu hz
  have hz' : (z : RatFuncClosure₂) ^ N = 1 := by exact_mod_cast congrArg (fun c : Qb => (c : RatFuncClosure₂)) hz
  have hv : (b : RatFuncClosure₂) + (z * u) ^ N = tt := by rw [mul_pow, hz', one_mul, hu]
  let φ : ℚ[X] →+* Qb[X] := eval₂RingHom (algebraMap ℚ Qb[X]) (C b + X ^ N)
  let f : Qb[X] →+* RatFuncClosure₂ := (aeval u : Qb[X] →ₐ[Qb] RatFuncClosure₂).toRingHom
  let g : Qb[X] →+* RatFuncClosure₂ := (aeval ((z : RatFuncClosure₂) * u) : Qb[X] →ₐ[Qb] RatFuncClosure₂).toRingHom
  have hf : f.comp φ = ratPolyToClosure := eq_ratPolyToClosure_of_map_X _ (by simpa [f, φ] using hu)
  have hφ : Function.Injective φ := by
    have h2 := ratPolyToClosure_injective
    rw [← hf] at h2
    exact Function.Injective.of_comp (f := f) h2
  obtain ⟨a, ha⟩ := exists_ringHom_extension_of_algebraic f g (aeval_injective_of_add_pow_eq_tt b N u hu) (aeval_injective_of_add_pow_eq_tt b N _ hv) (fun w => by
    obtain ⟨p, hp, h⟩ := exists_ne_zero_eval2_ratPolyToClosure_eq_zero w
    exact ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).2 hp, by rw [eval₂_map, hf, h]⟩)
  have hc : ∀ c : Qb, a c = c := fun c => by simpa [f, g] using ha (C c)
  have hau : a u = z * u := by simpa [f, g] using ha X
  have ht : a tt = tt := by
    rw [← hu, map_add, map_pow, hc, hau, hv, hu]
  have h1 : a.comp ratPolyToClosure = ratPolyToClosure := eq_ratPolyToClosure_of_map_X _ (by simpa [ratPolyToClosure, tt] using ht)
  have h2 : a.comp (algebraMap (RatFunc ℚ) RatFuncClosure₂) = algebraMap (RatFunc ℚ) RatFuncClosure₂ :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) h1
  let a1 : RatFuncClosure₂ →ₐ[RatFunc ℚ] RatFuncClosure₂ := { a with commutes' := fun r => RingHom.congr_fun h2 r }
  exact ⟨⟨AlgEquiv.ofBijective a1 (Algebra.IsAlgebraic.algHom_bijective a1), hc⟩, hau⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
