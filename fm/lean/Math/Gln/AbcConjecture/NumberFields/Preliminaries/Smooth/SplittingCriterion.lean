module
public import Gln.AbcConjecture.NumberFields.Preliminaries.Smooth.SplittingIdeal
public import Mathlib.RingTheory.Smooth.Locus

@[expose] public section

namespace SmoothFamily

open TensorProduct

section Module

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] (T : Submonoid R)
  [IsLocalization T R'] {N F Q Q' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup F]
  [Module R F] [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q'] [Module R' Q']
  [IsScalarTower R R' Q']

private theorem exists_comp_eq_smul_id [Module.Finite R N] [Module.FinitePresentation R F]
    [Module.Projective R' Q'] (i : N →ₗ[R] F) (p : F →ₗ[R] Q) (hip : Function.Exact i p)
    (hp : Function.Surjective p) (q : Q →ₗ[R] Q') [IsLocalizedModule T q]
    (hker : ∀ x, i x = 0 → ∃ t ∈ T, t • x = 0) :
    ∃ r : F →ₗ[R] N, ∃ t ∈ T, r ∘ₗ i = t • LinearMap.id := by
  have hq : IsBaseChange R' q := (isLocalizedModule_iff_isBaseChange T R' q).mp inferInstance
  let mkN := TensorProduct.mk R R' N 1
  let mkF := TensorProduct.mk R R' F 1
  have : IsLocalizedModule T mkN :=
    (isLocalizedModule_iff_isBaseChange T R' mkN).mpr (TensorProduct.isBaseChange R N R')
  let i' := i.baseChange R'
  let p' := hq.equiv.toLinearMap ∘ₗ p.baseChange R'
  have hex : Function.Exact i' (p.baseChange R') := lTensor_exact R' hip hp
  have hex' : Function.Exact i' p' := fun y ↦ by
    rw [← hex y]
    exact hq.equiv.map_eq_zero_iff
  have hp' : Function.Surjective p' :=
    hq.equiv.surjective.comp (LinearMap.lTensor_surjective R' hp)
  have : Module.Flat R R' := IsLocalization.flat R' T
  have hi' : Function.Injective i' := by
    let K := LinearMap.ker i
    have hK : Function.Exact (K.subtype.baseChange R') i' :=
      Module.Flat.lTensor_exact R' (LinearMap.exact_subtype_ker_map i)
    have : IsLocalizedModule T (TensorProduct.mk R R' K 1) :=
      (isLocalizedModule_iff_isBaseChange T R' _).mpr (TensorProduct.isBaseChange R K R')
    have hK0 : ∀ z : R' ⊗[R] K, z = 0 := by
      intro z
      obtain ⟨⟨k, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective T (TensorProduct.mk R R' K 1) z
      obtain ⟨t, ht, htk⟩ := hker k k.2
      rw [Function.uncurry_apply_pair, IsLocalizedModule.mk'_eq_zero']
      exact ⟨⟨t, ht⟩, Subtype.ext (by simpa using htk)⟩
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, rfl⟩ := (hK y).mp hy
    rw [hK0 z, map_zero]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p' LinearMap.id hp'
  have hsplit := (hex'.split_tfae' (f := i') (g := p')).out 1 2
  obtain ⟨-, ρ, hρ⟩ := hsplit.mp ⟨hi', s, hs⟩
  obtain ⟨h, u, hh⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule T mkN
    ((ρ.restrictScalars R) ∘ₗ mkF)
  have H : mkN ∘ₗ (h ∘ₗ i) = mkN ∘ₗ ((u : R) • LinearMap.id) := by
    ext n
    have h1 := congr($hh (i n))
    have h2 := congr($hρ (1 ⊗ₜ n))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.restrictScalars_apply,
      LinearMap.id_apply] at h1 h2 ⊢
    rw [h1]
    simp only [mkF, mkN, TensorProduct.mk_apply] at h2 ⊢
    rw [show (1 : R') ⊗ₜ[R] i n = i' (1 ⊗ₜ n) by simp [i'], h2, TensorProduct.tmul_smul]
    rfl
  obtain ⟨v, hv⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule T mkN _ _ H
  refine ⟨(v : R) • h, (v * u : T), (v * u).2, ?_⟩
  rw [LinearMap.smul_comp]
  simpa [mul_smul, Submonoid.smul_def] using hv

end Module

variable {P S C : Type*} [CommRing P] [CommRing S] [CommRing C] [Algebra P S] [Algebra P C]
  [Algebra S C] [IsScalarTower P S C]

private noncomputable abbrev extensionOf (hf : Function.Surjective (algebraMap S C)) :
    Algebra.Extension P C where
  Ring := S
  σ c := (hf c).choose
  algebraMap_σ c := (hf c).choose_spec

private theorem mem_splittingIdeal_of_comp_eq (hf : Function.Surjective (algebraMap S C)) (c : S)
    (r : (extensionOf (P := P) hf).CotangentSpace →ₗ[C] (extensionOf (P := P) hf).Cotangent)
    (hr : r ∘ₗ (extensionOf (P := P) hf).cotangentComplex = algebraMap S C c • LinearMap.id) :
    c ∈ splittingIdeal P (RingHom.ker (algebraMap S C)) := by
  let E := extensionOf (P := P) hf
  let L : Ω[S⁄P] →ₗ[S] (RingHom.ker (algebraMap S C)).Cotangent :=
    E.cotangentEquivCotangentKer.toLinearMap ∘ₗ r.restrictScalars S ∘ₗ
      TensorProduct.mk S C Ω[S⁄P] 1
  refine ⟨L.compDer (KaehlerDifferential.D P S), fun f ↦ ?_⟩
  have h1 := LinearMap.congr_fun hr (Algebra.Extension.Cotangent.mk f)
  rw [LinearMap.comp_apply, Algebra.Extension.cotangentComplex_mk] at h1
  change E.cotangentEquivCotangentKer (r (1 ⊗ₜ KaehlerDifferential.D P S f)) = _
  rw [h1]
  simp [E]
  rfl

theorem formallySmooth_of_one_mem_splittingIdeal [Algebra.FormallySmooth P S]
    (hf : Function.Surjective (algebraMap S C))
    (h : (1 : S) ∈ splittingIdeal P (RingHom.ker (algebraMap S C))) :
    Algebra.FormallySmooth P C := by
  obtain ⟨δ, hδ⟩ := h
  let E := extensionOf (P := P) hf
  have : Algebra.FormallySmooth P E.Ring := ‹_›
  rw [E.formallySmooth_iff_split_injection]
  let L : Ω[S⁄P] →ₗ[S] E.Cotangent :=
    E.cotangentEquivCotangentKer.symm.toLinearMap ∘ₗ δ.liftKaehlerDifferential
  refine ⟨L.liftBaseChange C, ?_⟩
  ext x
  obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
  rw [LinearMap.comp_apply, Algebra.Extension.cotangentComplex_mk]
  simp [L, E, hδ]
  rfl

theorem exists_mem_splittingIdeal_of_isLocalization [Algebra.Smooth P S]
    [Algebra.FinitePresentation P C] (hf : Function.Surjective (algebraMap S C))
    (T : Submonoid C) (C' : Type*) [CommRing C'] [Algebra C C'] [Algebra P C']
    [IsScalarTower P C C'] [IsLocalization T C'] [Algebra.FormallySmooth P C'] :
    ∃ c ∈ splittingIdeal P (RingHom.ker (algebraMap S C)), algebraMap S C c ∈ T := by
  let E := extensionOf (P := P) hf
  have : Algebra.FormallySmooth P E.Ring := inferInstanceAs (Algebra.FormallySmooth P S)
  have : Algebra.FinitePresentation P E.Ring := inferInstanceAs (Algebra.FinitePresentation P S)
  have hfg : E.ker.FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective (IsScalarTower.toAlgHom P S C) hf
  have : Module.Finite S E.ker := Module.Finite.iff_fg.mpr hfg
  have : Module.Finite S E.Cotangent :=
    Module.Finite.of_surjective _ Algebra.Extension.Cotangent.mk_surjective
  have : Module.Finite C E.Cotangent := Module.Finite.of_restrictScalars_finite S C _
  have : Module.FinitePresentation C E.CotangentSpace :=
    inferInstanceAs (Module.FinitePresentation C (C ⊗[S] Ω[S⁄P]))
  have hker : ∀ x, E.cotangentComplex x = 0 → ∃ t ∈ T, t • x = 0 := by
    intro x hx
    let y : E.H1Cotangent := ⟨x, hx⟩
    let e := E.equivH1CotangentOfFormallySmooth
    obtain ⟨⟨t, ht⟩, hty⟩ := (IsLocalizedModule.eq_zero_iff (S := T)
      (f := Algebra.H1Cotangent.map P P C C') (m := e y)).mp (Subsingleton.elim _ _)
    refine ⟨t, ht, ?_⟩
    have : t • y = 0 := e.injective (by rw [map_smul, map_zero]; exact hty)
    exact congrArg Subtype.val this
  obtain ⟨r, t, ht, hr⟩ := exists_comp_eq_smul_id T (R' := C') E.cotangentComplex E.toKaehler
    E.exact_cotangentComplex_toKaehler E.toKaehler_surjective (KaehlerDifferential.map P P C C')
    hker
  obtain ⟨c, rfl⟩ := hf t
  exact ⟨c, mem_splittingIdeal_of_comp_eq hf c r hr, ht⟩

end SmoothFamily
