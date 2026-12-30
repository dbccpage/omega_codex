import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.ResolvingSummand
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.RieszProjector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.OperatorCalculus

theorem tens_f_tmul {A R : Type} [CommRing A] [CommRing R] (φ : A →+* R) {Y : ArtinAllFields.OperatorCalculus.Cx A} (g : Y ⟶ Y) (i : ℤ)
    (x : Y.X i) : letI := φ.toAlgebra
    (((ArtinAllFields.OperatorCalculus.tens φ).cx.map g).f i).hom ((1 : R) ⊗ₜ[A] x) = (1 : R) ⊗ₜ[A] (g.f i).hom x := rfl

theorem tens_d_tmul {A R : Type} [CommRing A] [CommRing R] (φ : A →+* R) {Y : ArtinAllFields.OperatorCalculus.Cx A} (i j : ℤ) (x : Y.X i) :
    let := φ.toAlgebra
    (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y).d i j).hom ((1 : R) ⊗ₜ[A] x) = (1 : R) ⊗ₜ[A] (Y.d i j).hom x := rfl

theorem down_null {A R : Type} [CommRing A] [IsDomain A] [CommRing R] (φ : A →+* R) (S : Submonoid A)
    (loc : letI := φ.toAlgebra; IsLocalization S R) (hS : (0 : A) ∉ S)
    {B : ArtinAllFields.OperatorCalculus.Cx A} {u : A} {r : ℤ → ℕ} (fin : ArtinAllFields.EF.Sh.Betti u B r) (g : B ⟶ B) (m : ℤ)
    (h : RankAt (RingHom.id R) ((ArtinAllFields.OperatorCalculus.tens φ).cx.map g) m 0) :
    ∃ s ∈ S, ∃ k : ℕ, RankAt (RingHom.id A) ((s * u ^ k) • g) m 0 := by
  let := φ.toAlgebra
  classical
  obtain ⟨k, E, hE, fac⟩ := ArtinAllFields.EF.Sh.PerfectComplexOperators.exists_finite fin {m, m + 1}
  obtain ⟨σ, τ, hστ⟩ := fac m (by simp)
  obtain ⟨σ', τ', hστ'⟩ := fac (m + 1) (by simp)
  obtain ⟨α, β, hαβ⟩ := ArtinAllFields.EF.Sh.AutomorphicLocus.rank_zero.1 h
  have isl (N : Type) [AddCommGroup N] [Module A N] : IsLocalizedModule S (TensorProduct.mk A R N 1) :=
    (isLocalizedModule_iff_isBaseChange S R _).2 (TensorProduct.isBaseChange A N R)
  let ι (N : Type) [AddCommGroup N] [Module A N] : N →ₗ[A] TensorProduct A R N := TensorProduct.mk A R N 1
  have hι (N : Type) [AddCommGroup N] [Module A N] (x : N) : ι N x = (1 : R) ⊗ₜ[A] x := rfl
  let a (j : Fin (r m)) : TensorProduct A R (B.X (m - 1)) := α ((1 : R) ⊗ₜ[A] τ.hom (Pi.single j 1))
  obtain ⟨s₁, hs₁⟩ := IsLocalizedModule.exist_integer_multiples_of_finset S (ι (B.X (m - 1))) (Finset.univ.image a)
  choose α₀ hα₀ using fun j => hs₁ (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j))
  let b (j : Fin (r (m + 1))) : TensorProduct A R (B.X m) := β ((1 : R) ⊗ₜ[A] τ'.hom (Pi.single j 1))
  obtain ⟨s₂, hs₂⟩ := IsLocalizedModule.exist_integer_multiples_of_finset S (ι (B.X m)) (Finset.univ.image b)
  choose β₀ hβ₀ using fun j => hs₂ (b j) (Finset.mem_image_of_mem b (Finset.mem_univ j))
  have sm (N : Type) [AddCommGroup N] [Module A N] (s : A) (x : N) :
      (1 : R) ⊗ₜ[A] (s • x) = φ s • ((1 : R) ⊗ₜ[A] x) := by
    rw [TensorProduct.tmul_smul]; exact (algebraMap_smul R s _).symm
  let α' : TensorProduct A R (B.X m) →ₗ[R] TensorProduct A R (B.X (m - 1)) := α
  let β' : TensorProduct A R (B.X (m + 1)) →ₗ[R] TensorProduct A R (B.X m) := β
  let αs : (Fin (r m) → A) →ₗ[A] B.X (m - 1) := (Pi.basisFun A (Fin (r m))).constr A α₀
  have hαs : ∀ v, (1 : R) ⊗ₜ[A] αs v = φ s₁ • α' ((1 : R) ⊗ₜ[A] τ.hom v) := by
    have : ι (B.X (m - 1)) ∘ₗ αs = (s₁ : A) • (α'.restrictScalars A ∘ₗ ι (B.X m) ∘ₗ τ.hom) :=
      (Pi.basisFun A (Fin (r m))).ext fun j => by
        rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
        show ι _ ((Pi.basisFun A _).constr A α₀ (Pi.basisFun A _ j)) = _
        rw [Module.Basis.constr_basis, hα₀ j, Pi.basisFun_apply]
        rfl
    intro v
    have e := LinearMap.congr_fun this v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e
    rw [← hι, e]; exact (algebraMap_smul R (s₁ : A) _)
  let βs : (Fin (r (m + 1)) → A) →ₗ[A] B.X m := (Pi.basisFun A (Fin (r (m + 1)))).constr A β₀
  have hβs : ∀ v, (1 : R) ⊗ₜ[A] βs v = φ s₂ • β' ((1 : R) ⊗ₜ[A] τ'.hom v) := by
    have : ι (B.X m) ∘ₗ βs = (s₂ : A) • (β'.restrictScalars A ∘ₗ ι (B.X (m + 1)) ∘ₗ τ'.hom) :=
      (Pi.basisFun A (Fin (r (m + 1)))).ext fun j => by
        rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
        show ι _ ((Pi.basisFun A _).constr A β₀ (Pi.basisFun A _ j)) = _
        rw [Module.Basis.constr_basis, hβ₀ j, Pi.basisFun_apply]
        rfl
    intro v
    have e := LinearMap.congr_fun this v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e
    rw [← hι, e]; exact (algebraMap_smul R (s₂ : A) _)
  have dE (z : B.X (m - 1)) : (E.f m).hom ((B.d (m - 1) m).hom z) = (B.d (m - 1) m).hom ((E.f (m - 1)).hom z) :=
    congr($(E.comm (m - 1) m).hom z).symm
  have Ed (y : B.X m) : (B.d m (m + 1)).hom ((E.f m).hom y) = τ'.hom (σ'.hom ((B.d m (m + 1)).hom y)) := by
    have := congr($(E.comm m (m + 1)).hom y)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, hστ']; rfl
  have hE' (y : B.X m) : (E.f m).hom y = τ.hom (σ.hom y) := by rw [hστ]; rfl
  have hαs' : ∀ v, (1 : R) ⊗ₜ[A] αs v = φ s₁ • α ((1 : R) ⊗ₜ[A] τ.hom v) := hαs
  have hβs' : ∀ v, (1 : R) ⊗ₜ[A] βs v = φ s₂ • β ((1 : R) ⊗ₜ[A] τ'.hom v) := hβs
  let Δ (y : B.X m) : B.X m := ((s₁ : A) * s₂) • (g.f m).hom ((E.f m).hom y) - (s₂ : A) • (B.d (m - 1) m).hom (αs (σ.hom y))
    - (s₁ : A) • βs (σ'.hom ((B.d m (m + 1)).hom y))
  have dies (y : B.X m) : (1 : R) ⊗ₜ[A] Δ y = 0 := by
    have e1 : (1 : R) ⊗ₜ[A] (g.f m).hom ((E.f m).hom y) =
        (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj B).d (m - 1) m).hom (α ((1 : R) ⊗ₜ[A] τ.hom (σ.hom y))) +
          β ((1 : R) ⊗ₜ[A] τ'.hom (σ'.hom ((B.d m (m + 1)).hom y))) := by
      have e := hαβ ((1 : R) ⊗ₜ[A] τ.hom (σ.hom y))
      have hd : (B.d m (m + 1)).hom (τ.hom (σ.hom y)) = τ'.hom (σ'.hom ((B.d m (m + 1)).hom y)) := by
        rw [← hE']; exact Ed y
      rw [tens_f_tmul, tens_d_tmul, hd] at e
      rw [hE', e]
    have e2 : (1 : R) ⊗ₜ[A] (B.d (m - 1) m).hom (αs (σ.hom y)) =
        φ s₁ • (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj B).d (m - 1) m).hom (α ((1 : R) ⊗ₜ[A] τ.hom (σ.hom y))) := by
      rw [← map_smul, ← hαs']; rfl
    have e3 := hβs' (σ'.hom ((B.d m (m + 1)).hom y))
    simp only [Δ, TensorProduct.tmul_sub, sm, e1, e2, e3, map_mul]
    generalize (((ArtinAllFields.OperatorCalculus.tens φ).cx.obj B).d (m - 1) m).hom (α ((1 : R) ⊗ₜ[A] τ.hom (σ.hom y))) = X
    generalize β ((1 : R) ⊗ₜ[A] τ'.hom (σ'.hom ((B.d m (m + 1)).hom y))) = Y
    change (φ ↑s₁ * φ ↑s₂) • ((X + Y : TensorProduct A R (B.X m))) - φ ↑s₂ • φ ↑s₁ • (X : TensorProduct A R (B.X m)) - φ ↑s₁ • φ ↑s₂ • (Y : TensorProduct A R (B.X m)) = 0
    rw [smul_add, smul_smul, smul_smul, mul_comm (φ ↑s₂) (φ ↑s₁)]
    abel
  have kill (y : B.X m) : (E.f m).hom (Δ y) = 0 := by
    have := isl (Fin (r m) → A)
    have h1 : ι (Fin (r m) → A) (σ.hom (Δ y)) = 0 := by
      have : ι (Fin (r m) → A) (σ.hom (Δ y)) = (σ.hom.baseChange R) ((1 : R) ⊗ₜ[A] Δ y) := (LinearMap.baseChange_tmul _ _ _).symm
      rw [this, dies, map_zero]
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff S (ι (Fin (r m) → A))).1 h1
    have hc0 : (c : A) ≠ 0 := fun h0 => hS (h0 ▸ c.2)
    rw [Submonoid.smul_def] at hc
    have h2 : σ.hom (Δ y) = 0 := (smul_eq_zero.1 hc).resolve_left hc0
    rw [hE', h2, map_zero]
  have key (y : B.X m) : ((s₁ : A) * s₂) • (E.f m).hom ((g.f m).hom ((E.f m).hom y)) =
      (B.d (m - 1) m).hom ((s₂ : A) • (E.f (m - 1)).hom (αs (σ.hom y))) +
        (s₁ : A) • (E.f m).hom (βs (σ'.hom ((B.d m (m + 1)).hom y))) := by
    have := kill y
    simp only [Δ, map_sub, map_smul, dE] at this
    rw [sub_sub, sub_eq_zero] at this
    rw [map_smul, this]
  have rk : RankAt (RingHom.id A) (((s₁ : A) * s₂) • (E ≫ g ≫ E)) m 0 := by
    refine ArtinAllFields.EF.Sh.AutomorphicLocus.rank_zero.2 ⟨(s₂ : A) • ((E.f (m - 1)).hom ∘ₗ αs ∘ₗ σ.hom),
      (s₁ : A) • ((E.f m).hom ∘ₗ βs ∘ₗ σ'.hom), fun y => ?_⟩
    simp only [HomologicalComplex.smul_f_apply, HomologicalComplex.comp_f, ModuleCat.hom_smul, ModuleCat.hom_comp,
      LinearMap.smul_apply, LinearMap.comp_apply]
    exact key y
  have ht : ArtinAllFields.OperatorCalculus.Htpy (E ≫ g ≫ E) ((u ^ (k + k)) • g) := by
    rw [ArtinAllFields.OperatorCalculus.Mod.htpy_iff]
    simp only [Functor.map_comp, hE, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id, smul_smul, pow_add]
  have n := ArtinAllFields.OperatorCalculus.Htpy.null (RingHom.id A) ht m
  refine ⟨(s₁ : A) * s₂, S.mul_mem s₁.2 s₂.2, k + k, ?_⟩
  have := rk.add (n.smul (-((s₁ : A) * s₂)))
  convert this using 1
  module

end ArtinAllFieldsProofs.FiniteSlopeHomology
