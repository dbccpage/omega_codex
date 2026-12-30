import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false

open scoped BigOperators TensorProduct

noncomputable section

namespace ArtinGaloisProofs.SemilinearTraceFreeCase

theorem pi_eval {K X : Type} [Field K] [Finite X] (ψ : (X → K) →ₐ[K] K) : ∃ q, ∀ f, ψ f = f q := by
  classical
  haveI := Fintype.ofFinite X
  have h1 : ∑ q, ψ (Pi.single q 1) = 1 := by
    rw [← map_sum]
    have : (∑ q, Pi.single q (1 : K) : X → K) = 1 := by
      ext x; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_one]
  have h2 : (∑ q, ψ (Pi.single q (1 : K))) ≠ 0 := by rw [h1]; exact one_ne_zero
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  refine ⟨q, fun f => ?_⟩
  have hm : f * Pi.single q 1 = algebraMap K (X → K) (f q) * Pi.single q 1 := by
    ext x; by_cases h : x = q
    · subst h; simp
    · simp [Pi.single_apply, h]
  have := congrArg ψ hm
  rw [map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact mul_right_cancel₀ hq this

theorem split (B' : Type) [CommRing B'] (𝕂 : Type) [Field 𝕂] [IsAlgClosed 𝕂] (π : B' →+* 𝕂)
    (𝒜 : Type) [CommRing 𝒜] [Algebra B' 𝒜] (n : ℕ) (β : Module.Basis (Fin n) B' 𝒜)
    (het : ∀ (Q : Ideal 𝒜) [Q.IsPrime], Q.comap (algebraMap B' 𝒜) = RingHom.ker π → Algebra.IsEtaleAt B' Q) :
    ∃ Y : Fin n → (𝒜 →+* 𝕂), (∀ r x, Y r (algebraMap B' 𝒜 x) = π x) ∧
      (∀ y : 𝒜 →+* 𝕂, (∀ x, y (algebraMap B' 𝒜 x) = π x) → ∃ r, y = Y r) ∧
      ∃ Pinv : Matrix (Fin n) (Fin n) 𝕂, Matrix.of (fun r i => Y r (β i)) * Pinv = 1 := by
  classical
  set p : Ideal B' := RingHom.ker π with hp
  haveI : p.IsPrime := RingHom.ker_isPrime π
  let ι₀ : p.ResidueField →+* 𝕂 := Ideal.ResidueField.lift p π le_rfl (fun x hx => by
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
    exact isUnit_iff_ne_zero.mpr (fun h => (Ideal.mem_primeCompl_iff.mp hx) (by simpa [hp, RingHom.mem_ker] using h)))
  have hι₀ : ∀ x, ι₀ (algebraMap B' p.ResidueField x) = π x := fun x => Ideal.ResidueField.lift_algebraMap _ _ _ _ _
  letI : Algebra p.ResidueField 𝕂 := ι₀.toAlgebra
  have hFib : Algebra.FormallyUnramified p.ResidueField (p.Fiber 𝒜) := by
    rw [Algebra.formallyUnramified_iff_forall]
    intro q
    let Q : Ideal 𝒜 := q.1.comap (Algebra.TensorProduct.includeRight (R := B') (A := p.ResidueField) (B := 𝒜)).toRingHom
    haveI : Q.IsPrime := Ideal.comap_isPrime _ _
    have hQ : Q.comap (algebraMap B' 𝒜) = p := by
      rw [Ideal.comap_comap]
      have h1 : ((Algebra.TensorProduct.includeRight (R := B') (A := p.ResidueField) (B := 𝒜)).toRingHom.comp
          (algebraMap B' 𝒜)) = algebraMap B' (p.Fiber 𝒜) := by
        ext x; simp
      rw [h1]; exact (Ideal.over_def q.1 p).symm
    haveI : Q.LiesOver p := ⟨hQ.symm⟩
    haveI : Algebra.IsUnramifiedAt B' Q := by
      haveI := het Q hQ
      infer_instance
    exact Algebra.IsUnramifiedAt.residueField p Q q.1 rfl
  let bFib : Module.Basis (Fin n) p.ResidueField (p.Fiber 𝒜) := Algebra.TensorProduct.basis p.ResidueField β
  let F := 𝕂 ⊗[p.ResidueField] p.Fiber 𝒜
  let bF : Module.Basis (Fin n) 𝕂 F := Algebra.TensorProduct.basis 𝕂 bFib
  haveI : Module.Finite 𝕂 F := Module.Finite.of_basis bF
  haveI : Algebra.FormallyEtale 𝕂 F := Algebra.FormallyEtale.of_formallyUnramified_of_field 𝕂 F
  haveI : IsArtinianRing F := isArtinian_of_tower 𝕂 inferInstance
  haveI : Finite (PrimeSpectrum F) :=
    haveI : Finite {I : Ideal F // I.IsPrime} := (IsArtinianRing.setOfPred_isPrime_finite F).to_subtype
    .of_equiv _ (PrimeSpectrum.equivSubtype _).symm.toEquiv
  haveI : Fintype (PrimeSpectrum F) := Fintype.ofFinite _
  let Ψ : F ≃ₐ[𝕂] (PrimeSpectrum F → 𝕂) := Algebra.FormallyEtale.equivPiOfIsSepClosed 𝕂 F
  have hcard : Fintype.card (PrimeSpectrum F) = n := by
    have h1 := Module.finrank_eq_card_basis bF
    rw [Ψ.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    exact h1
  let e : Fin n ≃ PrimeSpectrum F := (Fintype.equivFinOfCardEq hcard).symm
  let ι : 𝒜 →+* F := (Algebra.TensorProduct.includeRight (R := p.ResidueField) (A := 𝕂) (B := p.Fiber 𝒜)).toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := B') (A := p.ResidueField) (B := 𝒜)).toRingHom
  have hιβ : ∀ i, ι (β i) = bF i := by
    intro i
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_apply]; rfl
  have hι : ∀ x, ι (algebraMap B' 𝒜 x) = algebraMap 𝕂 F (π x) := by
    intro x
    simp only [ι, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply B' p.ResidueField (p.Fiber 𝒜), AlgHom.commutes,
      IsScalarTower.algebraMap_apply p.ResidueField 𝕂 F, ← hι₀]
    rfl
  let Y : Fin n → (𝒜 →+* 𝕂) := fun r => (Pi.evalRingHom (fun _ : PrimeSpectrum F => 𝕂) (e r)).comp (Ψ.toRingHom.comp ι)
  have hY : ∀ r x, Y r x = Ψ (ι x) (e r) := fun r x => rfl
  refine ⟨Y, fun r x => by rw [hY, hι, AlgEquiv.commutes]; rfl, ?_, ?_⟩
  · intro y hy
    letI : Algebra B' 𝕂 := (ι₀.comp (algebraMap B' p.ResidueField)).toAlgebra
    haveI : IsScalarTower B' p.ResidueField 𝕂 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hg : ∀ x, y (algebraMap B' 𝒜 x) = algebraMap B' 𝕂 x := fun x => (hy x).trans (hι₀ x).symm
    let g : 𝒜 →ₐ[B'] 𝕂 := AlgHom.mk y hg
    let h1 : p.Fiber 𝒜 →ₐ[p.ResidueField] 𝕂 := Algebra.TensorProduct.lift (Algebra.ofId p.ResidueField 𝕂) g
      (fun _ _ => Commute.all _ _)
    let h2 : F →ₐ[𝕂] 𝕂 := Algebra.TensorProduct.lift (Algebra.ofId 𝕂 𝕂) h1 (fun _ _ => Commute.all _ _)
    have key : ∀ x0, h2 (ι x0) = y x0 := by
      intro x0
      show h2 (1 ⊗ₜ (1 ⊗ₜ x0)) = y x0
      rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      simp [g]
    obtain ⟨q, hq⟩ := pi_eval (h2.comp Ψ.symm.toAlgHom)
    refine ⟨e.symm q, ?_⟩
    ext x
    rw [hY, Equiv.apply_symm_apply, ← hq (Ψ (ι x))]
    rw [AlgHom.comp_apply]
    erw [AlgEquiv.symm_apply_apply]
    exact (key x).symm
  · refine ⟨Matrix.of fun i r => bF.repr (Ψ.symm (Pi.single (e r) 1)) i, ?_⟩
    ext r r'
    simp only [Matrix.mul_apply, Matrix.of_apply, hY, hιβ]
    have h3 : ∑ i, Ψ (bF i) (e r) * bF.repr (Ψ.symm (Pi.single (e r') 1)) i =
        Ψ (∑ i, bF.repr (Ψ.symm (Pi.single (e r') 1)) i • bF i) (e r) := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h3, bF.sum_repr, AlgEquiv.apply_symm_apply, Matrix.one_apply, Pi.single_apply, e.injective.eq_iff]
    by_cases h : r = r' <;> simp [h]

end ArtinGaloisProofs.SemilinearTraceFreeCase
