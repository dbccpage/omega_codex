import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.CompletionExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.LocalNormPrimesOver

section Norm
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]

def nrm (x : w.adicCompletion K) : v.adicCompletion F :=
  letI := (ext (k := F) (L := K) v w).toAlgebra
  Algebra.norm (v.adicCompletion F) x

theorem norm_prod (E : Type) [NormedField E] [IsAlgClosed E]
    (hnt : ∃ t : v.adicCompletion F, 1 < ‖t‖)
    (τ : v.adicCompletion F →+* E) (hτ : Continuous τ) (x : w.adicCompletion K) :
    τ (nrm v w x) = ∏ᶠ (σ : {σ : w.adicCompletion K →+* E // Continuous σ})
      (_ : (σ.1.comp (algebraMap K (w.adicCompletion K))).comp (algebraMap F K) =
        τ.comp (algebraMap F (v.adicCompletion F))), σ.1 x := by
  classical
  letI iA : Algebra (v.adicCompletion F) (w.adicCompletion K) := (ext (k := F) (L := K) v w).toAlgebra
  haveI : ContinuousSMul (v.adicCompletion F) (w.adicCompletion K) :=
    continuousSMul_of_algebraMap _ _ (continuous_ext (k := F) (L := K) v w)
  haveI : IsScalarTower F (v.adicCompletion F) (w.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq (fun x => (ext_coe (k := F) (L := K) v w x).symm)
  haveI : Module.Finite (v.adicCompletion F) (w.adicCompletion K) := inferInstance
  letI iE : Algebra (v.adicCompletion F) E := τ.toAlgebra
  letI nt : NontriviallyNormedField (v.adicCompletion F) :=
    { (inferInstance : NormedField (v.adicCompletion F)) with non_trivial := hnt }
  haveI : ContinuousSMul (v.adicCompletion F) E := continuousSMul_of_algebraMap _ _ hτ
  haveI : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion F)).injective
  haveI : Algebra.IsSeparable (v.adicCompletion F) (w.adicCompletion K) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have h1 := Algebra.norm_eq_prod_embeddings (v.adicCompletion F) E x
  change algebraMap (v.adicCompletion F) E (Algebra.norm (v.adicCompletion F) x) = _
  rw [h1]
  have hc : ∀ a : w.adicCompletion K →ₐ[v.adicCompletion F] E, Continuous a := fun a =>
    LinearMap.continuous_of_finiteDimensional (𝕜 := v.adicCompletion F) a.toLinearMap
  let P : {σ : w.adicCompletion K →+* E // Continuous σ} → Prop := fun σ =>
    (σ.1.comp (algebraMap K (w.adicCompletion K))).comp (algebraMap F K) =
      τ.comp (algebraMap F (v.adicCompletion F))
  have hP : ∀ a : w.adicCompletion K →ₐ[v.adicCompletion F] E, P ⟨a.toRingHom, hc a⟩ := by
    intro a
    apply RingHom.ext; intro f
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply F K (w.adicCompletion K),
      IsScalarTower.algebraMap_apply F (v.adicCompletion F) (w.adicCompletion K)]
    exact a.commutes _
  have hQ : ∀ s : {σ // P σ}, ∀ z : v.adicCompletion F,
      s.1.1 (algebraMap (v.adicCompletion F) (w.adicCompletion K) z) = algebraMap _ E z := by
    intro s z
    have hd := HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 F) F v
    have : (fun z => s.1.1 (algebraMap (v.adicCompletion F) (w.adicCompletion K) z)) = fun z => τ z := by
      refine hd.equalizer (s.1.2.comp (continuous_ext (k := F) (L := K) v w)) hτ ?_
      funext f
      have := congrArg (fun g => g f) s.2
      simp only [RingHom.comp_apply] at this
      simp only [Function.comp_apply]
      rw [← this, ← IsScalarTower.algebraMap_apply F K (w.adicCompletion K),
        IsScalarTower.algebraMap_apply F (v.adicCompletion F) (w.adicCompletion K)]
    exact congrFun this z
  let e : (w.adicCompletion K →ₐ[v.adicCompletion F] E) ≃ {σ // P σ} :=
  { toFun := fun a => ⟨⟨a.toRingHom, hc a⟩, hP a⟩
    invFun := fun s => { s.1.1 with commutes' := hQ s }
    left_inv := fun a => by ext; rfl
    right_inv := fun s => by rfl }
  rw [← finprod_subtype_eq_finprod_cond P, ← finprod_comp_equiv e, finprod_eq_prod_of_fintype]
  rfl
end Norm
end ArtinGaloisProofs.LocalNormPrimesOver
