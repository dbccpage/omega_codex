import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CochainOperators.SphericalSumsCommute
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CochainOperators.UnramifiedPlace
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SphericalSumsCommute

variable {K : Type} [Field K] [NumberField K] {N : ℕ}
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {ρ : Representation R U M}

theorem exists_unif (w : RamanujanSelberg.Pl K) : ∃ ϖ, RamanujanSelberg.Unif w ϖ := by
  obtain ⟨q, hq⟩ := w.valuation_exists_uniformizer K
  have h : Valued.v (q : w.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hq]
  exact ⟨Units.mk0 _ fun h0 => by rw [h0, map_zero] at h; exact WithZero.exp_ne_zero h.symm, h⟩

theorem hecke_sum {w : RamanujanSelberg.Pl K} {j : ℕ} {t : LevelCochainComplex₄ U ρ ⟶ LevelCochainComplex₄ U ρ} (ht : IsHecke w j t) :
    ∃ t₀ : GL (Fin N) (w.adicCompletion K), ∀ (q : ℕ) (c : (Fin q → GL (Fin N) K) → EquivariantFunctions₃ U ρ) γ g,
      (((t.f q).hom c : (Fin q → GL (Fin N) K) → EquivariantFunctions₃ U ρ) γ).1 g =
        ∑ h ∈ (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite w t₀).toFinset, (c γ).1 (g * finitePlaceInclusion₂ w h.out) := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif w
  refine ⟨RamanujanSelberg.blockScalarDiagonal j ϖ, fun q c γ g => ?_⟩
  rw [ht ϖ hϖ q c γ g, finsum_mem_eq_finite_toFinset_sum]

theorem comm_t {w w' : RamanujanSelberg.Pl K} {j j' : ℕ} {t t' : LevelCochainComplex₄ U ρ ⟶ LevelCochainComplex₄ U ρ} (ht : IsHecke w j t) (ht' : IsHecke w' j' t')
    (hinv : ∀ (f : EquivariantFunctions₃ U ρ), ∀ k ∈ RamanujanSelberg.KO w N, ∀ g, f.1 (g * finitePlaceInclusion₂ w k) = f.1 g) : t ≫ t' = t' ≫ t := by
  obtain ⟨t₀, h0⟩ := hecke_sum ht
  obtain ⟨t₁, h1⟩ := hecke_sum ht'
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  refine funext fun γ => Subtype.ext (funext fun g => ?_)
  show (((t'.f q).hom ((t.f q).hom c) : (Fin q → GL (Fin N) K) → EquivariantFunctions₃ U ρ) γ).1 g =
    (((t.f q).hom ((t'.f q).hom c) : (Fin q → GL (Fin N) K) → EquivariantFunctions₃ U ρ) γ).1 g
  simp only [h0, h1]
  by_cases e : w' = w
  · obtain rfl := e
    have := orbit_comm w' t₁ t₀ (fun x => (c γ).1 (g * finitePlaceInclusion₂ w' x)) (fun a ha x => by
        show (c γ).1 (g * finitePlaceInclusion₂ w' (x * a)) = (c γ).1 (g * finitePlaceInclusion₂ w' x)
        rw [ArtinGaloisProofs.CochainHeckeOperator.placeEmbedding_mul, ← mul_assoc, hinv _ a ha])
    simpa only [ArtinGaloisProofs.CochainHeckeOperator.placeEmbedding_mul, mul_assoc] using this
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, mul_assoc, ArtinGaloisProofs.CochainHeckeOperator.placeEmbedding_comm_of_component_eq_one w _ _ (ArtinGaloisProofs.CochainHeckeOperator.placeComponent_placeEmbedding_of_ne (Ne.symm e) _)]
end ArtinGaloisProofs.SphericalSumsCommute
