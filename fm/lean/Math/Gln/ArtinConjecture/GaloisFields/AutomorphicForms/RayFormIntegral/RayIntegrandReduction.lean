import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.EdgeVectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.SlabPairingWeight
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def RayPt : Prop := Hyp → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N)
    (b₀' : X₀.ι ≃ Fin X₀.q ⊕ Fin X₀.q' ⊕ Unit), ∃ ε : ℤˣ, ∀ (X : Setup K N) b, Fix X X₀ → HEq b b₀' →
    ∀ φ (η : X.ValuedDifferentialForm X.q), X.Closed false η → X.IsTest φ → ∀ (a : FiniteAdelicGeneralLinear₂ K N) (e' : Fin X.q → X.H) (x : X.H),
    x ∈ X.cone → ∀ (v' : X.δ → ℂ) (z : X.Z), z.1 ∈ X.cone → ∀ r : ℝ, 0 < r →
      ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * X.dlog z.1 (X.e (X.b₀ (τ (.inl ())))) *
          rayIntegrand X b φ a z.2.out e' x z.1 (fun i => X.e (X.b₀ (τ (.inr (.inl i))))) v'
            (η z.1 z.2.out fun i => X.e (X.b₀ (τ (.inr (.inr i))))) r =
      ((ε : ℤ) : ℂ) * (kk X * (((r ^ (X.q' + X.q) : ℝ) : ℂ) * (omI X φ η x a e' (r • z.1, z.2) ⬝ᵥ v')))

def KerInt : Prop := ArtinGalois.OmegaClosedThetaDecay.ThD → Hyp → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) φ, X.IsTest φ → ∀ (a a' : FiniteAdelicGeneralLinear₂ K N) (c : Fin (X.q + 1) → X.H),
    (∀ i, c i ∈ X.cone) → ∀ y ∈ X.cone, ∀ (u : Fin X.q' → X.H) (v' v : X.δ → ℂ),
    Integrable (fun p : (Fin X.q → ℝ) × ℝ => rayIntegrand X b φ a a' (edge₄ X c) (X.pt c p.1) y u v' v p.2)
      ((volume.restrict (Setup.simp X.q)).prod (volume.restrict (Set.Ioi (0 : ℝ))))

theorem rayFormRadialIntegral_of (hPt : RayPt) (hKI : KerInt) : RayFormRadialIntegral := by
  intro hTD hH K _ _ N X₀ b₀'
  obtain ⟨ε, hε⟩ := hPt hH K N X₀ b₀'
  refine ⟨ε, ?_⟩
  intro X b hfix hb φ η hη hφ c' hc v' z hz
  set μΔ : Measure (Fin X.q → ℝ) := volume.restrict (Setup.simp X.q) with hμΔ
  set μR : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ)) with hμR
  set cc : ℂ := ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ with hcc
  set s : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q) → ℂ := fun τ =>
    ((Equiv.Perm.sign τ : ℤ) : ℂ) * X.dlog z.1 (X.e (X.b₀ (τ (.inl ())))) with hs
  set f : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q) → (Fin X.q → ℝ) × ℝ → ℂ := fun τ p =>
    rayIntegrand X b φ c'.1 z.2.out (edge₄ X c'.2) (X.pt c'.2 p.1) z.1 (fun i => X.e (X.b₀ (τ (.inr (.inl i))))) v'
      (η z.1 z.2.out fun i => X.e (X.b₀ (τ (.inr (.inr i))))) p.2 with hf
  have hfi : ∀ τ, Integrable (f τ) (μΔ.prod μR) := fun τ =>
    hKI hTD hH K N X b φ hφ c'.1 z.2.out c'.2 hc z.1 hz _ v' _
  set FL : (Fin X.q → ℝ) × ℝ → ℂ := fun p => cc * ∑ τ, s τ * f τ p with hFL
  have hFLi : Integrable FL (μΔ.prod μR) :=
    (integrable_finsetSum _ fun τ _ => (hfi τ).const_mul (s τ)).const_mul cc
  set FR : (Fin X.q → ℝ) × ℝ → ℂ := fun p =>
    ((p.2 ^ (X.q' + X.q) : ℝ) : ℂ) * (omI X φ η (X.pt c'.2 p.1) c'.1 (edge₄ X c'.2) (p.2 • z.1, z.2) ⬝ᵥ v') with hFR
  have hae : FL =ᵐ[μΔ.prod μR] fun p => ((ε : ℤ) : ℂ) * (kk X * FR p) := by
    rw [hμΔ, hμR, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((simp_compact X.q).measurableSet.prod measurableSet_Ioi)] with p hp
    exact hε X b hfix hb φ η hη hφ c'.1 (edge₄ X c'.2) (X.pt c'.2 p.1) (pt_mem X c'.2 hc p.1 hp.1) v' z hz p.2 hp.2
  have hεne : ((ε : ℤ) : ℂ) * kk X ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · rcases Int.units_eq_one_or ε with h | h <;> simp [h]
    · unfold kk; exact_mod_cast (ArtinGaloisProofs.SlabStokes.card_pos X).ne'
  have hFR_eq : FR =ᵐ[μΔ.prod μR] fun p => (((ε : ℤ) : ℂ) * kk X)⁻¹ * FL p := by
    filter_upwards [hae] with p hp
    rw [hp, ← mul_assoc ((ε : ℤ) : ℂ) (kk X) (FR p), ← mul_assoc, inv_mul_cancel₀ hεne, one_mul]
  have hFRi : Integrable FR (μΔ.prod μR) := (hFLi.const_mul _).congr (hFR_eq.symm)
  have hL : topDegreeRayForm X b φ η c' v' z = ∫ p, FL p ∂(μΔ.prod μR) := by
    rw [hFL, integral_const_mul, integral_finsetSum _ fun τ _ => (hfi τ).const_mul (s τ)]
    unfold topDegreeRayForm
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_const_mul, integral_prod _ (hfi τ)]
    rfl
  have hR : rad X (SimplexIntegratedIntegrand X φ η c' v') z = ∫ p, FR p ∂(μΔ.prod μR) := by
    rw [integral_prod_symm _ hFRi]
    unfold rad SimplexIntegratedIntegrand
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [← integral_const_mul]
  rw [hL, hR, integral_congr_ae hae, integral_const_mul, integral_const_mul]

end ArtinGaloisProofs.RayFormEdgeVectors
