import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormEquivariance.AlternatingMapIntegral
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.AlternatingMapIntegrals

theorem omI_lev {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {φ : Setup.Test (K := K) (N := N)}
    (hφ : X.IsTest φ) (η : X.ValuedDifferentialForm X.q) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H)
    (z : X.Z) : omI X φ η x (a * u) v z = omI X φ η x a v z := by
  have h : ∀ l : GL (Fin N) K, φ ((a * u)⁻¹ * iK K N l * z.2.out).val = φ (a⁻¹ * iK K N l * z.2.out).val := fun l => by
    rw [_root_.mul_inv_rev, mul_assoc u⁻¹ a⁻¹, mul_assoc u⁻¹, Units.val_mul, (hφ.2.2 u⁻¹ (inv_mem hu) _).2]
  simp only [omI, h]

theorem omJ : OmJ := by
  intro hDiv h1 h2 h3 h4 h5 hT h1a h1b h2' hP hQ hQL hSt hS K _ _ N X₀
  have H : Hyp := ⟨hT, h1a, h1b, h2', hP, hQ, hQL, hSt, hS⟩
  obtain ⟨ε, hε⟩ := h5 H K N X₀
  refine ⟨ε, fun X hX D η' η φ hD hη' hη hφ => ?_⟩
  have hex : ∀ x ∈ X.cone, ∀ a, ∃ w : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ),
      ∀ v, w v = ∫ z in D, omI X φ η x a v z ∂X.μ :=
    fun x hx a => mk_int (X.μ.restrict D) (fun v z => omI X φ η x a v z)
      (fun v => (h2 H K N X D φ η hD hη hφ a v).1 x hx)
      (ae_restrict_of_forall_mem hD.1 fun z hz => (h1 H K N X φ η hη hφ x hx z (hD.2.1 z hz) a).1)
  let om : X.ValuedDifferentialForm X.q := fun x a => if hx : x ∈ X.cone then (hex x hx a).choose else 0
  have hom' : ∀ x ∈ X.cone, ∀ a v, om x a v = ∫ z in D, omI X φ η x a v z ∂X.μ := fun x hx a v => by
    simp only [om, dif_pos hx]; exact (hex x hx a).choose_spec v
  have hom : IsKernelIntegralForm X D φ η om := hom'
  have hE : X.Eqv false om :=
    { smooth := fun a => contDiffOn_alternating_of_basis (fun x => om x a) X.cone fun t =>
        ((h2 H K N X D φ η hD hη hφ a _).2).congr fun x hx => hom' x hx a _
      eqv := fun g x hx a v => by
        rw [hom' _ (ArtinGaloisProofs.z6quo.act_cone X g hx), hom' x hx]
        exact (h3 H K N X D φ η hD hη hφ).1 g x hx a v
      lev := fun u hu x hx a => by
        refine ContinuousAlternatingMap.ext fun v => ?_
        rw [hom' x hx, hom' x hx]
        exact setIntegral_congr_fun hD.1 fun z hz => omI_lev X hφ η hu x a v z
      scale := fun r hr x hx a v => by
        rw [hom' _ (ArtinGaloisProofs.z6quo.smul_cone X hr hx), hom' x hx]
        exact (h3 H K N X D φ η hD hη hφ).2 r hr x hx a v
      basic := fun x hx a v i hv => by
        rw [hom' x hx]
        exact setIntegral_eq_zero_of_forall_eq_zero fun z hz =>
          (h1 H K N X φ η hη hφ x hx z (hD.2.1 z hz) a).2 v i hv }
  exact ⟨om, hom, ⟨hE.smooth, hE.eqv, hE.lev, hE.scale, hE.basic, h4 H hDiv h1 h2 K N X D φ η om hD hη hφ hom hE⟩,
    hε X hX D η' η φ om hD hη' hη hφ hom⟩

end ArtinGaloisProofs.AlternatingMapIntegrals
