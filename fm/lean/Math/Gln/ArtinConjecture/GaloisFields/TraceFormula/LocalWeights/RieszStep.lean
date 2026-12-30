import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.ScalarMultiplication
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.KirillovTranslateScaling
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem core (Q : QL G) {m : ℕ} (σ : LocalCorrespondence.Irr Q.x (m + 1)) (μ : Measure (Q.BorelMatrixSpace (m + 1)))
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (t : Q.x.G (m + 1)) (W : Q.x.G (m + 1) → ℂ) (c₀ : ℂ)
    (hW : W ∈ σ.Wh Q.Dx.ψ) (hWt : W t = 1)
    (hA : ∀ W' ∈ σ.Wh Q.Dx.ψ, ∫ s, Φ s * conj (Q.InertTestFunctionOfWhittaker W' s) ∂μ =
      c₀ * conj (∫ u, Q.per (Q.tr (u.1 * t⁻¹) W') ∂(ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.normalizedHaarMeasureGLIntegers Q (m + 1))))
    (hSph : ∀ X ∈ σ.Wh Q.Dx.ψ,
      (∫ u, Q.per (Q.tr u.1 X) ∂(ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.normalizedHaarMeasureGLIntegers Q (m + 1))) * Q.kirillovProduct₂ W W = Q.kirillovProduct₂ X W * Q.per W)
    (hinv : ∀ X ∈ σ.Wh Q.Dx.ψ, ∀ Y ∈ σ.Wh Q.Dx.ψ, ∀ a : Q.x.G (m + 1), Q.kirillovProduct₂ (Q.tr a X) (Q.tr a Y) = Q.kirillovProduct₂ X Y)
    (hherm : ∀ X ∈ σ.Wh Q.Dx.ψ, ∀ Y ∈ σ.Wh Q.Dx.ψ, Q.kirillovProduct₂ Y X = conj (Q.kirillovProduct₂ X Y))
    (hinj : ∀ X ∈ σ.Wh Q.Dx.ψ, ∀ Y ∈ σ.Wh Q.Dx.ψ, (∀ Z ∈ σ.Wh Q.Dx.ψ, Q.kirillovProduct₂ X Z = Q.kirillovProduct₂ Y Z) → X = Y)
    (hpos : ∀ X ∈ σ.Wh Q.Dx.ψ, X ≠ 0 → Q.kirillovProduct₂ X X ≠ 0) :
    ∀ b : ℂ, Q.IsInertWhittakerValue μ Φ σ b ↔ b * Q.kirillovProduct₂ W W = c₀ * conj (Q.per W) := by
  have hWne : W ≠ 0 := fun h => by
    have := congrFun h t
    simp [hWt] at this
  have hk : Q.kirillovProduct₂ W W ≠ 0 := hpos W hW hWne
  have hkr : conj (Q.kirillovProduct₂ W W) = Q.kirillovProduct₂ W W := (hherm W hW W hW).symm
  set l : ℂ := c₀ * conj (Q.per W) / Q.kirillovProduct₂ W W with hl
  have hWt' : Q.tr t W ∈ σ.Wh Q.Dx.ψ := tr_mem Q σ t hW
  have hWb : (fun g => l * Q.tr t W g) ∈ σ.Wh Q.Dx.ψ := smul_mem Q.Dx.ψ σ l hWt'
  have key : ∀ W' ∈ σ.Wh Q.Dx.ψ, ∫ s, Φ s * conj (Q.InertTestFunctionOfWhittaker W' s) ∂μ = Q.kirillovProduct₂ (fun g => l * Q.tr t W g) W' := by
    intro W' hW'
    have hX : Q.tr t⁻¹ W' ∈ σ.Wh Q.Dx.ψ := tr_mem Q σ t⁻¹ hW'
    have hfun : (fun u : RamanujanSelberg.KO Q.x.v (m + 1) => Q.per (Q.tr (u.1 * t⁻¹) W')) =
        fun u => Q.per (Q.tr u.1 (Q.tr t⁻¹ W')) := by
      funext u; rw [tr_tr]
    have hI := hSph _ hX
    have hback : Q.tr t (Q.tr t⁻¹ W') = W' := by rw [tr_tr, mul_inv_cancel]; funext x; simp [QL.tr]
    have hinv' := hinv _ hX _ hW t
    rw [hback] at hinv'
    rw [hA W' hW', hfun, kirillovPairing_const_mul_left₂]
    have hI' : (∫ u, Q.per (Q.tr u.1 (Q.tr t⁻¹ W')) ∂(ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.normalizedHaarMeasureGLIntegers Q (m + 1))) =
        Q.kirillovProduct₂ W' (Q.tr t W) * Q.per W / Q.kirillovProduct₂ W W := by
      rw [eq_div_iff hk, hI, ← hinv']
    rw [hI', hherm _ hW' _ hWt', hl, map_div₀, map_mul, hkr]
    field_simp
  intro b
  constructor
  · rintro ⟨Wb, hWbm, hrep, hb1⟩
    have heq : Wb = fun g => l * Q.tr t W g := by
      refine hinj _ hWbm _ hWb fun Z hZ => ?_
      rw [hrep Z hZ, key Z hZ]
    have hbl : b = l := by
      rw [← hb1, heq]
      simp [QL.tr, hWt]
    rw [hbl, hl, div_mul_cancel₀ _ hk]
  · intro hb
    have hbl : b = l := by rw [hl, eq_div_iff hk, hb]
    refine ⟨fun g => l * Q.tr t W g, hWb, fun Z hZ => (key Z hZ).symm, ?_⟩
    simp [QL.tr, hWt, hbl]

end ArtinGaloisProofs.KirillovTranslateScaling
