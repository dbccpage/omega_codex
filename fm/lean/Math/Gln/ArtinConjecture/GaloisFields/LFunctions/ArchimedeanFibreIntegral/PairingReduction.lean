import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanFibreIntegral.EquivariantDifference
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.KernelOperatorEquivariance
open ArtinGalois.Z

theorem eqv_of_closed {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {d : Bool} {n : ℕ}
    (η : X.ValuedDifferentialForm n) (hη : X.Closed d η) : X.Eqv d η :=
  ⟨hη.smooth, hη.eqv, hη.lev, hη.scale, hη.basic⟩

theorem s3N : ArtinGalois.Z.S3N := by
  unfold ArtinGalois.Z.S3N
  intro hQ hL hSt hG h3a h3b
  unfold ArtinGalois.Z.S3
  intro hKZ K _ _ N Φ q q' b₀ b₂
  by_cases hex : ∃ X₀ : Setup K N, X₀.Φ = Φ ∧ X₀.q = q ∧ X₀.q' = q' ∧
      HEq X₀.b₀ (b₀ : Unit ⊕ Fin q' ⊕ Fin q ≃ Φ × Fin N × Fin N) ∧
      HEq X₀.b₂ (b₂ : Unit ⊕ Fin q' ⊕ (Φ × Fin N × Fin N) ⊕ Fin q ≃ (Φ × Fin N × Fin N) ⊕ (Φ × Fin N × Fin N))
  · obtain ⟨X₀, h1, h2, h3, h4, h5⟩ := hex
    obtain ⟨ε, hε⟩ := h3a hQ hL K N X₀
    refine ⟨ε, fun X e1 e2 e3 e4 e5 => ?_⟩
    have hfix : Fix X X₀ := ⟨e1.trans h1.symm, e2.trans h2.symm, e3.trans h3.symm, e4.trans h4.symm,
      e5.trans h5.symm⟩
    obtain ⟨r1, hr1⟩ := hε X hfix
    obtain ⟨r2, hr2⟩ := h3b hG hKZ K N X
    refine ⟨max r1 r2, fun D η' η hD hη' hη s hs => ?_⟩
    obtain ⟨A, hA, hIA, hJ⟩ := hr1 η hη s (lt_of_le_of_lt (le_max_left _ _) hs)
    have hE := hr2 η hη s (lt_of_le_of_lt (le_max_right _ _) hs) A hA hIA
    have hE' := eqv_sub X A η (X.gam s) hA hη
    have h0 := (hSt hQ hL K N X D η' η hD hη' hη).1 _ hE' hE
    have hiA := ((hQ K N X D η' η hD hη' hη).2 A hA).1
    have hiη := ((hQ K N X D η' η hD hη' hη).2 η (eqv_of_closed X η hη)).1
    rw [hJ D η' hD hη']
    have hp : X.pair D η' (fun x a => A x a - X.gam s • η x a) = X.pair D η' A - X.gam s * X.pair D η' η := by
      unfold Setup.pair
      simp only [top_sub]
      rw [integral_sub hiA (hiη.const_mul _), integral_const_mul]
    rw [hp] at h0
    rw [sub_eq_zero.mp h0]
    ring
  · refine ⟨1, fun X e1 e2 e3 e4 e5 => absurd ⟨X, e1, e2, e3, e4, e5⟩ hex⟩

end ArtinGaloisProofs.KernelOperatorEquivariance
