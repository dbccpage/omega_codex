import Gln.ArtinConjecture.GaloisFields.Analysis.ConeRadialIntegration.ChangeOfVariables
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ConeRadialIntegral

theorem core {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι)
    (hq : X.q + X.q' + 1 = Fintype.card X.ι) (η : X.ValuedDifferentialForm X.q) (β : X.ValuedDifferentialForm X.q') (hη : X.Closed0 false η)
    (hβ : X.Closed0 true β) (a : FiniteAdelicGeneralLinear₂ K N) (σ : Fin (Fintype.card X.ι) → X.Z) (hσ : ∀ i, (σ i).1 ∈ X.cone) :
    ((X.orient o σ : ℤ) : ℂ) * ∫ y in X.openSimplexCone σ ∩ ArtinGalois.CupProductOnCone.determinantSlab X a, X.top y (β y a) (η y a) =
      ((εg X.Φ X.q X.q' X.b₀ o : ℤ) : ℂ) * ArtinGalois.CupProductOnCone.sint X hq β η a σ := by
  have hV := det_vertices_eq_sign_mul_det X hq σ o
  set d := Matrix.det (Matrix.of fun i j : Fin (Fintype.card X.ι) => (σ j).1 (o i).1 (o i).2.1 (o i).2.2) with hd
  have horient : X.orient o σ = ((SignType.sign d : SignType) : ℤ) := rfl
  rcases Int.units_eq_one_or (εg X.Φ X.q X.q' X.b₀ o) with he | he
  · rw [he] at hV ⊢
    simp only [Units.val_one, Int.cast_one, one_mul] at hV ⊢
    by_cases h0 : d = 0
    · rw [simplexIntegral_eq_zero_of_det_eq_zero X hq σ a hσ η β hη hβ (by rw [hV, h0]), horient, h0]; simp
    · rw [lhs_eq X hq σ a hσ η β hη hβ (by rw [hV]; exact h0), hV, horient, ← mul_assoc]
      rcases lt_or_gt_of_ne h0 with h | h
      · simp [sign_neg h]
      · simp [sign_pos h]
  · rw [he] at hV ⊢
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hV ⊢
    by_cases h0 : d = 0
    · rw [simplexIntegral_eq_zero_of_det_eq_zero X hq σ a hσ η β hη hβ (by rw [hV, h0, neg_zero]), horient, h0]; simp
    · rw [lhs_eq X hq σ a hσ η β hη hβ (by rw [hV]; exact neg_ne_zero.mpr h0), hV, horient, ← mul_assoc]
      rcases lt_or_gt_of_ne h0 with h | h
      · simp [sign_neg h, sign_pos (neg_pos.mpr h)]
      · simp [sign_pos h, sign_neg (neg_neg_of_pos h)]

end ArtinGaloisProofs.ConeRadialIntegral

theorem ArtinGalois.CupProductOnCone.coneRad_holds : ArtinGalois.CupProductOnCone.ConeRad := by
  unfold ArtinGalois.CupProductOnCone.ConeRad
  intro K _ _ N X₀ o₀
  refine ⟨ArtinGaloisProofs.ConeRadialIntegral.εg X₀.Φ X₀.q X₀.q' X₀.b₀ o₀, ?_⟩
  intro X o hq hfix ho η β hη hβ a σ hσ
  obtain ⟨h1, h2, h3, hb, -⟩ := hfix
  rw [ArtinGaloisProofs.ConeRadialIntegral.core X o hq η β hη hβ a σ hσ, ArtinGaloisProofs.ConeRadialIntegral.εg_congr h1 h2 h3 hb ho]
