import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.LengthBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis

theorem testPolynomial_mem : TestPolynomialLengthBound := by
  unfold TestPolynomialLengthBound
  intro A R r hr p8
  intro k _ _ k' L K _ _ hS T gc hb η hη C
  refine ⟨r + 1, fun n hn O => ⟨0, fun M₀ _ => ⟨0, fun Tw hN _ _ G _ _ M Ω _ _ _ c x i => ?_⟩⟩⟩
  have hax : HasBoundedNormMultiplicity (places k) := A.pl k
  have hq : ∀ p : (base T).P, 1 ≤ nm p := fun p => le_trans (by norm_num) (two_le_primeNorm₂ hax p)
  obtain ⟨K₁, hK₁⟩ := (A.b41 k k' L K hS T gc hb).1 R
  have hrank : ∀ a, (base T).rank (c.2.1 a) ≤ r + 1 := fun a => by
    have := Finset.single_le_sum (f := fun a => (base T).rank (c.2.1 a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [c.2.2] at this
    exact this
  have hth : 0 < th R := by unfold th; positivity
  have hK : ∀ a p, ‖(base T).dat (c.2.1 a) p‖ ≤ max K₁ 0 := by
    intro a p
    have h := hK₁ (c.2.1 a) p (by have := hrank a; omega)
    have h1 : (nm p : ℝ) ^ (-th R) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq p) (by linarith)
    calc _ ≤ K₁ * (nm p : ℝ) ^ (-th R) := h
      _ ≤ max K₁ 0 * (nm p : ℝ) ^ (-th R) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max K₁ 0 * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ = max K₁ 0 := mul_one _
  have heps : ∀ a, Continuous (eps Tw i (c.2.1 a)) ∧
      ∃ ce > (0 : ℝ), ∀ u : ℂ, u.re = 2 → ce ≤ ‖eps Tw i (c.2.1 a) u‖ := by
    intro a
    have hr' : (base T).rank (c.2.1 a) < Tw.N := by rw [hN]; have := hrank a; omega
    obtain ⟨K₂, hK₂, h⟩ := (A.functionalEquation₃ k k' L K hS T gc hb Tw n (c.2.1 a) hN hr').2 2
    obtain ⟨hd, hlow⟩ := h i
    refine ⟨hd.continuous, K₂⁻¹ * Tw.X i.1 ^ (-(((base T).rank (c.2.1 a) : ℝ) * 2)),
      by have := X_pos Tw i.1; positivity, fun u hu => ?_⟩
    have := (hlow u (by rw [hu]; norm_num)).1
    rwa [hu] at this
  have hY : 0 < Ytr T Tw n gc r i := by
    unfold Ytr TowerWithFamilies.X
    exact Real.rpow_pos_of_pos (pow_pos (T_pos Tw i.1) _) _
  exact mem_core T Tw n gc hax i c.2.1 x (max K₁ 0) hK (le_max_right _ _) heps _ hY

end ArtinGaloisProofs.a12_s12
