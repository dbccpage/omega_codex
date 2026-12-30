import Gln.ArtinConjecture.GaloisFields.TraceFormula.GeometricSide.MeanSymmetry
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.MeanHolomorphy
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Polynomials
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.GeometricSideMeanSymmetry
open ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

lemma a3_W0 (h3 : ArtinGalois.PW.CompactGroupMomentBounds) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (c : Consts) : ∃ N₀ : ℕ, ∀ (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants), BaseField k → Tw.N = 2 * n + 1 → N₀ ≤ Tw.N → (W0 T Tw n gc).A3 c := by
  obtain ⟨N₀, h⟩ := h3 k k' L K hS T c
  refine ⟨N₀, fun Tw n gc hB hN hN₀ => ?_⟩
  obtain ⟨hp, hi, hsup, hl31, hl32⟩ := h Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hB hN hN₀
  refine ⟨hp, hi, fun i => ?_, fun i => fun l l' _ => le_rfl, fun i => trivial,
    fun i l l' _ _ b _ b' _ => trivial, fun i l b _ => trivial, fun i l b _ => ?_,
    ⟨1, fun i l hl => ?_⟩, hsup, hl31, hl32⟩
  · show IsProbabilityMeasure (Measure.dirac ())
    infer_instance
  · exact ⟨fun s _ => MeasurableSpace.measurableSet_top, ‖b ()‖, fun o => by cases o; exact le_rfl⟩
  · show Module.Finite ℂ (⊤ : Submodule ℂ (Unit → ℂ)) ∧
      (Module.finrank ℂ (⊤ : Submodule ℂ (Unit → ℂ)) : ℝ) ≤ (1 : ℕ) * (1 + Real.log l) ^ (1 : ℕ)
    refine ⟨inferInstance, ?_⟩
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_unit]
    have := Real.log_nonneg hl
    simp; linarith

lemma apMean : ArtinGalois.MeanValueSeriesProperties.Mean := ArtinGalois.MeanValueTheory.mean_holds ArtinGalois.MeanValueTheory.mono_holds (ArtinGalois.MeanValueTheory.poly_holds ArtinGalois.MeanValueTheory.mono_holds)
lemma apPoly : ArtinGalois.MeanValueSeriesProperties.Poly := ArtinGalois.MeanValueTheory.poly_holds ArtinGalois.MeanValueTheory.mono_holds

lemma mean_sum_smul {B : Base} {c : Consts} {W : TowerWithFamilies B} (hAx : B.toPlaces.HasBoundedNormMultiplicity) (hA : W.A3 c) {i : W.Fam} {l : ℝ}
    (hl : 1 ≤ l) {ι : Type} (S : Finset ι) (cf : ι → ℂ) (F : ι → W.K → ℂ) (hF : ∀ j ∈ S, F j ∈ W.LenK i l)
    (M : ℝ) (a : B.P → ℂ) (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) :
    W.placewiseMean i (∑ j ∈ S, cf j • F j) a = ∑ j ∈ S, cf j * W.placewiseMean i (F j) a := by
  have hlin := fun f hf => ((apMean B c W hAx hA).2 i l hl f hf).2.2.1
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := hlin 0 (zero_mem _) 0 (zero_mem _) 1 M a ha
    simp only [one_smul, add_zero, one_mul] at h
    linear_combination -h
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hS : ∑ j ∈ S, cf j • F j ∈ W.LenK i l :=
      Submodule.sum_mem _ fun j' h' => Submodule.smul_mem _ _ (hF j' (Finset.mem_insert_of_mem h'))
    rw [hlin (F j) (hF j (Finset.mem_insert_self _ _)) _ hS (cf j) M a ha,
      ih fun j' h' => hF j' (Finset.mem_insert_of_mem h')]

lemma consts_theta_le (R : ℕ) : (⟨R, 0, 0⟩ : Consts).ϑ ≤ th R := by
  unfold Consts.ϑ Consts.R th
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith

lemma pt_ball (hpl : ArtinGalois.PW.PlAx) (hb : SatakeBoundAndDual) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hB : BaseField k) (R : ℕ) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ (Tw : Tower2 k) (n : ℕ) {m : ℕ} (π : Fin m → (base T).Form)
      (z : (Fin m → ℂ) × (Fin m → ℂ)), (∀ a, (base T).rank (π a) ≤ R) → Reg (th R) 0 z → ∀ p,
      ‖(∑ j, sh ((W0 T Tw n gc).dat ((base T).star (π j))) (z.2 j) - ∑ a, sh ((W0 T Tw n gc).dat (π a)) (z.1 a)) p‖ ≤
        (2 * m * K₁) * (nm p : ℝ) ^ (-(⟨R, 0, 0⟩ : Consts).ϑ / 2) := by
  obtain ⟨hd, hst⟩ := hb k k' L K hS T gc hB
  obtain ⟨K₀, hK₀⟩ := hd R
  refine ⟨max K₀ 0, le_max_right _ _, fun Tw n m π z hπ hz p => ?_⟩
  have hAx : (base T).toPlaces.HasBoundedNormMultiplicity := hpl k
  have hn2 : 2 ≤ nm p := ((ArtinGalois.MeanValueTheory.mono_holds _ hAx).1 p).2.2.2
  have hn1 : (1 : ℝ) ≤ nm p := by exact_mod_cast (by omega : 1 ≤ nm p)
  have hc := consts_theta_le R
  have hϑ : 0 < th R := by unfold th; positivity
  have hc0 : 0 ≤ (⟨R, 0, 0⟩ : Consts).ϑ := by unfold Consts.ϑ; positivity
  have hterm : ∀ (ρ : (base T).Form) (u : ℂ), (base T).rank ρ ≤ R → -(th R / 8) < u.re →
      ‖sh ((W0 T Tw n gc).dat ρ) u p‖ ≤ max K₀ 0 * (nm p : ℝ) ^ (-(⟨R, 0, 0⟩ : Consts).ϑ / 2) := by
    intro ρ u hρ hu
    simp only [sh]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    have h1 : ‖(W0 T Tw n gc).dat ρ p‖ ≤ max K₀ 0 * (nm p : ℝ) ^ (-th R) := by
      simp only [TowerWithFamilies.dat, off]
      split_ifs
      · simp only [norm_zero]; positivity
      · exact (hK₀ ρ p hρ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 : (nm p : ℝ) ^ (-u).re ≤ (nm p : ℝ) ^ (th R / 8) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by simp only [Complex.neg_re]; linarith)
    calc _ ≤ max K₀ 0 * (nm p : ℝ) ^ (-th R) * (nm p : ℝ) ^ (th R / 8) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = max K₀ 0 * (nm p : ℝ) ^ (-th R + th R / 8) := by rw [mul_assoc, ← Real.rpow_add (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1
          (show -th R + th R / 8 ≤ -(⟨R, 0, 0⟩ : Consts).ϑ / 2 by linarith)) (le_max_right _ _)
  rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
  calc _ ≤ ‖∑ j, sh ((W0 T Tw n gc).dat ((base T).star (π j))) (z.2 j) p‖ + ‖∑ a, sh ((W0 T Tw n gc).dat (π a)) (z.1 a) p‖ :=
        norm_sub_le _ _
    _ ≤ ∑ j, ‖sh ((W0 T Tw n gc).dat ((base T).star (π j))) (z.2 j) p‖ + ∑ a, ‖sh ((W0 T Tw n gc).dat (π a)) (z.1 a) p‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ ∑ j : Fin m, max K₀ 0 * (nm p : ℝ) ^ (-(⟨R, 0, 0⟩ : Consts).ϑ / 2) +
          ∑ a : Fin m, max K₀ 0 * (nm p : ℝ) ^ (-(⟨R, 0, 0⟩ : Consts).ϑ / 2) :=
        add_le_add (Finset.sum_le_sum fun j _ => hterm _ _ (le_trans (le_of_eq (hst (π j)).2.1) (hπ j))
            (by have := hz.2 j; simp only [neg_zero, zero_sub] at this; linarith))
          (Finset.sum_le_sum fun a _ => hterm _ _ (hπ a)
            (by have := (abs_lt.1 (hz.1 a)).1; simp only [sub_zero] at this; linarith))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
end ArtinGaloisProofs.GeometricSideMeanSymmetry
