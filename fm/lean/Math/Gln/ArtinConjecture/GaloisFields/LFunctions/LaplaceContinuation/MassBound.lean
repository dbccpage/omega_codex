import Gln.ArtinConjecture.GaloisFields.LFunctions.LaplaceContinuation.ConductorBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex
noncomputable section
namespace ArtinGaloisProofs.a12_s3
open ArtinGalois.AW ArtinGalois.AsaiFamilyMasses ArtinGalois.PW

theorem massPolynomialBound_holds : ArtinGalois.AutomorphicHeckeAnalysis.MassPolynomialBound := by
  intro hA R r h1 hr k _ _ k' L K _ _ hS T gc hb Tw n G η C O M Ω hη hM hRN hfam hL74
  obtain ⟨i, -⟩ := hfam 0
  obtain ⟨Aε, Kε, hKε, heps⟩ := (hA.epsG k k' L K hS T gc hb R Tw hRN M).1 i
  obtain ⟨-, KL, hKL⟩ := hL74
  set B := KL * (W0 T Tw n gc).X i ^ (O - r * M) * (W0 T Tw n gc).T i ^ (C * M)
  refine ⟨Aε, max B 0 * Kε, fun π hπ => ?_⟩
  have hc1 : 1 ≤ (base T).cond π := condGe_holds k k' L K hS T π
  have hx0 : 0 < (base T).cond π := by linarith
  set c0 : ℝ := Kε⁻¹ * (base T).cond π ^ (-Aε)
  have hc0 : 0 < c0 := by positivity
  let cfg : Cf (base T) r := ⟨⟨1, by omega⟩, ⟨![π], by
    show ∑ a : Fin 1, (base T).rank (![π] a) = r
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]; exact hπ⟩⟩
  have hrk : (base T).rank π ≤ R := by show π.out.1.n ≤ R; omega
  have hlow : ∀ t : Fin 1 → ℝ, c0 ≤ Cc (B := base T) (m := 1) ![π] t ^ (η * M) * ∏ a : Fin 1, ‖eps Tw i (![π] a) (line M t a)‖ := by
    intro t
    simp only [Cc, Fin.prod_univ_one, Matrix.cons_val_zero]
    have hCc : 1 ≤ ((base T).cond π * (1 + |t 0|)) ^ (η * M) :=
      Real.one_le_rpow (by nlinarith [abs_nonneg (t 0)]) (by positivity)
    have he := (heps π (line M t 0) hrk (by simp [line, abs_of_pos hM])).1
    calc c0 ≤ 1 * ‖eps Tw i π (line M t 0)‖ := by rw [one_mul]; exact he
      _ ≤ _ := by gcongr; simpa using hCc
  have hF : ENNReal.ofReal c0 * Ω.ν ![π] Set.univ ≤ ENNReal.ofReal B := by
    calc ENNReal.ofReal c0 * Ω.ν ![π] Set.univ = ∫⁻ t, ENNReal.ofReal c0 ∂(Ω.ν ![π]) := (lintegral_const _).symm
      _ ≤ ∫⁻ t, ENNReal.ofReal (Cc (B := base T) (m := 1) ![π] t ^ (η * M) * ∏ a : Fin 1, ‖eps Tw i (![π] a) (line M t a)‖) ∂(Ω.ν ![π]) :=
          lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hlow t)
      _ ≤ ∑' c : Cf (base T) r, ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (η * M) *
            ∏ a, ‖eps Tw i (c.2.1 a) (line M t a)‖) ∂Ω.ν c.2.1 := (by refine le_trans ?_ (ENNReal.le_tsum cfg); exact le_rfl)
      _ ≤ ENNReal.ofReal B := hKL i
  have hfin : Ω.ν ![π] Set.univ ≠ ⊤ := by
    have := (Ω.fin 1 ![π]).1
    exact measure_ne_top _ _
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hF
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le, ENNReal.toReal_ofReal'] at h2
  have e : max B 0 * Kε * (base T).cond π ^ Aε = max B 0 / c0 := by
    simp only [c0]
    rw [Real.rpow_neg hx0.le]
    field_simp
  rw [e, le_div_iff₀ hc0, mul_comm]
  exact h2

end ArtinGaloisProofs.a12_s3
