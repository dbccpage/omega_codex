import Gln.ArtinConjecture.GaloisFields.LFunctions.QuotientEstimates.ContinuityLemmas
set_option autoImplicit false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz ArtinGaloisProofs.QuotientContinuity

theorem ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean.qCont_holds : ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean.QCont := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean.QCont
  intro hyp k k' L K _ _ _ _ hS T hk A hA
  obtain ⟨ana, -⟩ := hyp
  obtain ⟨A₀, hA₀⟩ := ana.a4 k k' L K hS T hk
  obtain ⟨C, -, hC⟩ := hA₀ (max A A₀) (le_max_right _ _)
  refine ⟨A + 1, fun n hn Tw hN gc i m π hrank => ?_⟩
  have hth : 0 < th (2 * A + 1) := by unfold th; positivity
  have hthr : ∀ r : ℕ, r ≤ 2 * A + 1 → th (2 * A + 1) ≤ 1 / ((r : ℝ) ^ 2 + 1) := by
    intro r hr; unfold th
    apply one_div_le_one_div_of_le (by positivity)
    have : (r : ℝ) ≤ ((2 * A + 1 : ℕ) : ℝ) := by exact_mod_cast hr
    gcongr
  have hlt : 2 * A + 1 < Tw.N := by rw [hN]; omega
  have hrk : ∀ a, (ArtinGalois.PW.base T).rank (π a) ≤ 2 * A + 1 := fun a =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hrank
  have hb41 := ana.b41 k k' L K hS T gc hk
  have hstar : ∀ ρ : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank ((ArtinGalois.PW.base T).star ρ) = (ArtinGalois.PW.base T).rank ρ :=
    fun ρ => (hb41.2 ρ).2.1
  have hDD : ∀ ρ ρ' : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank ρ ≤ 2 * A + 1 → (ArtinGalois.PW.base T).rank ρ' ≤ 2 * A + 1 →
      ∀ z : ℂ, -(2 * (th (2 * A + 1) / 20)) ≤ z.re → ContinuousAt ((W0 T Tw n gc).DD ρ ρ') z := by
    intro ρ ρ' h h' z hz
    apply continuousAt_DDc
    have := hthr (max ((ArtinGalois.PW.base T).rank ρ) ((ArtinGalois.PW.base T).rank ρ')) (max_le h h')
    push_cast at this
    have e : -2 / ((max ((ArtinGalois.PW.base T).rank ρ : ℝ) ((ArtinGalois.PW.base T).rank ρ' : ℝ)) ^ 2 + 1) =
      -(2 * (1 / ((max ((ArtinGalois.PW.base T).rank ρ : ℝ) ((ArtinGalois.PW.base T).rank ρ' : ℝ)) ^ 2 + 1))) := by ring
    rw [e]
    linarith
  have hA4 := hC 1 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  obtain ⟨Kb, hKb, hbr⟩ := hA4.brumleyBound₂
  have hne : ∀ ρ ρ' : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank ρ ≤ 2 * A + 1 → (ArtinGalois.PW.base T).rank ρ' ≤ 2 * A + 1 →
      ∀ z : ℂ, z.re = 0 → (W0 T Tw n gc).DD ρ ρ' z ≠ 0 := by
    intro ρ ρ' h h' z hz h0
    have hR' : 2 * A + 1 ≤ (⟨max A A₀, 1, C⟩ : Consts).R := by show 2 * A + 1 ≤ 2 * max A A₀ + 1; omega
    have hb := hbr ρ ρ' (h.trans hR') (h'.trans hR') z.im
    have e : (z.im : ℂ) * I = z := by apply Complex.ext <;> simp [hz]
    rw [e] at hb
    have h0' : ‖(ArtinGalois.PW.worldOfWeightMass T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩).DD ρ ρ' z‖ = 0 := by
      rw [show (ArtinGalois.PW.worldOfWeightMass T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩).DD ρ ρ' z = (W0 T Tw n gc).DD ρ ρ' z from rfl, h0,
        norm_zero]
    have c1 := cond_one_le T ρ
    have c2 := cond_one_le T ρ'
    have hp : 0 < (ArtinGalois.PW.base T).cond ρ * (ArtinGalois.PW.base T).cond ρ' * (1 + |z.im|) := by positivity
    have := mul_pos hKb (Real.rpow_pos_of_pos hp (-(⟨max A A₀, 1, C⟩ : Consts).C))
    linarith
  have hy : 0 < th (2 * A + 1) / 20 := by positivity
  have hom : ∀ ρ : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank ρ ≤ 2 * A + 1 → ∀ s : ℂ, s.re = th (2 * A + 1) / 20 →
      ContinuousAt (om T Tw n gc i ρ) s := by
    intro ρ hρ s hs
    have hs0 : s ≠ 0 := ne_zero_of_re (by rw [hs]; exact hy.ne')
    obtain ⟨K₁, -, hK⟩ := (ana.functionalEquation₃ k k' L K hS T gc hk Tw n ρ hN (hρ.trans_lt hlt)).2 0
    obtain ⟨-, A', K₁', J, hg⟩ := ana.epsG k k' L K hS T gc hk (2 * A + 1) Tw hlt 0
    obtain ⟨h1, -⟩ := ana.as k k' L K hS T gc hk Tw n 1 (ArtinGalois.PW.conjugateDualForm ρ)
    obtain ⟨h2, -⟩ := ana.as k k' L K hS T gc hk Tw n (-1) ρ
    have hr := hthr _ hρ
    have he : ContinuousAt (eps Tw i ρ) s := (hK i).1.continuous.continuousAt
    have hga : ContinuousAt (gam Tw ρ) s :=
      ((hg ρ hρ).1.differentiableAt (IsOpen.mem_nhds (isOpen_lt continuous_re continuous_const)
        (by show s.re < th (2 * A + 1); linarith))).continuousAt
    have hA1 : ContinuousAt (fun s => h1.choose (-s)) s := by
      have hreg : -(s : ℂ) ∈ {u : ℂ | -1 / (((ArtinGalois.PW.base T).rank (ArtinGalois.PW.conjugateDualForm ρ) : ℝ) ^ 2 + 1) < u.re} := by
        show -1 / (((ArtinGalois.PW.base T).rank (ArtinGalois.PW.conjugateDualForm ρ) : ℝ) ^ 2 + 1) < (-s).re
        rw [Complex.neg_re, hs, (hb41.2 ρ).2.1, neg_div]
        linarith
      exact (h1.choose_spec.1 _ hreg).continuousAt.comp (f := fun s : ℂ => -s) continuousAt_neg
    have hA2 : ContinuousAt (fun s => h2.choose s) s := by
      have hreg : (s : ℂ) ∈ {u : ℂ | -1 / (((ArtinGalois.PW.base T).rank ρ : ℝ) ^ 2 + 1) < u.re} := by
        show -1 / (((ArtinGalois.PW.base T).rank ρ : ℝ) ^ 2 + 1) < s.re
        rw [hs, neg_div]
        have : 0 < 1 / (((ArtinGalois.PW.base T).rank ρ : ℝ) ^ 2 + 1) := by positivity
        linarith
      exact (h2.choose_spec.1 _ hreg).continuousAt
    show ContinuousAt (fun s => eps Tw i ρ s * gam Tw ρ s * (AsC (W0 T Tw n gc) 1 (ArtinGalois.PW.conjugateDualForm ρ) (-s) / (-s)) *
      (AsC (W0 T Tw n gc) (-1) ρ s / s) / ((W0 T Tw n gc).Res ρ : ℂ)) s
    rw [asc_eq _ _ _ h1, asc_eq _ _ _ h2]
    exact (((he.mul hga).mul (hA1.div continuousAt_neg (neg_ne_zero.2 hs0))).mul
      (hA2.div continuousAt_id hs0)).div_const _
  have hre : ∀ (t : Fin m → ℝ) a, (line (th (2 * A + 1) / 20) t a).re = th (2 * A + 1) / 20 := by
    intro t a; simp [line]
  have hline : ∀ a, Continuous fun t : Fin m → ℝ => line (th (2 * A + 1) / 20) t a := by
    intro a; unfold line; fun_prop
  unfold ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean.dn
  refine Continuous.mul (continuous_finsetProd _ fun a _ => ?_)
    (continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_)
  · exact continuous_iff_continuousAt.2 fun t =>
      (hom (π a) (hrk a) _ (hre t a)).comp (f := fun t => line (th (2 * A + 1) / 20) t a) (hline a).continuousAt
  · by_cases hab : a < b
    · simp only [hab, if_true]
      refine continuous_pairFactor_comp (W0 T Tw n gc) (π a) (π b) _ _ (hline a) (hline b) (fun t => ?_) (fun t => ?_) (fun t => ?_)
        (fun t => ?_)
      · have hz : (0 - line (th (2 * A + 1) / 20) t a - line (th (2 * A + 1) / 20) t b).re = -(2 * (th (2 * A + 1) / 20)) := by
          simp only [Complex.sub_re, Complex.zero_re, hre]; ring
        exact continuousAt_DL_of_continuousAt_DD _ _ _ _ (hDD _ _ ((hstar _).le.trans (hrk a)) (hrk b) _ hz.ge) (ne_zero_of_re (by rw [hz]; linarith))
      · have hz : (0 + line (th (2 * A + 1) / 20) t a + line (th (2 * A + 1) / 20) t b).re = 2 * (th (2 * A + 1) / 20) := by
          simp only [Complex.add_re, Complex.zero_re, hre]; ring
        exact continuousAt_DL_of_continuousAt_DD _ _ _ _ (hDD _ _ (hrk a) ((hstar _).le.trans (hrk b)) _ (by rw [hz]; linarith))
          (ne_zero_of_re (by rw [hz]; linarith))
      · have hz : (0 + line (th (2 * A + 1) / 20) t a - line (th (2 * A + 1) / 20) t b).re = 0 := by
          simp only [Complex.sub_re, Complex.add_re, Complex.zero_re, hre]; ring
        exact denominator_inv_cont _ _ _ _ (hDD _ _ (hrk a) (hrk b) _ (by rw [hz]; linarith))
          (hne _ _ (hrk a) (hrk b) _ hz) (add_one_ne hz)
      · have hz : (0 + line (th (2 * A + 1) / 20) t b - line (th (2 * A + 1) / 20) t a).re = 0 := by
          simp only [Complex.sub_re, Complex.add_re, Complex.zero_re, hre]; ring
        exact denominator_inv_cont _ _ _ _ (hDD _ _ (hrk b) (hrk a) _ (by rw [hz]; linarith))
          (hne _ _ (hrk b) (hrk a) _ hz) (add_one_ne hz)
    · simp only [hab, if_false]
      exact continuous_const
