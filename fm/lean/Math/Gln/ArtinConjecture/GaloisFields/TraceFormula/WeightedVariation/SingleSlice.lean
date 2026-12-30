import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.ConductorSplitting
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4

variable {k : Fld} [NumberField k] [IsCMField k]

theorem q_one_le (v : RamanujanSelberg.Pl k) : (1 : ℝ) ≤ RamanujanSelberg.q v := by
  have h : Ideal.absNorm v.asIdeal ≠ 0 := by rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem one_le_finprod_real {ι : Type} (f : ι → ℝ) (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ᶠ i, f i := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hf]
    calc (1 : ℝ) = ∏ _i ∈ hf.toFinset, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => h i
  · rw [finprod_of_infinite_mulSupport hf]

theorem one_le_prod_real {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  calc (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => h i

theorem one_le_mprod (s : Multiset ℂ) : (1 : ℝ) ≤ (s.map fun z => 1 + ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have : (1 : ℝ) ≤ 1 + ‖a‖ := by linarith [norm_nonneg a]
    nlinarith

theorem one_le_finiteConductor (f : RamanujanSelberg.Form k) : 1 ≤ finiteConductor f :=
  one_le_finprod_real _ fun v => one_le_pow₀ (q_one_le v)

theorem one_le_archimedeanConductor (f : RamanujanSelberg.Form k) : 1 ≤ archimedeanConductor f :=
  one_le_prod_real _ _ fun τ => one_le_mprod _

theorem one_le_configuration_finiteConductor {m : ℕ} (π : Fin m → Form k) : 1 ≤ CcF π :=
  one_le_prod_real _ _ fun a => one_le_finiteConductor _

theorem one_le_configuration_archConductor {m : ℕ} (π : Fin m → Form k) (t : Fin m → ℝ) : 1 ≤ CcI π t :=
  one_le_prod_real _ _ fun a => by
    have h1 := one_le_archimedeanConductor (π a).out.1
    have h2 : (1 : ℝ) ≤ 1 + |t a| := by linarith [abs_nonneg (t a)]
    nlinarith

theorem Cc_eq {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    {m : ℕ} (π : Fin m → (base T).Form) (t : Fin m → ℝ) : Cc π t = CcF (k := k) π * CcI (k := k) π t := by
  unfold Cc CcF CcI
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  show ArtinGalois.AutomorphicAnalyticInputs.cond (π a).out.1 * (1 + |t a|) = _
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond finiteConductor archimedeanConductor
  ring

theorem split_pow (a b s sF sI : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 0 ≤ s) (hF : 2 * s ≤ sF) (hI : 2 * s ≤ sI) :
    (a * b) ^ s ≤ a ^ sF + b ^ sI := by
  rw [Real.mul_rpow (by linarith) (by linarith)]
  have h1 : a ^ (2 * s) ≤ a ^ sF := Real.rpow_le_rpow_of_exponent_le ha hF
  have h2 : b ^ (2 * s) ≤ b ^ sI := Real.rpow_le_rpow_of_exponent_le hb hI
  have e1 : a ^ (2 * s) = (a ^ s) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by linarith)]; norm_num
  have e2 : b ^ (2 * s) = (b ^ s) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by linarith)]; norm_num
  have p1 : 0 ≤ a ^ s := Real.rpow_nonneg (by linarith) _
  have p2 : 0 ≤ b ^ s := Real.rpow_nonneg (by linarith) _
  nlinarith [sq_nonneg (a ^ s - b ^ s)]

theorem WX_le_WXw_add_WXw {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (s sF sI : ℝ) (hs : 0 ≤ s) (hF : 2 * s ≤ sF) (hI : 2 * s ≤ sI) (x : ArtinGalois.Pair.Dat k) :
    SpectralDataWeight T Sg r s x ≤ WXw T Sg r (fun c _ => CcF c.2.1 ^ sF) x + WXw T Sg r (fun c u => CcI c.2.1 u ^ sI) x := by
  unfold SpectralDataWeight WXw
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun c => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [← mul_add]
  refine mul_le_mul' le_rfl ?_
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg (by linarith [one_le_configuration_finiteConductor (k := k) c.2.1]) _)
    (Real.rpow_nonneg (by linarith [one_le_configuration_archConductor (k := k) c.2.1 u.1]) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Cc_eq T]
  exact split_pow _ _ _ _ _ (one_le_configuration_finiteConductor _) (one_le_configuration_archConductor _ _) hs hF hI

theorem T_one_le (Tw : Tower2 k) (e : ℕ) : 1 ≤ Tw.T e :=
  one_le_prod_real _ _ fun w => one_le_pow₀ (q_one_le w)

theorem X_one_le (Tw : Tower2 k) (e : ℕ) : 1 ≤ Tw.X e := one_le_pow₀ (T_one_le Tw e)

theorem Q_pos (t : ValuationSlice k) : 0 < t.Q :=
  Finset.prod_pos fun v _ => zpow_pos (by linarith [q_one_le v.1]) _

theorem bd_mono (K K' C C' O O' M Tv X Q D E : ℝ) (hK' : 0 ≤ K') (hK : K ≤ K') (hC : C ≤ C') (hO : O ≤ O')
    (hM : 0 ≤ M) (hT : 1 ≤ Tv) (hX : 1 ≤ X) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    K * Tv ^ (C * M) * X ^ O * max 1 Q ^ O * D * E ≤ K' * Tv ^ (C' * M) * X ^ O' * max 1 Q ^ O' * D * E := by
  have h1 : Tv ^ (C * M) ≤ Tv ^ (C' * M) := Real.rpow_le_rpow_of_exponent_le hT (mul_le_mul_of_nonneg_right hC hM)
  have h2 : X ^ O ≤ X ^ O' := Real.rpow_le_rpow_of_exponent_le hX hO
  have h3 : max 1 Q ^ O ≤ max 1 Q ^ O' := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hO
  have p1 : 0 ≤ Tv ^ (C * M) := Real.rpow_nonneg (by linarith) _
  have p2 : 0 ≤ X ^ O := Real.rpow_nonneg (by linarith) _
  have p3 : 0 ≤ max 1 Q ^ O := Real.rpow_nonneg (by linarith [le_max_left 1 Q]) _
  have p1' : 0 ≤ Tv ^ (C' * M) := Real.rpow_nonneg (by linarith) _
  have p2' : 0 ≤ X ^ O' := Real.rpow_nonneg (by linarith) _
  have step : K * Tv ^ (C * M) * X ^ O * max 1 Q ^ O ≤ K' * Tv ^ (C' * M) * X ^ O' * max 1 Q ^ O' := by
    rcases le_total K 0 with hK0 | hK0
    · have : K * Tv ^ (C * M) * X ^ O * max 1 Q ^ O ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hK0 p1) p2) p3
      exact this.trans (by positivity)
    · gcongr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right step hD) hE

theorem P_zero {r : ℕ} (Zf : Fix k r) : Zf.P 0 = 0 := by
  funext x
  simp [Fix.P]

theorem perSlice_of (hV : Vanish) (hF : FiniteWeightBound) (hA : ArchW) : PerSlice := by
  intro htree hnp htr hsl ha hb hc k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨ηF, hηF, CF, hF⟩ := hF htree hnp htr hsl ha hb hc k k' L K hS T gc hB g R
  obtain ⟨ηA, hηA, CA, hA⟩ := hA htree hnp htr hsl ha hb hc k k' L K hS T gc hB g R
  refine ⟨min ηF ηA / 2, by positivity, max CF CA, fun n O hn => ?_⟩
  obtain ⟨OF, MF, hF⟩ := hF n O hn
  obtain ⟨OA, MA, hA⟩ := hA n O hn
  refine ⟨max OF OA, max (max MF MA) 0, fun M₀ hM₀ => ?_⟩
  obtain ⟨κF, hF⟩ := hF M₀ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM₀)
  obtain ⟨κA, hA⟩ := hA M₀ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM₀)
  refine ⟨max κF κA, fun κ hκ Tw hN S M h1 h2 => ?_⟩
  obtain ⟨KF, hF⟩ := hF κ (le_trans (le_max_left _ _) hκ) Tw hN S M h1 h2
  obtain ⟨KA, hA⟩ := hA κ (le_trans (le_max_right _ _) hκ) Tw hN S M h1 h2
  have hM : 0 ≤ M := by linarith [le_max_right (max MF MA) 0]
  refine ⟨max KF 0 + max KA 0, fun i r hr t Sg ν d hU hH hSM => ⟨fun h0 => ?_, ?_⟩⟩
  · have hr0 : 0 < r := (Finset.mem_Icc.mp hr).1
    rw [h0, P_zero] at hH hSM
    exact hV ha k k' L K hS T r (g.Z r) hr0 Sg ν d _ hU hH hSM
  · obtain ⟨fF, mF, aeF, bF⟩ := hF i r hr t Sg ν d hU hH hSM
    obtain ⟨fA, mA, aeA, bA⟩ := hA i r hr t Sg ν d hU hH hSM
    have hs : 0 ≤ min ηF ηA / 2 * M := mul_nonneg (by positivity) hM
    have hsF : 2 * (min ηF ηA / 2 * M) ≤ ηF * M := by
      have := min_le_left ηF ηA; nlinarith
    have hsI : 2 * (min ηF ηA / 2 * M) ≤ ηA * M := by
      have := min_le_right ηF ηA; nlinarith
    have md : Measurable fun x => (‖d x‖₊ : ℝ≥0∞) := hSM.2.1.nnnorm.coe_nnreal_ennreal
    have hle : ∀ᵐ x ∂ν, SpectralDataWeight T Sg r (min ηF ηA / 2 * M) x * ‖d x‖₊ ≤ fF x * ‖d x‖₊ + fA x * ‖d x‖₊ := by
      filter_upwards [aeF, aeA] with x h1 h2
      rw [← add_mul]
      exact mul_le_mul' ((WX_le_WXw_add_WXw T Sg r _ _ _ hs hsF hsI x).trans (add_le_add h1 h2)) le_rfl
    refine (lintegral_mono_ae hle).trans ?_
    have mf : Measurable fun x => fF x * (‖d x‖₊ : ℝ≥0∞) := mF.mul md
    rw [lintegral_add_left mf]
    have hT1 := T_one_le Tw i.1
    have hX1 := X_one_le Tw i.1
    have hD : 0 ≤ t.Q ^ (-(M / 2)) := Real.rpow_nonneg (Q_pos t).le _
    have hE : 0 ≤ Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ) * (M / 2)) := Real.rpow_nonneg (by linarith) _
    have b1 := bd_mono KF (max KF 0) CF (max CF CA) OF (max OF OA) M (Tw.T i.1) (Tw.X i.1) t.Q _ _
      (le_max_right _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hM hT1 hX1 hD hE
    have b2 := bd_mono KA (max KA 0) CA (max CF CA) OA (max OF OA) M (Tw.T i.1) (Tw.X i.1) t.Q _ _
      (le_max_right _ _) (le_max_left _ _) (le_max_right _ _) (le_max_right _ _) hM hT1 hX1 hD hE
    have p1 : 0 ≤ Tw.T i.1 ^ (max CF CA * M) := Real.rpow_nonneg (by linarith) _
    have p2 : 0 ≤ Tw.X i.1 ^ max OF OA := Real.rpow_nonneg (by linarith) _
    have p3 : 0 ≤ max 1 t.Q ^ max OF OA := Real.rpow_nonneg (by linarith [le_max_left 1 t.Q]) _
    have nn : ∀ K' : ℝ, 0 ≤ K' → 0 ≤ K' * Tw.T i.1 ^ (max CF CA * M) * Tw.X i.1 ^ max OF OA * max 1 t.Q ^ max OF OA *
        t.Q ^ (-(M / 2)) * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ) * (M / 2)) := fun K' hK' =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK' p1) p2) p3) hD) hE
    refine (add_le_add (bF.trans (ENNReal.ofReal_le_ofReal b1)) (bA.trans (ENNReal.ofReal_le_ofReal b2))).trans
      (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (nn _ (le_max_right _ _)) (nn _ (le_max_right _ _))]
    congr 1
    ring

end ArtinGaloisProofs.a12_l4n
