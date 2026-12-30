import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.RestrictedFiniteWeight
import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.SumOverSlices
import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.TruncatedTestFunction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4
variable {k : Fld} [NumberField k] [IsCMField k]
theorem perSlice3_of (hV : Vanish) (hF : RestrictedFiniteWeightBound) (hA : ArchW) : PerSlice3 := by
  intro htree hnp htr hsl ha hb hc k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨ηF, hηF, CF, hF⟩ := hF htree hnp htr hsl ha hb hc k k' L K hS T gc hB g R
  obtain ⟨ηA, hηA, CA, hA⟩ := hA htree hnp htr hsl ha hb hc k k' L K hS T gc hB g R
  refine ⟨min ηF ηA / 2, by positivity, max CF CA, fun n O hn => ?_⟩
  obtain ⟨OF, MF, hF⟩ := hF n O hn
  obtain ⟨OA, MA, hA⟩ := hA n O hn
  refine ⟨max OF OA, max (max MF MA) 0, fun M₀ hM₀ => ?_⟩
  obtain ⟨κF, hF⟩ := hF M₀ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM₀)
  obtain ⟨κA, hA⟩ := hA M₀ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM₀)
  refine ⟨max κF κA, fun κ hκ Tw hN S M hW h1 h2 => ?_⟩
  obtain ⟨KF, hF⟩ := hF κ (le_trans (le_max_left _ _) hκ) Tw hN S M hW h1 h2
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

theorem restricted_sumOverSlices (hP : PerSlice3) : Core3 := by
  intro htree hnp htr hsl ha hb hc k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨η, hη, CP, hP⟩ := hP htree hnp htr hsl ha hb hc k k' L K hS T gc hB g R
  refine ⟨η, hη, CP + (R : ℝ) ^ 2, fun n O hn => ?_⟩
  obtain ⟨OP, M1P, hP⟩ := hP n O hn
  obtain ⟨OS, M1S, hSl⟩ := hsl k g n hB
  set p := max OS 0 with hpdef
  set OPp := max OP 0 with hOPpdef
  set Op := max O 0 with hOpdef
  refine ⟨OPp + Op * p + R * p + R * OPp, max (max M1P M1S) (2 * (p + OPp + 1)), fun M₀ hM₀ => ?_⟩
  obtain ⟨κP, hP⟩ := hP M₀ ((le_max_left _ _).trans ((le_max_left _ _).trans hM₀))
  obtain ⟨κS, hSl⟩ := hSl M₀ ((le_max_right _ _).trans ((le_max_left _ _).trans hM₀))
  refine ⟨max κP κS, fun κ hκ Tw hN S M hW h1 h2 => ?_⟩
  obtain ⟨KP, hP⟩ := hP κ ((le_max_left _ _).trans hκ) Tw hN S M hW h1 h2
  have hM2' : 2 * (max OS 0 + max OP 0 + 1) ≤ M := by linarith [le_max_right (max M1P M1S) (2 * (max OS 0 + max OP 0 + 1))]
  obtain ⟨CS, hSl⟩ := hSl κ ((le_max_right _ _).trans hκ) Tw.l S.Φa S.arch M h1 h2 0
    (by have := le_max_right OS 0; have := le_max_right OP 0; push_cast; linarith)
  obtain ⟨Cs, hCs⟩ := S.size
  set Cy := max Cs 1 with hCydef
  have hCy : 1 ≤ Cy := le_max_right _ _
  have hM2 : 2 * (p + OPp + 1) ≤ M := by linarith [le_max_right (max M1P M1S) (2 * (p + OPp + 1))]
  have hp0 : 0 ≤ p := le_max_right _ _
  have hOPp0 : 0 ≤ OPp := le_max_right _ _
  have hM : 0 ≤ M := by linarith
  set a := M / 2 - OPp with hadef
  refine ⟨(2 * max KP 0 * max CS 0 * 2 ^ p * Cy ^ a * Cy ^ OPp * Cy ^ p), fun i r hr Sg ν d hdat => ?_⟩
  have hrR : r ≤ R := (Finset.mem_Icc.mp hr).2
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrn : r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hr1, hrR.trans hn⟩
  obtain ⟨Lv, hLv, hSize⟩ := hCs i 0 (fun q hq => by rw [Finsupp.support_zero] at hq; exact absurd hq (Finset.notMem_empty q))
  rw [len_zero_eq, mul_one] at hLv hSize
  simp only [mul_one] at hSize
  set Tv := Tw.T i.1 with hTvdef
  set e : ℝ := (r * (2 * n + 1 - r) : ℝ) with hedef
  have hT : 1 ≤ Tv := T_one_le Tw i.1
  have hT0 : 0 < Tv := by linarith
  have hy : ∀ r' : ℕ, Cs * Tv ^ (-(r' * (2 * n + 1 - r') : ℝ)) ≤ Cy * Tv ^ (-(r' * (2 * n + 1 - r') : ℝ)) :=
    fun r' => mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _)
  have hSize' : Size g (S.Φf i 0) (max (Cs * Tw.X i.1 ^ O) 1) Lv
      (fun r' => Cy * Tv ^ (-(r' * (2 * n + 1 - r') : ℝ))) :=
    { pos := hSize.pos
      sup := fun s hs => (hSize.sup s hs).trans (le_max_left _ _)
      lev := hSize.lev
      supp := hSize.supp
      minor := fun s hs hne r' h h1 h2 h3 T' hT1 hT2 => (hSize.minor s hs hne r' h h1 h2 h3 T' hT1 hT2).trans (hy r') }
  have hinv : ∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → S.Φf i 0 s = S.Φf i 0 s' := by
    obtain ⟨f, -, -, hpure⟩ := S.pure i 0 (fun q hq => by rw [Finsupp.support_zero] at hq; exact absurd hq (Finset.notMem_empty q))
    unfold ArtinGalois.SliceCentralCharacter.Pure at hpure
    obtain ⟨Φs, Φi, hprod, -⟩ := hpure
    intro s s' hs hs' hcpt
    exact (hprod s hs).trans (by simp only [hcpt]; exact (hprod s' hs').symm)
  obtain ⟨hsupp, hcount, -⟩ := hSl (S.Φf i 0) _ Lv _ (le_max_right _ _) hinv hSize' r hrn
  have hn1 : (r : ℝ) ≤ n := by exact_mod_cast hrR.trans hn
  have he0 : 0 ≤ e := by rw [hedef]; exact mul_nonneg (by positivity) (by linarith)
  have hCy0 : 0 < Cy := by linarith
  set q0 := (Cy * Tv ^ (-e))⁻¹ with hyp470
  have hTe : 0 < Tv ^ (-e) := Real.rpow_pos_of_pos hT0 _
  have hqZeroPos : 0 < q0 := by rw [hyp470]; positivity
  have hCyq0 : 1 ≤ Cy * q0 := by
    have h1 : Cy * q0 = (Tv ^ (-e))⁻¹ := by
      rw [hyp470, mul_inv, ← mul_assoc, mul_inv_cancel₀ hCy0.ne', one_mul]
    rw [h1]
    exact one_le_inv₀ hTe |>.mpr (Real.rpow_le_one_of_one_le_of_nonpos hT (neg_nonpos.mpr he0))
  have hsupp' : ∀ t : ValuationSlice k, slice g _ r (S.Φ i 0) M t ≠ 0 → q0 ≤ t.Q := fun t ht => (hsupp t ht).1
  set Z : Set (ValuationSlice k) := {t | slice g _ r (S.Φ i 0) M t ≠ 0} with hZdef
  set Kc := max KP 0 * Tv ^ (CP * M) * Tw.X i.1 ^ OP * Cy ^ OPp * Tv ^ (-e * (M / 2)) with hKcdef
  have hX1 : 1 ≤ Tw.X i.1 := X_one_le Tw i.1
  have hKc : 0 ≤ Kc := by
    have := Real.rpow_nonneg hT0.le (CP * M)
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ Tw.X i.1 by linarith) OP
    have := Real.rpow_nonneg hCy0.le OPp
    have := Real.rpow_nonneg hT0.le (-e * (M / 2))
    have := le_max_right KP 0
    positivity
  let b' : ValuationSlice k → ℝ≥0∞ := fun t => if t ∈ Z then ENNReal.ofReal (t.Q ^ (-a)) else 0
  have step : ∀ t, ∫⁻ x, SpectralDataWeight T (Sg t) r (η * M) x * ‖d t x‖₊ ∂ν t ≤ ENNReal.ofReal Kc * b' t := by
    intro t
    have hPt := hP i r hr t (Sg t) (ν t) (d t) (hdat t).1 (hdat t).2.1 (hdat t).2.2
    by_cases ht : t ∈ Z
    · simp only [b', ht, if_true]
      rw [← ENNReal.ofReal_mul hKc]
      refine hPt.2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hQ := hsupp' t ht
      have hQ0 : 0 < t.Q := lt_of_lt_of_le hqZeroPos hQ
      have hCyQ : 1 ≤ Cy * t.Q := hCyq0.trans (mul_le_mul_of_nonneg_left hQ hCy0.le)
      exact slice_alg KP _ _ t.Q OP OPp Cy M _ a (Real.rpow_nonneg hT0.le _)
        (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hT0.le _) hQ0 hCyQ hCy (le_max_left _ _) hOPp0 hadef
    · have h0 : slice g _ r (S.Φ i 0) M t = 0 := by
        by_contra hne; exact ht hne
      simp only [b', ht, if_false, mul_zero]
      rw [hPt.1 h0]
  have hpa : p + 1 ≤ a := by rw [hadef]; linarith
  have hLv1 : (1 : ℝ) ≤ Lv := Nat.one_le_cast.mpr hSize.pos
  set A := max CS 0 * (Lv : ℝ) ^ p with hAdef
  have hA0 : 0 ≤ A := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)
  have hcnt : ∀ x ≥ (1 : ℝ), {t | t ∈ Z ∧ t.Q ≤ x}.Finite ∧ ({t | t ∈ Z ∧ t.Q ≤ x}.ncard : ℝ) ≤ A * x ^ p := by
    intro x hx
    obtain ⟨hfin, hc⟩ := hcount x hx
    refine ⟨hfin, hc.trans ?_⟩
    have hLx : 1 ≤ (Lv : ℝ) * x := by nlinarith
    have h1 : ((Lv : ℝ) * x) ^ OS ≤ ((Lv : ℝ) * x) ^ p := Real.rpow_le_rpow_of_exponent_le hLx (le_max_left _ _)
    have h2 : 0 ≤ ((Lv : ℝ) * x) ^ OS := Real.rpow_nonneg (by linarith) _
    calc CS * ((Lv : ℝ) * x) ^ OS ≤ max CS 0 * ((Lv : ℝ) * x) ^ OS := mul_le_mul_of_nonneg_right (le_max_left _ _) h2
      _ ≤ max CS 0 * ((Lv : ℝ) * x) ^ p := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ = A * x ^ p := by rw [hAdef, Real.mul_rpow (by linarith) (by linarith)]; ring
  have hdy := dyadic (fun t : ValuationSlice k => t.Q) Z b' q0 a p A hqZeroPos hA0 hp0 hpa hsupp'
    (fun t ht => by simp [b', ht]) (fun t ht => by simp [b', ht]) hcnt
  have hX : Tw.X i.1 = Tv ^ (2 * (n : ℝ) + 1) := by
    rw [hTvdef, show Tw.X i.1 = Tw.T i.1 ^ Tw.N from rfl, hN, ← Real.rpow_natCast]; push_cast; ring_nf
  have hLvX : (Lv : ℝ) ≤ Cy * Tw.X i.1 ^ Op := by
    have hX1' := X_one_le Tw i.1
    calc (Lv : ℝ) ≤ Cs * Tw.X i.1 ^ O := hLv
      _ ≤ Cy * Tw.X i.1 ^ O := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ Cy * Tw.X i.1 ^ Op :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1' (le_max_left _ _)) (by linarith)
  have hfin := final_alg Tv (Tw.X i.1) (2 * (n : ℝ) + 1) KP CS Cy Lv Op OP OPp p r R M CP e a q0 hT hX (by positivity)
    hCy (Nat.cast_nonneg _) hLvX (le_max_right _ _) (le_max_left _ _) hOPp0 hp0 (Nat.cast_nonneg _)
    (by exact_mod_cast hrR) hM hedef (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hadef hyp470
  calc ∑' t, ∫⁻ x, SpectralDataWeight T (Sg t) r (η * M) x * ‖d t x‖₊ ∂ν t ≤ ∑' t, ENNReal.ofReal Kc * b' t := ENNReal.tsum_le_tsum step
    _ = ENNReal.ofReal Kc * ∑' t, b' t := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal Kc * ENNReal.ofReal (2 * (A * 2 ^ p * max 1 q0 ^ p * q0 ^ (-a))) := by gcongr
    _ = ENNReal.ofReal (Kc * (2 * (A * 2 ^ p * max 1 q0 ^ p * q0 ^ (-a)))) := (ENNReal.ofReal_mul hKc).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hKcdef, hAdef]
      exact hfin

theorem standardLocalDatumVariationBound_of_core (hT : Trans) (hC : Core3) : ∀ (_ : Tree) (_ : ArtinGalois.BaseChangeIntermediate.NearPar) (_ : TrMeas) (_ : SliceN') (_ : SMa')
    (_ : SMb') (_ : SMc'), ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardLocalDatumBound := by
  intro htree hnp htr hsl ha hb hc
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L9.StandardLocalDatumBound ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨η, hη, C, h⟩ := hC htree hnp htr hsl ha hb hc k k' L K hS T gc hB g R
  refine ⟨η, hη, C, fun n O hn => ?_⟩
  obtain ⟨O', M₁, h⟩ := h n O hn
  refine ⟨O', M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₀, h⟩ := h M₀ hM₀
  refine ⟨κ₀, fun κ hκ Tw hN S M hW h1 h2 => ?_⟩
  obtain ⟨K₁, h⟩ := h κ hκ Tw hN S M hW h1 h2
  refine ⟨K₁, fun i r hr Λ hΛ => ?_⟩
  obtain ⟨Sg, ν, d, hdat, -, hsum⟩ := hΛ
  exact (hT k k' L K hS T r (η * M) Λ Sg ν d hsum).trans (h i r hr Sg ν d hdat)

end ArtinGaloisProofs.a12_l4n
