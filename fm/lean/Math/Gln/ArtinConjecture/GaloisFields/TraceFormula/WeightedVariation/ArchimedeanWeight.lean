import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.FiniteWeight
import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.ArchimedeanInequalities
import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.RepeatedCapelliWords
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4

theorem one_le_isobaric_archConductor {k : Fld} [NumberField k] [IsCMField k] (S : RamanujanSelberg.RealIsobaricSum k) : 1 ≤ isobaricArchimedeanConductor S :=
  one_le_prod_real _ _ fun i => one_le_prod_real _ _ fun τ => one_le_mprod _

set_option maxHeartbeats 800000 in
theorem archimedeanWeight_of_capelli (hCap : ArchCap) (hPoly : ArchPoly) : ArchW := by
  intro htree hnp htr hsl ha hb hc k _ _ k' L K _ _ hSt T gc hB g R
  have hCr : ∀ r : ℕ, 0 < r → _ := fun r hr => hCap htree ha hc k r (g.Z r) hr
  choose! jc dc Cc hCC using hCr
  have hCl' : ∀ r : ℕ, 0 < r → ∀ l : List (InfinitePlace k × Bool × ℂ), _ := fun r hr l => hCC r hr l
  choose! Cl hCl using hCl'
  have hPr : ∀ r : ℕ, _ := fun r => hPoly htree k r
  choose Kx Cp ls hP1 hP2 using hPr
  set Kmax : ℕ := ∑ r ∈ Finset.range (R + 1), Kx r with hKmax
  set Dm : ℕ := ∑ r ∈ Finset.range (R + 1), dc r * ((ls r).map List.length).sum with hDm
  set Jc : ℕ := ∑ r ∈ Finset.range (R + 1), jc r with hJc
  set Cam : ℝ := ∑ r ∈ Finset.range (R + 1), max (Cc r) 0 with hCamdef
  have hCam0 : 0 ≤ Cam := Finset.sum_nonneg fun r _ => le_max_right _ _
  set η : ℝ := 1 / (2 * ((Dm : ℝ) * Kmax + 1)) with hηdef
  have hDK : 0 ≤ (Dm : ℝ) * Kmax := by positivity
  have hη : 0 < η := by rw [hηdef]; positivity
  have hηs : (Dm : ℝ) * Kmax * η ≤ 1 / 2 := by
    rw [hηdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨η, hη, 0, fun n O hn => ?_⟩
  obtain ⟨OS, M1S, hSl⟩ := hsl k g n hB
  set OSp := max OS 0 with hOSpdef
  set Op := max O 0 with hOpdef
  have hOSp0 : 0 ≤ OSp := le_max_right _ _
  have hOp0 : 0 ≤ Op := le_max_right _ _
  refine ⟨Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1), max M1S (2 * ((Jc : ℝ) + 2 * Dm)), fun M₀ hM₀ => ?_⟩
  obtain ⟨κS, hSl⟩ := hSl M₀ ((le_max_left _ _).trans hM₀)
  refine ⟨κS, fun κ hκ Tw hN S M h1 h2 => ?_⟩
  have hMb : 2 * ((Jc : ℝ) + 2 * Dm) < M := lt_of_le_of_lt ((le_max_right _ _).trans hM₀) h1
  have hM : 0 ≤ M := by
    have : (0 : ℝ) ≤ 2 * ((Jc : ℝ) + 2 * Dm) := by positivity
    linarith
  set Nn : ℕ := ⌈(Kmax : ℝ) * (η * M)⌉₊ with hNn
  have hNnlt : (Nn : ℝ) < Kmax * (η * M) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNnge : (Kmax : ℝ) * (η * M) ≤ Nn := Nat.le_ceil _
  set Jt : ℕ := Jc + Dm * (Nn + 1) with hJt
  have hJtM : (Jt : ℝ) ≤ M := by
    rw [hJt]
    push_cast
    have h3 := mul_le_mul_of_nonneg_right hηs hM
    have h4 : (Dm : ℝ) * ((Nn : ℝ) + 1) ≤ Dm * (Kmax * (η * M) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h5 : (Dm : ℝ) * (Kmax * (η * M) + 2) = Dm * Kmax * η * M + 2 * Dm := by ring
    linarith
  obtain ⟨CS, hSl⟩ := hSl κ hκ Tw.l S.Φa S.arch M h1 h2 Jt hJtM
  obtain ⟨Cs, hCs⟩ := S.size
  set Cy := max Cs 1 with hCydef
  have hCy : 1 ≤ Cy := le_max_right _ _
  have hCy0 : 0 < Cy := by linarith
  set U0 : ℝ := max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1)) * Cy ^ (M / 2) with hU0
  have hU00 : 0 ≤ U0 := by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ max CS 1 by linarith [le_max_right CS 1]) (Cam + 1)
    have := Real.rpow_nonneg hCy0.le (1 + OSp * (Cam + 1))
    have := Real.rpow_nonneg hCy0.le (M / 2)
    positivity
  set Ar : ℕ → ℝ := fun r => max (Cp r) 1 ^ (η * M + 1) * max (Cp r) 1 ^ (Nn + 1) * ((ls r).length : ℝ) ^ Nn
    with hArdef
  set Clm : ℕ → ℝ := fun r => ∑ j : Fin (ls r).length, max (Cl r (rep (ls r)[j] (Nn + 1))) 0 with hClmdef
  have hAr0 : ∀ r, 0 ≤ Ar r := fun r => by
    have h0 : (0 : ℝ) ≤ max (Cp r) 1 := by linarith [le_max_right (Cp r) 1]
    have := Real.rpow_nonneg h0 (η * M + 1)
    have := pow_nonneg h0 (Nn + 1)
    have := pow_nonneg (Nat.cast_nonneg (α := ℝ) (ls r).length) Nn
    simp only [hArdef]
    positivity
  have hClm0 : ∀ r, 0 ≤ Clm r := fun r => Finset.sum_nonneg fun j _ => le_max_right _ _
  refine ⟨∑ r ∈ Finset.range (R + 1), Ar r * Clm r * U0, fun i r hr t Sg ν d hU hH hSM => ?_⟩
  have hrR : r ≤ R := (Finset.mem_Icc.mp hr).2
  have hr0 : 0 < r := (Finset.mem_Icc.mp hr).1
  have hrn : r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hr0, hrR.trans hn⟩
  obtain ⟨Lv, hLv, hSize⟩ := hCs i 0 (fun q hq => by rw [Finsupp.support_zero] at hq; exact absurd hq (Finset.notMem_empty q))
  rw [len_zero_eq, mul_one] at hLv hSize
  simp only [mul_one] at hSize
  set Tv := Tw.T i.1 with hTvdef
  set e : ℝ := (r * (2 * n + 1 - r) : ℝ) with hedef
  have hT : 1 ≤ Tv := T_one_le Tw i.1
  have hT0 : 0 < Tv := by linarith
  have hX1 : 1 ≤ Tw.X i.1 := X_one_le Tw i.1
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
  obtain ⟨hsupp, -, -⟩ := hSl (S.Φf i 0) _ Lv _ (le_max_right _ _) hinv hSize' r hrn
  have hmd : Measurable d := hSM.2.1
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = Tw.X i.1 ^ (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1)) *
      max 1 t.Q ^ (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1)) * t.Q ^ (-(M / 2)) * Tv ^ (-e * (M / 2)) := ⟨_, rfl⟩
  have hQ0 : 0 < t.Q := Q_pos t
  have hV0 : 0 ≤ V := by
    rw [hV]
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ Tw.X i.1 by linarith) (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1))
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ max 1 t.Q by linarith [le_max_left 1 t.Q])
      (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1))
    have := Real.rpow_nonneg hQ0.le (-(M / 2))
    have := Real.rpow_nonneg hT0.le (-e * (M / 2))
    positivity
  have hCcr : Cc r ≤ Cam :=
    (le_max_left _ _).trans (single_le_sum_range (fun r => max (Cc r) 0) (fun _ => le_max_right _ _) hrR)
  have hdat : ∃ (Lw : ℕ) (Bw : ℝ), 0 < Lw ∧ Lev Lw ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) ∧ 0 ≤ Bw ∧
      (g.Z r).Sob Jt Bw ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) ∧
      ∀ c : ℝ, c * (Lw : ℝ) ^ Cc r * Bw ≤ max c 0 * (U0 * V) := by
    by_cases h0 : slice g _ r (S.Φ i 0) M t = 0
    · refine ⟨1, 0, one_pos, ?_, le_rfl, ?_, fun c => ?_⟩
      · rw [h0, P_zero]
        exact fun _ _ _ _ => rfl
      · rw [h0, P_zero]
        intro l hl
        rw [der_zero]
        refine ⟨continuous_const, by simp, fun _ a g' => ?_⟩
        simpa using differentiableAt_const (c := (0 : ℂ)) (x := (0 : ℝ))
      · rw [mul_zero]
        exact mul_nonneg (le_max_right _ _) (mul_nonneg hU00 hV0)
    · obtain ⟨hq, L', Sg', hL'0, hL'b, -, -, hLev', hSob⟩ := hsupp t h0
      have hΦ : S.Φ i 0 = S.Φa * S.Φf i 0 := rfl
      rw [← hΦ] at hLev' hSob
      have hLv1 : (1 : ℝ) ≤ Lv := Nat.one_le_cast.mpr hSize.pos
      have hm1 : (1 : ℝ) ≤ max 1 t.Q := le_max_left _ _
      have hL'1 : (1 : ℝ) ≤ L' := Nat.one_le_cast.mpr hL'0
      have hCS : 0 < CS := by
        by_contra hcs
        push Not at hcs
        have : CS * ((Lv : ℝ) * max 1 t.Q) ^ OS ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hcs (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) _)
        linarith
      have hXO : 1 ≤ Tw.X i.1 ^ Op := Real.one_le_rpow hX1 hOp0
      have hBsz0 : (0 : ℝ) ≤ max (Cs * Tw.X i.1 ^ O) 1 := le_trans zero_le_one (le_max_right _ _)
      have hCX : Cs * Tw.X i.1 ^ O ≤ Cy * Tw.X i.1 ^ Op :=
        calc Cs * Tw.X i.1 ^ O ≤ Cy * Tw.X i.1 ^ O :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ Cy * Tw.X i.1 ^ Op :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)) (by linarith)
      have hLvX : (Lv : ℝ) ≤ Cy * Tw.X i.1 ^ Op := hLv.trans hCX
      have hBsz : max (Cs * Tw.X i.1 ^ O) 1 ≤ Cy * Tw.X i.1 ^ Op :=
        max_le hCX (one_le_mul_of_one_le_of_one_le hCy hXO)
      have hB0 : 0 ≤ CS * max (Cs * Tw.X i.1 ^ O) 1 * ((Lv : ℝ) * max 1 t.Q) ^ OS * t.Q ^ (-M) := by
        have := Real.rpow_nonneg (show (0 : ℝ) ≤ Lv * max 1 t.Q from mul_nonneg (Nat.cast_nonneg _) (by linarith)) OS
        have := Real.rpow_nonneg hQ0.le (-M)
        positivity
      have hqe : Tv ^ e / Cy ≤ t.Q := by
        have h := hq
        rw [Real.rpow_neg hT0.le, mul_inv, inv_inv] at h
        rwa [div_eq_inv_mul]
      refine ⟨L', CS * max (Cs * Tw.X i.1 ^ O) 1 * ((Lv : ℝ) * max 1 t.Q) ^ OS * t.Q ^ (-M), hL'0, hLev', hB0,
        hSob, fun c => ?_⟩
      have ha := alg_arch c (Tw.X i.1) t.Q Lv (max (Cs * Tw.X i.1 ^ O) 1) L' CS (Cc r) Cam OS OSp Op Cy M Tv e
        hX1 hQ0 hLv1 hLvX hBsz0 hBsz hCy hOp0 hL'1 hL'b hCcr hCam0 (le_max_left _ _) hOSp0 hT hqe hM
      refine ha.trans (le_of_eq ?_)
      rw [hV, hU0]
      ring
  obtain ⟨Lw, Bw, hLw0, hLev, hBw0, hSob, hbound⟩ := hdat
  have hjr : ∀ j : Fin (ls r).length, jc r + dc r * (rep (ls r)[j] (Nn + 1)).length ≤ Jt := by
    intro j
    rw [rep_length, hJt]
    have h1 : jc r ≤ Jc := Finset.single_le_sum (f := jc) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hrR))
    have h2 : dc r * ((ls r).map List.length).sum ≤ Dm :=
      Finset.single_le_sum (f := fun r => dc r * ((ls r).map List.length).sum) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hrR))
    have h3 : (ls r)[j].length ≤ ((ls r).map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem _))
    have h4 : dc r * ((Nn + 1) * (ls r)[j].length) ≤ Dm * (Nn + 1) :=
      calc dc r * ((Nn + 1) * (ls r)[j].length) = (dc r * (ls r)[j].length) * (Nn + 1) := by ring
        _ ≤ (dc r * ((ls r).map List.length).sum) * (Nn + 1) := by gcongr
        _ ≤ Dm * (Nn + 1) := by gcongr
    omega
  have hF : ∀ j : Fin (ls r).length, ∃ f : ArtinGalois.Pair.Dat k → ℝ≥0∞, Measurable f ∧
      (∀ᵐ x ∂ν, d x ≠ 0 → ∀ S, IsDatumOfIsobaricSum Sg r S x → ENNReal.ofReal ‖capelliEigenvalueProduct S (rep (ls r)[j] (Nn + 1))‖ ≤ f x) ∧
      ∫⁻ x, f x * ‖d x‖₊ ∂ν ≤ ENNReal.ofReal (Cl r (rep (ls r)[j] (Nn + 1)) * (Lw : ℝ) ^ Cc r * Bw) :=
    fun j => hCl r hr0 _ Sg _ Lw Bw ν d hU hH hLw0 hLev hBw0 (sobolev_mono_order _ (hjr j) hSob) hSM
  choose fi hfm hfae hfint using hF
  have hKN : (Kx r : ℝ) * (η * M) ≤ (Nn : ℝ) + 1 := by
    have hk : (Kx r : ℝ) ≤ Kmax := by
      exact_mod_cast Finset.single_le_sum (f := Kx) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hrR))
    have := mul_le_mul_of_nonneg_right hk (mul_nonneg hη.le hM)
    linarith
  have hpt : ∀ᵐ x ∂ν, d x ≠ 0 → ∃ v : Fin (ls r).length → ℝ, (∀ j, 0 ≤ v j) ∧
      WXw T Sg r (fun c u => CcI c.2.1 u ^ (η * M)) x ≤ ENNReal.ofReal (Ar r * ∑ j, v j) ∧
      ∀ j, ENNReal.ofReal (v j) ≤ fi j x := by
    filter_upwards [hSM.2.2.2.1, ae_all_iff.mpr hfae] with x hx hxf
    intro hdx
    obtain ⟨S', hS'⟩ := hx
    refine ⟨fun j => ‖capelliEigenvalueProduct S' (rep (ls r)[j] (Nn + 1))‖, fun j => norm_nonneg _, ?_, fun j => hxf j hdx S' hS'⟩
    refine (hP1 r k' L K hSt T Sg x S' (η * M) hS' (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle := hP2 r S' hS'.2.1
    rw [← Fin.sum_univ_fun_getElem] at hle
    have hpa := pt_alg (Cp r) (isobaricArchimedeanConductor S') (η * M) ((Kx r : ℝ) * (η * M)) Nn
      (fun j => ‖capelliEigenvalueProduct S' (ls r)[j]‖) (fun j => norm_nonneg _) (one_le_isobaric_archConductor S') (by positivity)
      (by positivity) hKN hle
    refine hpa.trans (le_of_eq ?_)
    simp only [hArdef]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [capelliWord_replicate, norm_pow]
  obtain ⟨f, hfm', hae, hint⟩ := comb ν d hmd _ (Ar r) (hAr0 r) fi hfm _ hfint hpt
  refine ⟨f, hfm', hae, hint.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hterm : ∀ j : Fin (ls r).length, max (Cl r (rep (ls r)[j] (Nn + 1)) * (Lw : ℝ) ^ Cc r * Bw) 0 ≤
      max (Cl r (rep (ls r)[j] (Nn + 1))) 0 * (U0 * V) :=
    fun j => max_le (hbound _) (mul_nonneg (le_max_right _ _) (mul_nonneg hU00 hV0))
  have hsum : ∑ j : Fin (ls r).length, max (Cl r (rep (ls r)[j] (Nn + 1)) * (Lw : ℝ) ^ Cc r * Bw) 0 ≤ Clm r * (U0 * V) := by
    simp only [hClmdef]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hterm j
  have hsingle : Ar r * Clm r * U0 ≤ ∑ r' ∈ Finset.range (R + 1), Ar r' * Clm r' * U0 :=
    Finset.single_le_sum (f := fun r' => Ar r' * Clm r' * U0)
      (fun r' _ => mul_nonneg (mul_nonneg (hAr0 r') (hClm0 r')) hU00) (Finset.mem_range.mpr (Nat.lt_succ_of_le hrR))
  rw [zero_mul, Real.rpow_zero, mul_one]
  calc Ar r * ∑ j : Fin (ls r).length, max (Cl r (rep (ls r)[j] (Nn + 1)) * (Lw : ℝ) ^ Cc r * Bw) 0
      ≤ Ar r * (Clm r * (U0 * V)) := mul_le_mul_of_nonneg_left hsum (hAr0 r)
    _ = (Ar r * Clm r * U0) * V := by ring
    _ ≤ (∑ r' ∈ Finset.range (R + 1), Ar r' * Clm r' * U0) * V := mul_le_mul_of_nonneg_right hsingle hV0
    _ = _ := by rw [hV]; ring

end ArtinGaloisProofs.a12_l4n
