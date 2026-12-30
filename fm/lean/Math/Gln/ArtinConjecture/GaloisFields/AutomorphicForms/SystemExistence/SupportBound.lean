import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.Size
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix IsDedekindDomain Filter WithZeroMulInt
open scoped Classical NNReal
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k]

theorem norm_le_one_iff' (w : RamanujanSelberg.Pl k) (x : w.adicCompletion k) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 :=
  Valued.toNormedField.norm_le_one_iff

theorem norm_mem_le (w : RamanujanSelberg.Pl k) (r : 𝓞 k) (hr : r ∈ w.asIdeal) :
    ‖(((r : k)) : w.adicCompletion k)‖ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹ := by
  by_cases h0 : r = 0
  · subst h0
    have h1 : ((0 : 𝓞 k) : k) = 0 := rfl
    have h2 : (((0 : k)) : w.adicCompletion k) = 0 := map_zero (algebraMap k (w.adicCompletion k))
    rw [h1, h2, norm_zero]; positivity
  have e : Valued.v (((r : k)) : w.adicCompletion k) = w.intValuation r := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]
  have hlt : w.intValuation r < 1 := (HeightOneSpectrum.intValuation_lt_one_iff_mem w r).mpr hr
  have hne : w.intValuation r ≠ 0 := by
    exact HeightOneSpectrum.intValuation_ne_zero w r h0
  rw [NumberField.FinitePlace.norm_def]
  erw [e]
  rw [toNNReal_neg_apply _ hne]
  have hm : (WithZero.unzero hne).toAdd ≤ -1 := by
    have h1 : ((WithZero.unzero hne : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) < 1 := by
      rw [WithZero.coe_unzero]; exact hlt
    have h2 : (WithZero.unzero hne : Multiplicative ℤ) < 1 := by exact_mod_cast h1
    have h3 : (WithZero.unzero hne).toAdd < 0 := by
      rw [← toAdd_one]; exact Multiplicative.toAdd_lt.mpr h2
    omega
  have he : (1 : ℝ≥0) ≤ (Ideal.absNorm w.asIdeal : ℝ≥0) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  have := zpow_le_zpow_right₀ he hm
  rw [_root_.zpow_neg_one] at this
  have hc : ((Ideal.absNorm w.asIdeal : ℝ≥0) ^ (WithZero.unzero hne).toAdd : ℝ) ≤
      (((Ideal.absNorm w.asIdeal : ℝ≥0))⁻¹ : ℝ≥0) := by exact_mod_cast this
  simpa using hc

theorem norm_residueCard_pow_le (v : (places k).V) (w : RamanujanSelberg.Pl k) (hw : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v) (A : ℕ) :
    ‖((((places k).q v ^ A : ℕ)) : w.adicCompletion k)‖ ≤ (((places k).q v : ℕ) : ℝ) ^ (-(A : ℝ)) := by
  have hmem : (((places k).q v : ℕ) : 𝓞 k) ∈ w.asIdeal := by
    rcases mem_above.mp hw with e | e
    · rw [e]; exact q_mem v
    · rw [e]; exact q_mem_conj v
  have hN : Ideal.absNorm w.asIdeal = (places k).q v := by
    rcases mem_above.mp hw with e | e
    · rw [e]; rfl
    · rw [e, ArtinGaloisProofs.g1true.absNorm_conjOf]; rfl
  have h1 : ‖(((places k).q v : ℕ) : w.adicCompletion k)‖ ≤ (((places k).q v : ℕ) : ℝ)⁻¹ := by
    have := norm_mem_le w _ hmem
    rw [hN] at this
    have e2 : ((((((places k).q v : ℕ) : 𝓞 k)) : k) : w.adicCompletion k) = (((places k).q v : ℕ) : w.adicCompletion k) := by
      push_cast
      exact map_natCast (algebraMap k (w.adicCompletion k)) _
    rw [e2] at this
    exact this
  rw [Nat.cast_pow, norm_pow, Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 A

variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem mem_Sd_rep {Tw : Tower2 k} {v : (places k).V} {w : RamanujanSelberg.Pl k} (hw : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v) (hwS : w ∈ Tw.Sd) :
    v.1 ∈ Tw.Sd := by
  rcases mem_above.mp hw with e | e
  · rw [← e]; exact hwS
  · have : conjOf w ∈ Tw.Sd := by
      rw [ArtinGaloisProofs.g1true.conjOf_eq]; exact (Tw.splitD w hwS).2 _ (ArtinGaloisProofs.g1true.isConjugatePlace_cv w)
    rw [e, ArtinGaloisProofs.g1true.conjOf_conjOf] at this; exact this

theorem above_Sd {Tw : Tower2 k} {v : (places k).V} {w : RamanujanSelberg.Pl k} (hw : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v) (hv : v.1 ∈ Tw.Sd) :
    w ∈ Tw.Sd := by
  rcases mem_above.mp hw with e | e
  · rw [e]; exact hv
  · rw [e, ArtinGaloisProofs.g1true.conjOf_eq]; exact (Tw.splitD v.1 hv).2 _ (ArtinGaloisProofs.g1true.isConjugatePlace_cv v.1)

theorem residueCard_eq_of_mem_above {v : (places k).V} {w : RamanujanSelberg.Pl k} (hw : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v) :
    RamanujanSelberg.q w = (((places k).q v : ℕ) : ℝ) := by
  unfold RamanujanSelberg.q
  rcases mem_above.mp hw with e | e
  · rw [e]; rfl
  · rw [e, ArtinGaloisProofs.g1true.absNorm_conjOf]; rfl

theorem nat_le_of_pow_le {q a : ℕ} {C : ℝ} (hq : 2 ≤ q) (h : (q : ℝ) ^ a ≤ max C 1) : (a : ℝ) ≤ max C 1 := by
  have h1 : (a : ℝ) < (q : ℝ) ^ a := by
    have : a < q ^ a := Nat.lt_pow_self (by omega)
    exact_mod_cast this
  linarith

theorem norm_entry_le_of_support {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {O₁ O₂ : ℕ}
    {Lf : LocFam Tw n g} (hok : IsGoodLocalFamily T Tw n gc g O₁ O₂ Lf) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ i s, g.InAdelicSymmetricSpace s → Lf.Φf i 0 s ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
      ∀ (w : RamanujanSelberg.Pl k) (a b : Fin (2 * n + 1)), ‖(L₀ : w.adicCompletion k) * (z.val * s.val a b).2 w‖ ≤
        if w ∈ Tw.Sd then RamanujanSelberg.q w ^ ((i.1 : ℝ) * ((b.val : ℝ) - a.val)) else 1 := by
  obtain ⟨CS, hbS⟩ := hok.1.bd
  obtain ⟨Csh, hsh⟩ := hok.1.shape
  obtain ⟨CO, R, t, -, -, -, -, -, -, hm⟩ := hok.2.main
  have h0 : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
  let SS : Finset (places k).V := ((W0 T Tw n gc).S : Finset (places k).V) ∪ R
  let A : ℕ := ⌈max (max CS CO) 1⌉₊ + ⌈Csh⌉₊
  let L₀ : ℕ := ∏ v ∈ SS, (places k).q v ^ A
  have hL₀dvd : ∀ v ∈ SS, (places k).q v ^ A ∣ L₀ := fun v hv => Finset.dvd_prod_of_mem _ hv
  refine ⟨L₀, Finset.prod_pos (fun v _ => pow_pos (q_ge_one v) _), fun i s hs hne => ?_⟩
  have hsup := loc_support hok i 0 h0 s hs
  have hne' : ∀ v, Lf.loc i 0 v s ≠ 0 := by
    unfold LocFam.Φf at hne
    rw [if_pos hs] at hne
    exact finprod_ne_zero_factor _ hsup hne
  have hz : ∀ v, ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ (∀ w, w ∉ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v → z.val.2 w = 1) ∧
      ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, ∀ a b : Fin (2 * n + 1),
        ‖(L₀ : w.adicCompletion k) * (cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b‖ ≤
          if w ∈ Tw.Sd then RamanujanSelberg.q w ^ ((i.1 : ℝ) * ((b.val : ℝ) - a.val)) else 1 := by
    intro v
    by_cases hdp : IsSplitPlaceOfS T Tw n gc v ∧ v.1 ∈ Tw.Sd
    · obtain ⟨z, hz1, hz2, -, hz4⟩ := hsh i v hdp.1 hdp.2 s hs (hne' v)
      refine ⟨z, hz1, hz2, fun w hw a b => ?_⟩
      rw [if_pos (above_Sd hw hdp.2), residueCard_eq_of_mem_above hw]
      have hvSS : v ∈ SS := Finset.mem_union_left _ hdp.1.1
      obtain ⟨m, hm'⟩ := hL₀dvd v hvSS
      have hq1 : (1 : ℝ) ≤ (((places k).q v : ℕ) : ℝ) := by exact_mod_cast q_ge_one v
      rw [norm_mul, hm', Nat.cast_mul, norm_mul]
      have hA : ‖((((places k).q v ^ A : ℕ)) : w.adicCompletion k)‖ ≤ (((places k).q v : ℕ) : ℝ) ^ (-(A : ℝ)) :=
        norm_residueCard_pow_le v w hw A
      have hmm : ‖((m : ℕ) : w.adicCompletion k)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ m
      have hx := hz4 w hw a b
      have hCA : Csh ≤ (A : ℝ) := by
        have := Nat.le_ceil Csh
        have : (⌈Csh⌉₊ : ℝ) ≤ A := by simp only [A]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈max (max CS CO) 1⌉₊]
        linarith
      calc ‖((((places k).q v ^ A : ℕ)) : w.adicCompletion k)‖ * ‖((m : ℕ) : w.adicCompletion k)‖ *
            ‖(cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b‖
          ≤ (((places k).q v : ℕ) : ℝ) ^ (-(A : ℝ)) * 1 *
              (((places k).q v : ℕ) : ℝ) ^ (Csh + (i.1 : ℝ) * ((b.val : ℝ) - a.val)) := by
            gcongr
        _ = (((places k).q v : ℕ) : ℝ) ^ (Csh - A + (i.1 : ℝ) * ((b.val : ℝ) - a.val)) := by
            rw [mul_one, ← Real.rpow_add (by linarith)]; ring_nf
        _ ≤ (((places k).q v : ℕ) : ℝ) ^ ((i.1 : ℝ) * ((b.val : ℝ) - a.val)) :=
            Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    ·
      have key : ∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), LocalFactorBounds n g (Lf.loc i 0 v) v B a y ∧ (v ∈ SS → a ≤ A) ∧ (v ∉ SS → a = 0) := by
        by_cases hI : IsSplitPlaceOfS T Tw n gc v
        · have hd : v.1 ∉ Tw.Sd := fun h => hdp ⟨hI, h⟩
          obtain ⟨B, a, y, hPB, -, hf⟩ := hbS i 0 v hI
          refine ⟨B, a, y, hPB, fun _ => ?_, fun h => absurd (Finset.mem_union_left _ hI.1) h⟩
          have ha := (hf hd).2.1
          have : (a : ℝ) ≤ A := by
            have := Nat.le_ceil (max (max CS CO) 1)
            have h2 : CS ≤ max (max CS CO) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
            simp only [A]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈Csh⌉₊]
          exact_mod_cast this
        · obtain ⟨B, a, y, hPB, -, h2, -⟩ := (hm i 0 h0 v hI).1
          rw [lenAt_eq_one (by simp)] at h2
          simp only [Nat.cast_one, one_pow, mul_one] at h2
          refine ⟨B, a, y, hPB, fun _ => ?_, fun hvS => ?_⟩
          · have hc : (if v ∈ R then CO else 1) ≤ max CO 1 := by split_ifs <;> simp
            have := nat_le_of_pow_le (q_ge_two v) (le_trans h2 hc)
            have h3 : max CO 1 ≤ max (max CS CO) 1 := max_le_max (le_max_right _ _) le_rfl
            have := Nat.le_ceil (max (max CS CO) 1)
            have : (a : ℝ) ≤ A := by simp only [A]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈Csh⌉₊]
            exact_mod_cast this
          · have hR : v ∉ R := fun h => hvS (Finset.mem_union_right _ h)
            rw [if_neg hR] at h2
            by_contra ha
            have : (2 : ℝ) ≤ (((places k).q v : ℕ) : ℝ) ^ a :=
              le_trans (by exact_mod_cast q_ge_two v) (le_self_pow₀ (by exact_mod_cast q_ge_one v) ha)
            linarith
      obtain ⟨B, a, y, hPB, haA, ha0⟩ := key
      obtain ⟨z, hz1, hz2, -, hz3⟩ := hPB.2.2.1 s hs (hne' v)
      refine ⟨z, hz1, hz2, fun w hw a' b' => ?_⟩
      have hwSd : w ∉ Tw.Sd := by
        intro hwS
        have hv1 := mem_Sd_rep hw hwS
        have hvS : v ∈ (W0 T Tw n gc).S := (Finset.mem_subtype (p := Chosen)).mpr (Finset.mem_union_left _ hv1)
        exact hdp ⟨⟨hvS, S_split T Tw n gc v hvS⟩, hv1⟩
      rw [if_neg hwSd, norm_le_one_iff']
      obtain ⟨m, hm'⟩ : ∃ m, L₀ = (places k).q v ^ a * m := by
        by_cases hvSS : v ∈ SS
        · obtain ⟨m', hm'⟩ := hL₀dvd v hvSS
          exact ⟨(places k).q v ^ (A - a) * m', by rw [hm', ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (haA hvSS)]⟩
        · exact ⟨L₀, by rw [ha0 hvSS, pow_zero, one_mul]⟩
      rw [hm', Nat.cast_mul, mul_comm ((((places k).q v ^ a : ℕ)) : w.adicCompletion k), mul_assoc, map_mul]
      exact (mul_le_mul' (val_nat_le_one w m) (hz3 w hw a' b')).trans_eq (one_mul 1)
  choose zs hz1 hz2 hz3 using hz
  have hKO := component_mem_integralGL_cofinite s
  rw [Filter.eventually_cofinite] at hKO
  let F' : Finset (places k).V := SS ∪ hKO.toFinset.image rep
  obtain ⟨hZ1, hZ2, hZ3⟩ := z_prod g F' zs (fun v _ => hz1 v) (fun v _ => hz2 v)
  refine ⟨∏ v ∈ F', zs v, hZ1, fun w a b => ?_⟩
  have hw := mem_above_rep w
  have e1 : ((∏ v ∈ F', zs v).val * s.val a b).2 w = (∏ v ∈ F', zs v).val.2 w * (s.val a b).2 w := rfl
  by_cases hv : rep w ∈ F'
  · rw [e1, hZ2 (rep w) hv w hw]
    have := hz3 (rep w) w hw a b
    rw [component_scalarGL_mul_apply] at this
    exact this
  · rw [e1, hZ3 w (fun v' hv' hw' => hv (by rw [above_unique hw hw']; exact hv')), one_mul]
    have hK : cpt w s ∈ RamanujanSelberg.KO w _ := by
      by_contra hK
      exact hv (Finset.mem_union_right _ (Finset.mem_image_of_mem rep (hKO.mem_toFinset.mpr hK)))
    have hwSd : w ∉ Tw.Sd := by
      intro hwS
      have hv1 := mem_Sd_rep hw hwS
      have hvS : rep w ∈ (W0 T Tw n gc).S :=
        (Finset.mem_subtype (p := Chosen)).mpr (Finset.mem_union_left _ hv1)
      exact hv (Finset.mem_union_left _ (Finset.mem_union_left _ hvS))
    rw [if_neg hwSd, norm_le_one_iff', map_mul]
    exact (mul_le_mul' (val_nat_le_one w L₀) (valuation_entry_le_one_of_mem_integralGL w hK a b)).trans_eq (one_mul 1)

end ArtinGaloisProofs.TestSystemExistence
