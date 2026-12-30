import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.ColumnBound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

theorem norm_natCast_le_q_zpow_neg_of_mem_pow {L : ℕ} (w : RamanujanSelberg.Pl k) (m : ℕ) (h : (L : 𝓞 k) ∈ w.asIdeal ^ m) :
    ‖(L : w.adicCompletion k)‖ ≤ (RamanujanSelberg.q w) ^ (-(m : ℤ)) := by
  rw [← levelLocalNorm, nL_eq_norm_embedding_algebraMap, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    HeightOneSpectrum.valuation_of_algebraMap]
  have h1 : w.intValuation (L : 𝓞 k) ≤ WithZero.exp (-(m : ℤ)) :=
    (HeightOneSpectrum.intValuation_le_pow_iff_mem _ _ m).mpr h
  have h2 := (WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone h1
  have h3 : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w).ne_zero
      (WithZero.exp (-(m : ℤ))) = ((Ideal.absNorm w.asIdeal : NNReal)) ^ (-(m : ℤ)) := by
    rw [WithZeroMulInt.toNNReal_neg_apply _ (WithZero.exp_ne_zero)]
    have e : WithZero.unzero (WithZero.exp_ne_zero (a := -(m : ℤ))) = Multiplicative.ofAdd (-(m : ℤ)) := rfl
    rw [e, toAdd_ofAdd]
  rw [h3] at h2
  unfold RamanujanSelberg.q
  exact_mod_cast h2

theorem natConj (g : GlobalChoices k) (hC2 : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖) (L : ℕ) (w : RamanujanSelberg.Pl k) :
    ‖(L : (conjOf w).adicCompletion k)‖ = ‖(L : w.adicCompletion k)‖ := by
  have := hC2 (L : RamanujanSelberg.Ad k) w
  rw [map_natCast, natC, natC] at this
  exact this.symm

theorem norm_absNorm_sliceIdeal_mul_pow_le_one (g : GlobalChoices k) (hC2 : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖)
    (t e : ValuationSlice k) (hs : ∀ v, 0 ≤ (t + e) v) (he : ∀ v, 0 ≤ e v) (u : RamanujanSelberg.Pl k) :
    ‖((Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : u.adicCompletion k)‖ * RamanujanSelberg.q (pi u).1 ^ t (pi u) ≤ 1 := by
  have hmem : ((Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : 𝓞 k) ∈ (pi u).1.asIdeal ^ ((t + e) (pi u)).toNat := by
    have h0 := Ideal.absNorm_mem (SliceIdeal (t + e))
    by_cases hv : pi u ∈ (t + e).support
    · exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v : (places k).V => (v.1.asIdeal) ^ ((t + e) v).toNat) hv) h0
    · have h0' : (t + e) (pi u) = 0 := Finsupp.notMem_support_iff.mp hv
      simp [h0']
  have hn1 := norm_natCast_le_q_zpow_neg_of_mem_pow (pi u).1 _ hmem
  have heq : ‖((Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : u.adicCompletion k)‖ =
      ‖((Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : (pi u).1.adicCompletion k)‖ := by
    rcases (pi_eq u (pi u)).mp rfl with hu | hu
    · exact congrArg (fun w : RamanujanSelberg.Pl k => ‖((Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : w.adicCompletion k)‖) hu
    · exact (congrArg (fun w : RamanujanSelberg.Pl k => ‖((Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : w.adicCompletion k)‖) hu).trans
        (natConj g hC2 _ _)
  rw [heq]
  have hq1 : 1 < RamanujanSelberg.q (pi u).1 := q_one_lt _
  have hq0 : 0 < RamanujanSelberg.q (pi u).1 ^ t (pi u) := zpow_pos (q_pos _) _
  have hcast := Int.toNat_of_nonneg (hs (pi u))
  simp only [hcast] at hn1
  calc _ ≤ RamanujanSelberg.q (pi u).1 ^ (-((t + e) (pi u))) * RamanujanSelberg.q (pi u).1 ^ t (pi u) := mul_le_mul_of_nonneg_right hn1 hq0.le
    _ = RamanujanSelberg.q (pi u).1 ^ (-(e (pi u))) := by
        rw [← zpow_add₀ (q_pos _).ne']; congr 1; show -(t (pi u) + e (pi u)) + t (pi u) = -e (pi u); ring
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hq1.le (by linarith [he (pi u)])

theorem psi_holds : ArtinGalois.AutomorphicHeckeAnalysis.SliceLevelInvariance.Psi := by
  intro k _ _ g n hk
  obtain ⟨hinv, hC2⟩ := conjStd k g.c g.hc
  have hcont : Continuous g.ψ := by
    have := (g.Z 0).cont
    rwa [g.hψ.1 0] at this
  obtain ⟨D, hD0, hD⟩ := ArtinGaloisProofs.AdditiveCharacterLocal.exists_c (ψ := g.ψ) hcont
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD0
  refine ⟨((2 * n + 2 * n * Module.finrank ℚ k + 1 : ℕ) : ℝ), (D : ℝ), fun Φf B Lv y hsz r h1 h2 t => ?_⟩
  have hL : 0 < Lv := hsz.pos
  have hLv1 : (1 : ℝ) ≤ Lv := by exact_mod_cast hL
  have hX : (1 : ℝ) ≤ Lv * max 1 t.Q := one_le_mul_of_one_le_of_one_le hLv1 (le_max_left _ _)
  by_cases hex : ∃ (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k)),
      (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) ∧
      Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0
  · obtain ⟨a0, b0, hsl0, hΦ0⟩ := hex
    have hr : r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨h1, h2⟩
    obtain ⟨z, hz, hb⟩ := loc_bound g hinv hC2 hr a0 b0 Φf B Lv y hsz hΦ0
    set e : ValuationSlice k := eS (k := k) r hL h1 with he
    have he0 : ∀ v, 0 ≤ e v := fun v => by rw [he, sliceExponent_apply]; positivity
    have hnn : ∀ v, 0 ≤ (t + e) v := fun v => by
      show 0 ≤ t v + e v
      exact lower r hL h1 t (fun v => by have := place_bound g a0 Lv z hz hb v; rw [hsl0 v] at this; exact this) v
    have hNtR : ((Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : ℝ) = t.Q * e.Q := by rw [absNorm_Id _ hnn, Q_add]
    have hNt0 : 0 < Ideal.absNorm (SliceIdeal (t + e)) := by
      have := Q_pos (t + e)
      rw [← absNorm_Id _ hnn] at this
      exact_mod_cast this
    have hL₀0 : 0 < D * Lv ^ (2 * r) * Ideal.absNorm (SliceIdeal (t + e)) :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hD0) (pow_pos hL _)) hNt0
    refine ⟨D * Lv ^ (2 * r) * Ideal.absNorm (SliceIdeal (t + e)), (finite_setOf_natCast_mem_asIdeal _ hL₀0).toFinset, hL₀0, ?_, ?_⟩
    · have hQe := Q_eS_le_level_pow (k := k) r hL h1
      have hQe0 : 0 ≤ e.Q := (Q_pos e).le
      have hLX : (Lv : ℝ) ≤ Lv * max 1 t.Q := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
      have hQX : max 1 t.Q ≤ Lv * max 1 t.Q := le_mul_of_one_le_left (by positivity) hLv1
      have hX0 : (0 : ℝ) ≤ Lv * max 1 t.Q := by linarith
      rw [Real.rpow_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hNtR]
      have h1' : t.Q * e.Q ≤ max 1 t.Q * (Lv : ℝ) ^ (2 * r * Module.finrank ℚ k) :=
        mul_le_mul (le_max_right _ _) hQe hQe0 (by positivity)
      have h2' : max 1 t.Q * (Lv : ℝ) ^ (2 * r * Module.finrank ℚ k) ≤
          (Lv * max 1 t.Q) * (Lv * max 1 t.Q) ^ (2 * r * Module.finrank ℚ k) :=
        mul_le_mul hQX (pow_le_pow_left₀ (by positivity) hLX _) (by positivity) hX0
      have h3' : (Lv : ℝ) ^ (2 * r) ≤ (Lv * max 1 t.Q) ^ (2 * r) := pow_le_pow_left₀ (by positivity) hLX _
      have h5' : (Lv * max 1 t.Q) ^ (2 * r + 2 * r * Module.finrank ℚ k + 1) ≤
          (Lv * max 1 t.Q) ^ (2 * n + 2 * n * Module.finrank ℚ k + 1) :=
        pow_le_pow_right₀ hX (by nlinarith)
      calc (D : ℝ) * (Lv : ℝ) ^ (2 * r) * (t.Q * e.Q) = D * ((Lv : ℝ) ^ (2 * r) * (t.Q * e.Q)) := by ring
        _ ≤ D * ((Lv * max 1 t.Q) ^ (2 * r) * ((Lv * max 1 t.Q) * (Lv * max 1 t.Q) ^ (2 * r * Module.finrank ℚ k))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h3' (h1'.trans h2') (mul_nonneg (Q_pos t).le hQe0) (by positivity)) (by positivity)
        _ = D * (Lv * max 1 t.Q) ^ (2 * r + 2 * r * Module.finrank ℚ k + 1) := by ring
        _ ≤ D * (Lv * max 1 t.Q) ^ (2 * n + 2 * n * Module.finrank ℚ k + 1) :=
            mul_le_mul_of_nonneg_left h5' (by positivity)
    · intro a b hsl hΦ c hc
      have hx1 : (∑ m : Fin r, c m * SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩).1 = 0 := by
        show adeleInfinitePartRingHom (∑ m : Fin r, c m * SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [map_mul]
        show (c m).1 * _ = 0
        rw [(hc m).1, zero_mul]
      have hxe : (∑ m : Fin r, c m * SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩) =
          ArtinGaloisProofs.AdditiveCharacterLocal.mk 0 (∑ m : Fin r, c m * SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩).2 := by
        rw [← hx1]; rfl
      rw [hxe]
      refine hD _ fun u => ?_
      have hDn : ‖AdelicSymplecticBasics.toV u (D : k)‖ = ‖(D : u.adicCompletion k)‖ := by simp [AdelicSymplecticBasics.toV]
      rw [hDn]
      show ‖sndW u (∑ m : Fin r, c m * SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩)‖ ≤ _
      rw [map_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun m _ => ?_
      rw [map_mul, norm_mul]
      show ‖(c m).2 u‖ * ‖(SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩).2 u‖ ≤ _
      have hcL : ‖(c m).2 u‖ ≤ ‖((D * Lv ^ (2 * r) * Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : u.adicCompletion k)‖ := by
        by_cases hu : u ∈ (finite_setOf_natCast_mem_asIdeal _ hL₀0).toFinset
        · exact ((hc m).2 u).2 hu
        · have h' : ¬ levelLocalNorm (D * Lv ^ (2 * r) * Ideal.absNorm (SliceIdeal (t + e))) u < 1 := fun h' =>
            hu ((finite_setOf_natCast_mem_asIdeal _ hL₀0).mem_toFinset.mpr ((norm_level_lt_one_iff _ u).mp h'))
          exact ((hc m).2 u).1.trans (not_lt.mp h')
      have hcb := col_bound g hinv hC2 h1 h2 a b Φf B Lv y hsz hΦ t hsl u m
      have hnt := norm_absNorm_sliceIdeal_mul_pow_le_one g hC2 t e hnn he0 u
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_mul, norm_pow] at hcL
      have hN0 : 0 ≤ ‖((Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : u.adicCompletion k)‖ := norm_nonneg _
      have hD0' : 0 ≤ ‖(D : u.adicCompletion k)‖ := norm_nonneg _
      calc ‖(c m).2 u‖ * ‖(SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩).2 u‖ ≤
            (‖(D : u.adicCompletion k)‖ * ‖(Lv : u.adicCompletion k)‖ ^ (2 * r) *
              ‖((Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : u.adicCompletion k)‖) *
              ‖(SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩).2 u‖ :=
            mul_le_mul_of_nonneg_right hcL (norm_nonneg _)
        _ = ‖(D : u.adicCompletion k)‖ * ((‖(Lv : u.adicCompletion k)‖ ^ (2 * r) *
              ‖(SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩).2 u‖) *
              ‖((Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : u.adicCompletion k)‖) := by ring
        _ ≤ ‖(D : u.adicCompletion k)‖ * (RamanujanSelberg.q (pi u).1 ^ t (pi u) *
              ‖((Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : u.adicCompletion k)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcb hN0) hD0'
        _ ≤ ‖(D : u.adicCompletion k)‖ * 1 :=
            mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact hnt) hD0'
        _ = ‖(D : u.adicCompletion k)‖ := mul_one _
  · refine ⟨1, ∅, one_pos, ?_, fun a b hsl hΦ => absurd ⟨a, b, hsl, hΦ⟩ hex⟩
    rw [Nat.cast_one]
    calc (1 : ℝ) ≤ D * 1 := by linarith
      _ ≤ D * (Lv * max 1 t.Q) ^ (((2 * n + 2 * n * Module.finrank ℚ k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hX (by positivity)) (by positivity)

end ArtinGaloisProofs.SliceMinorEstimates
