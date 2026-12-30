import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.TranslatingVectors
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetBox
variable {x : LF}

theorem firstDiagonalGL_val_apply (n : ℕ) (t : x.Kˣ) (i s : Fin n) :
    (dgG n t).val i s = if i = s then (if i.val = 0 then (t : x.K) else 1) else 0 := by
  simp [dgG, diagonal_apply]

theorem firstDiagonalGL_mul_val_apply (n : ℕ) (t : x.Kˣ) (g : x.G n) (i s : Fin n) :
    (dgG n t * g).val i s = (if i.val = 0 then (t : x.K) else 1) * g.val i s := by
  rw [Units.val_mul]; simp [dgG, diagonal_mul]

theorem det_firstDiagonalGL (n : ℕ) (h : 0 < n) (t : x.Kˣ) : (dgG n t).val.det = t := by
  simp only [dgG, det_diagonal]
  rw [Finset.prod_eq_single ⟨0, h⟩ (fun b _ hb => if_neg (fun e => hb (Fin.ext e))) (by simp)]
  simp

theorem boxVolume_holds : BoxVolumeDecomposition := by
  intro x n D μ m d h2 hm1 hμ
  obtain ⟨hr, hr0, hr1⟩ := norm_uniformizer_spec D
  set r := ‖(D.ϖ : x.K)‖ with hrdef
  have h : 0 < n := by omega
  have mono : ∀ a b : ℤ, a ≤ b → r ^ b ≤ r ^ a := fun a b h => zpow_le_zpow_right_of_le_one₀ hr0 hr1.le h
  have hBo : BorelSpace (x.G n) := ⟨rfl⟩
  have hMM : MeasurableMul (x.G n) :=
    ⟨fun _ => (continuous_const.mul continuous_id).measurable, fun _ => (continuous_id.mul continuous_const).measurable⟩
  set A : ℤ := d - m with hA
  have hXm : ∀ k, MeasurableSet (BoxDeterminantShell (x := x) n r A d m k) := by
    intro k
    have e : BoxDeterminantShell (x := x) n r A d m k =
        (Units.val ⁻¹' Box n r A d m) ∩ ((fun g : x.G n => ‖g.val.det‖) ⁻¹' {r ^ k}) := rfl
    rw [e]
    exact ((box_clopen n r hr0 A d m).isOpen.preimage Units.continuous_val).measurableSet.inter
      (isClosed_singleton.preimage (continuous_norm.comp (Units.continuous_val.matrix_det))).measurableSet
  have hXe : ∀ k, k < A → BoxDeterminantShell (x := x) n r A d m k = ∅ := by
    intro k hk
    refine Set.eq_empty_of_forall_notMem fun g hg => ?_
    obtain ⟨c, hcb, hc0, hcid⟩ := box_dec D m d hm1 g hg.1 ⟨0, h⟩ rfl
    obtain ⟨b1, b2, b3, b4, b5⟩ := box_entry_bounds D m d hm1 hg.1
    have e := hcid ⟨0, h⟩
    rw [if_pos rfl] at e
    have hc : c ⟨0, h⟩ = g.val ⟨0, h⟩ ⟨0, h⟩ +
        -(∑ l, (if l.val = 0 then (0 : x.K) else c l * g.val l ⟨0, h⟩)) := by linear_combination -e
    have hb : ‖c ⟨0, h⟩‖ ≤ r ^ A := by
      rw [hc]
      refine nonarchimedean_norm_add_le _ _ _ (b4 _ _ rfl) ?_
      rw [norm_neg]
      refine nonarchimedean_norm_sum_le _ _ (zpow_pos hr0 _).le fun l => ?_
      split_ifs with hl
      · simp; exact (zpow_pos hr0 _).le
      · rw [norm_mul]
        calc ‖c l‖ * ‖g.val l ⟨0, h⟩‖ ≤ r ^ d * r ^ (m : ℤ) :=
              mul_le_mul (hcb l hl) (b2 l _ hl (fun e => hl (by rw [e]))) (norm_nonneg _) (zpow_pos hr0 _).le
          _ ≤ r ^ A := by rw [← zpow_add₀ hr0.ne']; exact mono _ _ (by omega)
    rw [hc0, hg.2] at hb
    have := zpow_lt_zpow_right_of_lt_one₀ hr0 hr1 hk
    linarith
  have himg : ∀ (a : x.G n) (S : Set (x.G n)), (fun g => a * g) '' S = (fun g => a⁻¹ * g) ⁻¹' S := by
    intro a S
    ext g
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hg; exact ⟨_, hg, by group⟩
  have hmimg : ∀ (a : x.G n) (S : Set (x.G n)), μ ((fun g => a * g) '' S) = μ S := fun a S => by
    rw [himg, measure_preimage_mul]
  have hmeasimg : ∀ (a : x.G n) (S : Set (x.G n)), MeasurableSet S → MeasurableSet ((fun g => a * g) '' S) :=
    fun a S hS => by rw [himg]; exact measurable_const_mul _ hS
  have hdec : ∀ j : ℕ, BoxDeterminantShell (x := x) n r A d m (A + j) =
      ⋃ ν ∈ TT D n j d, (fun g => tG D h j ν * g) '' BoxDeterminantShell (x := x) n r A d m A := by
    intro j
    ext g
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hg
      obtain ⟨ν, hν, g', hg', e⟩ := tG_cover_of_mem_Xk D h m d hm1 j g hg
      exact ⟨ν, hν, g', hg', e.symm⟩
    · rintro ⟨ν, hν, g', hg', rfl⟩
      refine tG_mul_mem_of_mem_Xk D h m d hm1 j ν (fun l hl => ?_) g' hg'
      obtain ⟨ρ, hρ, e⟩ := (TT_mem D j d hν l).2 hl
      rw [e, norm_mul, norm_zpow]
      exact mul_le_of_le_one_right (zpow_pos hr0 _).le ((LocalHarmonicAnalysis.Four.R_spec x.v j).2.1 ρ hρ)
  have hdisj : ∀ j : ℕ, Set.PairwiseDisjoint (↑(TT D n j d) : Set (Fin n → x.K))
      (fun ν => (fun g => tG D h j ν * g) '' BoxDeterminantShell (x := x) n r A d m A) := by
    intro j ν hν ν' hν' hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨g1, hg1, rfl⟩ ⟨g2, hg2, e⟩
    exact hne (tG_inj_of_mem_TT D h2 m d hm1 j hν hν' hg1 hg2 e.symm)
  have hvol : ∀ j : ℕ, μ (BoxDeterminantShell (x := x) n r A d m (A + j)) = (TT D n j d).card * μ (BoxDeterminantShell (x := x) n r A d m A) := by
    intro j
    rw [hdec j, measure_biUnion_finset (hdisj j) (fun ν _ => hmeasimg _ _ (hXm A))]
    simp only [hmimg, Finset.sum_const, nsmul_eq_mul]
  have hmemA : dgG n (D.ϖ ^ A) ∈ BoxDeterminantShell (x := x) n r A d m A := by
    have hn : ‖((D.ϖ ^ A : x.Kˣ) : x.K)‖ = r ^ A := by rw [Units.val_zpow_eq_zpow_val, norm_zpow]
    refine ⟨fun i s => ⟨fun hi hs => ?_, fun hi hs => ?_, fun hi => ?_⟩, ?_⟩
    · rw [firstDiagonalGL_val_apply, if_pos (Fin.ext (by omega)), if_pos hi, hn]
    · rw [firstDiagonalGL_val_apply, if_neg (fun e => hs (by rw [← e]; exact hi))]; simp; exact (zpow_pos hr0 _).le
    · rw [firstDiagonalGL_val_apply, one_apply]
      by_cases e : i = s
      · rw [if_pos e, if_pos e, if_neg hi, sub_self, norm_zero]; exact (zpow_pos hr0 _).le
      · rw [if_neg e, if_neg e, sub_self, norm_zero]; exact (zpow_pos hr0 _).le
    · rw [det_firstDiagonalGL n h, hn]
  have hopen : IsOpen (BoxDeterminantShell (x := x) n r A d m A) := by
    have e : BoxDeterminantShell (x := x) n r A d m A =
        (Units.val ⁻¹' Box n r A d m) ∩ ((fun g : x.G n => g.val.det) ⁻¹' Metric.sphere 0 (r ^ A)) := by
      ext g; simp [BoxDeterminantShell]
    rw [e]
    exact ((box_clopen n r hr0 A d m).isOpen.preimage Units.continuous_val).inter
      ((IsUltrametricDist.isOpen_sphere (0 : x.K) (zpow_pos hr0 _).ne').preimage Units.continuous_val.matrix_det)
  have hpos : 0 < μ (BoxDeterminantShell (x := x) n r A d m A) := hopen.measure_pos μ ⟨_, hmemA⟩
  have hfinA : μ (BoxDeterminantShell (x := x) n r A d m A) < ⊤ := by
    have hsub : BoxDeterminantShell (x := x) n r A d m A ⊆ (fun g => dgG n (D.ϖ ^ A) * g) '' (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) := by
      intro g hg
      obtain ⟨b1, b2, b3, b4, b5⟩ := box_entry_bounds D m d hm1 hg.1
      refine ⟨dgG n (D.ϖ ^ (-A)) * g, ?_, ?_⟩
      · refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i s => ?_, ?_⟩
        · rw [firstDiagonalGL_mul_val_apply]
          by_cases hi : i.val = 0
          · rw [if_pos hi, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow]
            calc r ^ (-A) * ‖g.val i s‖ ≤ r ^ (-A) * r ^ A := mul_le_mul_of_nonneg_left (b4 i s hi) (zpow_pos hr0 _).le
              _ = 1 := by rw [← zpow_add₀ hr0.ne']; simp
          · rw [if_neg hi, one_mul]; exact b1 i s hi
        · rw [Units.val_mul, det_mul, norm_mul, det_firstDiagonalGL n h, hg.2, Units.val_zpow_eq_zpow_val, norm_zpow,
            ← zpow_add₀ hr0.ne']; simp
      · show dgG n (D.ϖ ^ A) * (dgG n (D.ϖ ^ (-A)) * g) = g
        rw [← mul_assoc, ← firstDiagonalHom_apply, ← firstDiagonalHom_apply, ← map_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, map_one, one_mul]
    calc μ (BoxDeterminantShell (x := x) n r A d m A) ≤ μ ((fun g => dgG n (D.ϖ ^ A) * g) '' (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n))) :=
          measure_mono hsub
      _ = μ (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) := hmimg _ _
      _ < ⊤ := SymplecticTransfer.integralGLSubgroup_compact.measure_lt_top
  refine ⟨hXm, fun k => ?_, ?_, fun k => ?_⟩
  · by_cases hk : A ≤ k
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, k = A + j := ⟨(k - A).toNat, by omega⟩
      rw [hj, hvol]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hfinA
    · rw [hXe k (by omega)]; simp
  · exact ENNReal.toReal_pos hpos.ne' hfinA.ne
  · split_ifs with hk
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, k = A + j := ⟨(k - A).toNat, by omega⟩
      rw [hj, measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_natCast, TT_card D h j d, ← measureReal_def]
      congr 1
      rw [show A + (j : ℤ) - A = (j : ℤ) by ring, hr, _root_.inv_zpow', neg_neg, ← zpow_natCast]
      congr 1
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
      ring
    · rw [hXe k (by omega)]; simp

theorem jpss_in_godementJacquet_span : ArtinGalois.Z.JPSSInGodementJacquetSpan := jpssInGodementJacquetSpan_of_box boxEvaluation_holds boxVanishing_holds boxVolume_holds boxIndicatorSchwartz_holds

end ArtinGaloisProofs.GodementJacquetBox
