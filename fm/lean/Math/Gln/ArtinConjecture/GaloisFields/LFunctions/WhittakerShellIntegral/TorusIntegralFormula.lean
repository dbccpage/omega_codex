import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerShellIntegral.InvariantFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.IntegralIdentity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShellUnfolding.TorusShells
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerShellTorusReduction
variable {x : LF} {n : ℕ}
open ArtinGaloisProofs.GodementJacquetBox (dgG)
open ArtinGaloisProofs.ElementaryZetaIntegral (UnipotentDiagonalCongruenceSet e1 e1_inj diag_e1 diagonalUnits diagonalUnits_inv_val norm_eq_one_of_prod exists_mem_congruence_of_inK det_firstDiagonal₂)

theorem good_supp {m : ℕ} {Γ : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞} (hm : 0 < m) (hΓ : Good m Γ) (D : Ms x)
    (a : Fin n → ℤ) (kk : x.G n) (hk : kk ∈ RamanujanSelberg.KO x.v n)
    (h : Γ (diagonal (fun i => (D.ϖ ^ a i : x.Kˣ).val) * kk.val) ≠ 0) : ∀ i : Fin n, i.val ≠ 0 → a i = 0 := by
  set u : Fin n → x.Kˣ := fun i => D.ϖ ^ a i with hu
  set g : x.G n := diagonalUnits u * kk with hg
  obtain ⟨v, t, j, ht, hj, e⟩ := hΓ.supp g h
  obtain ⟨jG, hjG, hmem⟩ := exists_mem_congruence_of_inK hm hj
  have hkK : kk ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk
  have hP : kk * jG⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := mul_mem hkK (inv_mem (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ m hmem))
  have ePv : (kk * jG⁻¹).val = ((diagonalUnits u)⁻¹).val * unip v * dg t := by
    have e1 : kk = (diagonalUnits u)⁻¹ * g := by rw [hg, inv_mul_cancel_left]
    have e2 : jG.val * (jG⁻¹).val = 1 := jG.mul_inv
    rw [e1, Units.val_mul, Units.val_mul, e, ← hjG, Matrix.mul_assoc, Matrix.mul_assoc, e2, Matrix.mul_one,
      Matrix.mul_assoc]
  have hbt : (kk * jG⁻¹).val.BlockTriangular id := by
    rw [ePv]
    refine (BlockTriangular.mul ?_ (blockTriangular_unip v)).mul ?_
    · rw [diagonalUnits_inv_val]; exact blockTriangular_diagonal _
    · exact blockTriangular_diagonal _
  have hdiag : ∀ i, (kk * jG⁻¹).val i i = (((u i)⁻¹ : x.Kˣ) : x.K) * (if i.val = 0 then t else 1) := by
    intro i
    rw [ePv, diagonalUnits_inv_val]
    simp only [dg, mul_diagonal, diagonal_mul, unip, of_apply, if_true, mul_one]
  have hdet := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hP).2
  have hint := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hP).1
  rw [Matrix.det_of_upperTriangular hbt, norm_prod] at hdet
  intro i hi
  have h1 := norm_eq_one_of_prod Finset.univ (fun i => ‖(kk * jG⁻¹).val i i‖) (fun _ _ => norm_nonneg _)
    (fun i _ => hint i i) hdet i (Finset.mem_univ i)
  rw [hdiag i, if_neg hi, mul_one] at h1
  simp only [hu] at h1
  rw [← _root_.zpow_neg, Units.val_zpow_eq_zpow_val, norm_zpow] at h1
  have hp0 := ArtinGaloisProofs.GodementJacquetCases.pi_pos D
  have hp1 := ArtinGaloisProofs.GodementJacquetCases.pi_lt D
  have := zpow_right_injective₀ hp0 (ne_of_lt hp1) (h1.trans (zpow_zero _).symm)
  omega

theorem deltaR (hn : 1 ≤ n) (k : ℤ) :
    (∏ i : Fin n, (x.q : ℝ) ^ (((n : ℤ) - 1 - 2 * i.val) * e1 n k i)) = (x.q : ℝ) ^ (((n : ℤ) - 1) * k) := by
  rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [e1]
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [e1, this]
  · simp

theorem meas_of_pi {α : Type} [MeasurableSpace α] (X : α → Matrix (Fin n) (Fin n) x.K)
    (hX : ∀ i j, Measurable fun p => X p i j) :
    @Measurable α (Fin n → Fin n → x.K) _ _ (fun p => (X p : Fin n → Fin n → x.K)) := by
  have h : @Measurable α (Fin n → Fin n → x.K) _ MeasurableSpace.pi (fun p => (X p : Fin n → Fin n → x.K)) :=
    CompatibilityTheory.measurable_pi_lambda _ fun i => CompatibilityTheory.measurable_pi_lambda _ fun j => hX i j
  have hb : @BorelSpace (Fin n → Fin n → x.K) _ MeasurableSpace.pi := Pi.borelSpace
  have heq : (MeasurableSpace.pi : MeasurableSpace (Fin n → Fin n → x.K)) = borel _ := hb.measurable_eq
  rw [heq] at h; exact h

theorem shell (D : Ms x) {m : ℕ} {Γ : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞} (hn : 1 ≤ n) (hΓ : Good m Γ) :
    ∫⁻ τ, ENNReal.ofReal (‖τ‖ ^ (-(n : ℤ))) * Γ (dg τ) ∂D.dx =
      ∑' k : ℤ, ENNReal.ofReal ((x.q : ℝ) ^ (((n : ℤ) - 1) * k)) *
        ∫⁻ y in {y : x.K | ‖y‖ = 1}, Γ (dg (((D.ϖ ^ k : x.Kˣ) : x.K) * y)) ∂D.dx := by
  have := D.haar
  have hq : (0 : ℝ) < x.q := SymplecticTransfer.residueCard_pos₃ x.v
  have hq1 : (1 : ℝ) < x.q := SymplecticTransfer.one_lt_residueCard₇ x.v
  set F : x.K → ℝ≥0∞ := fun τ => ENNReal.ofReal (‖τ‖ ^ (-(n : ℤ))) * Γ (dg τ) with hF
  set S : ℤ → Set x.K := fun k => {τ | ‖τ‖ = (x.q : ℝ) ^ (-k)} with hS
  have hSm : ∀ k, MeasurableSet (S k) := fun k => measurableSet_eq_fun measurable_norm measurable_const
  have hdg : Measurable (fun τ : x.K => Γ (dg τ)) := by
    refine hΓ.meas.comp (meas_of_pi (fun τ : x.K => (dg τ : Matrix (Fin n) (Fin n) x.K)) fun i j => ?_)
    simp only [dg, diagonal_apply]
    by_cases h1 : i = j
    · by_cases h2 : i.val = 0
      · simp only [if_pos h1, if_pos h2]; exact measurable_id
      · simp only [if_pos h1, if_neg h2]; exact measurable_const
    · simp only [if_neg h1]; exact measurable_const
  have hFm : Measurable F := by
    have e : (fun τ : x.K => ‖τ‖ ^ (-(n : ℤ))) = fun τ => (‖τ‖ ^ n)⁻¹ := by
      funext τ; rw [_root_.zpow_neg, zpow_natCast]
    have h1 : Measurable (fun τ : x.K => ‖τ‖ ^ (-(n : ℤ))) := by
      rw [e]; exact (measurable_norm.pow_const n).inv
    exact h1.ennreal_ofReal.mul hdg
  have hpt : ∀ τ, F τ = ∑' k : ℤ, (S k).indicator F τ := by
    intro τ
    by_cases hτ : τ = 0
    · have h0 : F τ = 0 := by
        simp only [hF, hτ]
        rw [hΓ.sing (dg 0) (by rw [det_firstDiagonal₂ hn]), mul_zero]
      rw [h0]
      symm; apply ENNReal.tsum_eq_zero.2; intro k
      exact Set.indicator_apply_eq_zero.2 fun _ => h0
    · obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow hτ
      rw [tsum_eq_single (-k)]
      · rw [Set.indicator_of_mem]
        show ‖τ‖ = (x.q : ℝ) ^ (-(-k))
        rw [neg_neg]; exact hk
      · intro k' hk'
        rw [Set.indicator_of_notMem]
        intro h
        apply hk'
        have h2 : (x.q : ℝ) ^ (-k') = (x.q : ℝ) ^ k := (show ‖τ‖ = (x.q : ℝ) ^ (-k') from h).symm.trans hk
        have := zpow_right_injective₀ hq hq1.ne' h2
        omega
  have hterm : ∀ k : ℤ, ∫⁻ τ, (S k).indicator F τ ∂D.dx = ENNReal.ofReal ((x.q : ℝ) ^ (((n : ℤ) - 1) * k)) *
      ∫⁻ y in {y : x.K | ‖y‖ = 1}, Γ (dg (((D.ϖ ^ k : x.Kˣ) : x.K) * y)) ∂D.dx := by
    intro k
    set c : x.K := ((D.ϖ ^ k : x.Kˣ) : x.K) with hc
    have hc0 : c ≠ 0 := Units.ne_zero _
    have hcn : ‖c‖ = (x.q : ℝ) ^ (-k) := ArtinGaloisProofs.UnipotentIntegralSwap.norm_uniformizer_zpow₅ D k
    have hpos : (0 : ℝ) < (x.q : ℝ) ^ (-k) := zpow_pos hq _
    have e : ∀ y, (S k).indicator F (c * y) = {y : x.K | ‖y‖ = 1}.indicator
        (fun y => ENNReal.ofReal ((x.q : ℝ) ^ ((n : ℤ) * k)) * Γ (dg (c * y))) y := by
      intro y
      by_cases hy : ‖y‖ = 1
      · have h1 : c * y ∈ S k := by
          show ‖c * y‖ = _
          rw [norm_mul, hcn, hy, mul_one]
        have h2 : y ∈ {y : x.K | ‖y‖ = 1} := hy
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        show ENNReal.ofReal (‖c * y‖ ^ (-(n : ℤ))) * Γ (dg (c * y)) = _
        rw [norm_mul, hcn, hy, mul_one, ← _root_.zpow_mul, show -k * -(n : ℤ) = (n : ℤ) * k by ring]
      · have h1 : c * y ∉ S k := by
          intro h; apply hy
          have h' : ‖c‖ * ‖y‖ = ‖c‖ * 1 := by
            rw [← norm_mul, mul_one, hcn]; exact h
          exact mul_left_cancel₀ (norm_ne_zero_iff.2 hc0) h'
        have h2 : y ∉ {y : x.K | ‖y‖ = 1} := hy
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [ArtinGaloisProofs.ShellIntegralChangeOfVariables.lint_K D hc0]
    simp only [e]
    rw [lintegral_indicator measurableSet_norm_eq_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hcn,
      ← ENNReal.ofReal_mul hpos.le, ← zpow_add₀ hq.ne', show -k + (n : ℤ) * k = ((n : ℤ) - 1) * k by ring]
  calc ∫⁻ τ, F τ ∂D.dx = ∫⁻ τ, ∑' k : ℤ, (S k).indicator F τ ∂D.dx := lintegral_congr fun τ => hpt τ
    _ = ∑' k : ℤ, ∫⁻ τ, (S k).indicator F τ ∂D.dx :=
        lintegral_tsum fun k => (hFm.indicator (hSm k)).aemeasurable
    _ = _ := tsum_congr hterm

theorem intL_eq_of_good (D : Ms x) {m : ℕ} {Γ : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞} (hm : 0 < m) (hn : 1 ≤ n)
    (hΓ : Good m Γ) :
    iwasawaLintegral D Γ = ENNReal.ofReal ((D.dk n (UnipotentDiagonalCongruenceSet m)).toReal / vU D) *
      ∫⁻ τ, ENNReal.ofReal (‖τ‖ ^ (-(n : ℤ))) * Γ (dg τ) ∂D.dx := by
  rw [shell D hn hΓ, ← ENNReal.tsum_mul_left]
  unfold iwasawaLintegral
  have hz : ∀ a : Fin n → ℤ, a ∉ Set.range (e1 n) →
      ENNReal.ofReal (∏ i : Fin n, (x.q : ℝ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i)) *
        ∫⁻ kk : RamanujanSelberg.KO x.v n, Γ (diagonal (fun i => (D.ϖ ^ a i).val) * kk.1.val) ∂D.dk n = 0 := by
    intro a ha
    have h0 : ∀ kk : RamanujanSelberg.KO x.v n, Γ (diagonal (fun i => (D.ϖ ^ a i).val) * kk.1.val) = 0 := by
      intro kk
      by_contra hne
      apply ha
      have hza := good_supp hm hΓ D a kk.1 kk.2 hne
      refine ⟨a ⟨0, hn⟩, funext fun i => ?_⟩
      simp only [e1]
      split_ifs with hi
      · exact congrArg a (Fin.ext hi.symm)
      · exact (hza i hi).symm
    simp only [h0, lintegral_zero, mul_zero]
  rw [← (e1_inj hn).tsum_eq (fun a ha => by_contra fun h => ha (hz a h))]
  refine tsum_congr fun k => ?_
  rw [deltaR hn k, diag_e1, lintegral_dk_eq_ofReal_mul_lintegral_sphere D hm hn hΓ (D.ϖ ^ k), mul_left_comm]

end ArtinGaloisProofs.WhittakerShellTorusReduction
