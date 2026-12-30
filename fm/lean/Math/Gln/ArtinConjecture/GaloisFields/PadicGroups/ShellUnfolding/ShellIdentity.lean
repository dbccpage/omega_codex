import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShellUnfolding.ShellIntegral
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.RowColumnUnfolding
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.UnipotentIntegralSwap
variable {x : LF} {n : ℕ}
open ArtinGalois.ShellFunctionIntegrals

variable {m : ℕ}

theorem main (hU : HaarMeasureIwasawaFormula) (hS : Swap) (D : Ms x) (W : x.G (m + 1) → ℂ) (f : x.K → ℂ) (mm : ℕ)
    (Φ : Fn x (m + 1)) (s : ℂ) (a : Fin (m + 1) → ℤ) (hC : Ctx D W f mm Φ) (t : x.K) (ht : t ≠ 0)
    (hfin : shellAbsoluteLintegral D W Φ s a t ≠ ∞) :
    ShellUnipotentIntegral₂ D W Φ s a t = ShellUnipotentIntegral D W Φ s a t ∧ RtE D W Φ s a t = ENNReal.ofReal (wtR x a) * shellAbsoluteLintegral D W Φ s a t := by
  obtain ⟨hn, hΦ, hW, hK⟩ := hC
  haveI := D.haarK (m + 1)
  haveI := D.haar
  have hmeas : Measurable (fun M : Fin (m + 1) → Fin (m + 1) → x.K => ShellFunction D W Φ s a t (Matrix.of M)) :=
    measurable_Ft D hΦ hK s a ht
  have hsw : ∀ φ : ℂ → ℝ≥0∞, Measurable φ →
      iwasawaLintegral D (fun M => ∫⁻ v, φ (ShellFunction D W Φ s a t (uL (n := m + 1) v * M)) ∂Measure.pi fun _ => D.dx) =
      iwasawaLintegral D (fun M => ∫⁻ r, φ (ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * M)) ∂Measure.pi fun _ => D.dx) := by
    intro φ hφ
    exact (hS hU x (m + 1) D (fun M => φ (ShellFunction D W Φ s a t M)) hn (hφ.comp hmeas)).1
      (fun v M hv => by simp only [Ft_unip_mul D hΦ hW s a ht v hv M]) t ht
  have hzero : ∀ φ : ℂ → ℝ≥0∞, φ 0 = 0 → ∀ b, b ≠ a → ∀ (v : Fin (m + 1 - 1) → x.K) (k : RamanujanSelberg.KO x.v (m + 1)),
      φ (ShellFunction D W Φ s a t (uL (n := m + 1) v * (pw D b * k.1.val))) = 0 := fun φ h0 b hb v k => by
    rw [Ft_uL_zero_of_ne D W Φ s t hb v k, h0]
  have hE : RtE D W Φ s a t = ENNReal.ofReal (wtR x a) * shellAbsoluteLintegral D W Φ s a t := by
    have := hsw (fun z => ‖z‖ₑ) measurable_enorm
    exact this.symm.trans (lintegral_single_shell D (fun M => ‖ShellFunction D W Φ s a t M‖ₑ) a (hzero _ enorm_zero))
  refine ⟨?_, hE⟩
  have hfinE : RtE D W Φ s a t ≠ ∞ := by rw [hE]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hcK : Continuous (fun p : RamanujanSelberg.KO x.v (m + 1) × (Fin (m + 1 - 1) → x.K) => (p.1.1.val : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)) :=
    (Units.continuous_val (M := Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)).comp (continuous_subtype_val.comp continuous_fst)
  have hmL : Measurable (Function.uncurry fun (k : RamanujanSelberg.KO x.v (m + 1)) (v : Fin (m + 1 - 1) → x.K) =>
      ShellFunction D W Φ s a t (uL (n := m + 1) v * (pw D a * k.1.val))) := by
    have h1 : Continuous (fun p : RamanujanSelberg.KO x.v (m + 1) × (Fin (m + 1 - 1) → x.K) => (uL (n := m + 1) p.2 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)) := by
      have := (Units.continuous_val (M := Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)).comp
        ((ArtinGaloisProofs.z6swap.uLg_cont (x := x) (m := m)).comp (continuous_snd (X := RamanujanSelberg.KO x.v (m + 1)) (Y := Fin m → x.K)))
      exact this.congr (fun p => ArtinGaloisProofs.z6swap.uLg_val p.2)
    have hc : Continuous (fun p : RamanujanSelberg.KO x.v (m + 1) × (Fin (m + 1 - 1) → x.K) =>
        (uL (n := m + 1) p.2 * (pw D a * p.1.1.val) : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)) :=
      h1.matrix_mul (continuous_const.matrix_mul hcK)
    have hg : Continuous (fun p : RamanujanSelberg.KO x.v (m + 1) × (Fin (m + 1 - 1) → x.K) =>
        fun i j => (uL (n := m + 1) p.2 * (pw D a * p.1.1.val) : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) i j) :=
      continuous_pi fun i => continuous_pi fun j => hc.matrix_elem i j
    exact hmeas.comp hg.measurable
  have hmR : ∀ b : Fin (m + 1) → ℤ, Measurable (Function.uncurry fun (k : RamanujanSelberg.KO x.v (m + 1)) (r : Fin (m + 1 - 1) → x.K) =>
      ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * (pw D b * k.1.val))) := by
    intro b
    have h1 : Continuous (fun p : RamanujanSelberg.KO x.v (m + 1) × (Fin (m + 1 - 1) → x.K) => (uR (n := m + 1) p.2 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)) := by
      have := (Units.continuous_val (M := Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)).comp
        ((ArtinGaloisProofs.z6swap.uRg_cont (x := x) (m := m)).comp (continuous_snd (X := RamanujanSelberg.KO x.v (m + 1)) (Y := Fin m → x.K)))
      exact this.congr (fun p => ArtinGaloisProofs.z6swap.uRg_val p.2)
    have hc : Continuous (fun p : RamanujanSelberg.KO x.v (m + 1) × (Fin (m + 1 - 1) → x.K) =>
        ((C0 (n := m + 1) t)⁻¹ * uR (n := m + 1) p.2 * (pw D b * p.1.1.val) : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)) :=
      (continuous_const.matrix_mul h1).matrix_mul (continuous_const.matrix_mul hcK)
    have hg : Continuous (fun p : RamanujanSelberg.KO x.v (m + 1) × (Fin (m + 1 - 1) → x.K) =>
        fun i j => ((C0 (n := m + 1) t)⁻¹ * uR (n := m + 1) p.2 * (pw D b * p.1.1.val) : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) i j) :=
      continuous_pi fun i => continuous_pi fun j => hc.matrix_elem i j
    exact hmeas.comp hg.measurable
  set IB : Fin 4 → (Fin (m + 1) → ℤ) → ℝ≥0∞ := fun j b => ∫⁻ k, ∫⁻ r : Fin (m + 1 - 1) → x.K,
    pt j (ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * (pw D b * k.1.val))) ∂Measure.pi (fun _ => D.dx)
      ∂D.dk (m + 1) with hIB
  set LA : Fin 4 → ℝ≥0∞ := fun j => ∫⁻ k, ∫⁻ v : Fin (m + 1 - 1) → x.K,
    pt j (ShellFunction D W Φ s a t (uL (n := m + 1) v * (pw D a * k.1.val))) ∂Measure.pi (fun _ => D.dx)
      ∂D.dk (m + 1) with hLA
  have hfinB : ∀ b : Fin (m + 1) → ℤ, (∫⁻ k, ∫⁻ r : Fin (m + 1 - 1) → x.K,
      ‖ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * (pw D b * k.1.val))‖ₑ ∂Measure.pi (fun _ => D.dx)
        ∂D.dk (m + 1)) ≠ ∞ := by
    intro b h
    have h1 := ENNReal.ne_top_of_tsum_ne_top hfinE b
    apply h1
    show ENNReal.ofReal (wtR x b) * (∫⁻ k, ∫⁻ r : Fin (m + 1 - 1) → x.K, ‖ShellFunction D W Φ s a t ((C0 t)⁻¹ *
        uR (n := m + 1) r * (pw D b * k.1.val))‖ₑ ∂Measure.pi (fun _ => D.dx) ∂D.dk (m + 1)) = ∞
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (shell_weight_pos b)).ne']
  have hj : ∀ j, ENNReal.ofReal (wtR x a) * LA j = ∑' b, ENNReal.ofReal (wtR x b) * IB j b := fun j => by
    have := hsw (pt j) (pt_meas j)
    exact (lintegral_single_shell D (fun M => pt j (ShellFunction D W Φ s a t M)) a (hzero _ (pt_zero j))).symm.trans this
  have hIsLocallyFiniteVector : ∀ j, LA j ≠ ∞ := fun j =>
    ne_top_of_le_ne_top hfin (lintegral_mono fun k => lintegral_mono fun v => pt_le j _)
  have hTfin : ∀ j, ∑' b, ENNReal.ofReal (wtR x b) * IB j b ≠ ∞ := fun j => by
    rw [← hj j]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hIsLocallyFiniteVector j)
  have e1 : ∀ j b, wtR x b * (IB j b).toReal = (ENNReal.ofReal (wtR x b) * IB j b).toReal := fun j b => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (shell_weight_pos b).le]
  have hsum : ∀ j, Summable (fun b => wtR x b * (IB j b).toReal) := fun j => by
    simp_rw [e1 j]; exact ENNReal.summable_toReal (hTfin j)
  have hLt : ShellUnipotentIntegral₂ D W Φ s a t = wt x a * comb (fun j => (LA j).toReal) := by
    unfold ShellUnipotentIntegral₂; rw [iter_comb _ hmL hfin]
  have hRt : ShellUnipotentIntegral D W Φ s a t = ∑' b, wt x b * comb (fun j => (IB j b).toReal) := by
    unfold ShellUnipotentIntegral; congr 1; funext b; rw [iter_comb _ (hmR b) (hfinB b)]
  rw [hLt, hRt]
  simp_rw [wt_eq, comb_smul]
  rw [tsum_comb _ hsum]
  congr 1; funext j
  simp_rw [e1 j]
  rw [← ENNReal.tsum_toReal_eq (fun b => ENNReal.ne_top_of_tsum_ne_top (hTfin j) b), ← hj j,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (shell_weight_pos a).le]

end ArtinGaloisProofs.UnipotentIntegralSwap
