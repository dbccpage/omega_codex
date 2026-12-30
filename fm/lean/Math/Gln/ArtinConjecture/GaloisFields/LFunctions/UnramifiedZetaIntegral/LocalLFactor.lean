import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedZetaIntegral.Continuation
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.z6sph
open RankinSelbergTheory.SphericalWhittaker SymplecticTransfer

theorem locUnr_aux : ArtinGalois.HeckeEigenStandardLevel.LocUnr := by
  unfold ArtinGalois.HeckeEigenStandardLevel.LocUnr
  intro _ hSph hLLC hWell π' w σ τ B a b hTC _ hpar _ hBinv hfix hBab hbd r hsum s hs
  obtain ⟨V, -, Φ, hPar, -, hΦ, -, -, hEul, -⟩ := hWell.1 π' w hTC
  obtain ⟨a0, ε0, r0, hL⟩ := hLLC.2.2.1
  have hIso := hpar a0 ε0 r0 V hL hPar
  have hK : RamanujanSelberg.KO w π'.f.n = IntegralGLSubgroup w (Fin π'.f.n) := RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL
  have hop : IsOpen (RamanujanSelberg.KO w π'.f.n : Set ((LocalCorrespondence.lf w).G π'.f.n)) := by rw [hK]; exact integralGLSubgroup_open
  have hcp : IsCompact (RamanujanSelberg.KO w π'.f.n : Set ((LocalCorrespondence.lf w).G π'.f.n)) := by rw [hK]; exact integralGLSubgroup_compact
  let K₀ : TopologicalSpace.PositiveCompacts ((LocalCorrespondence.lf w).G π'.f.n) :=
    ⟨⟨(RamanujanSelberg.KO w π'.f.n : Set ((LocalCorrespondence.lf w).G π'.f.n)), hcp⟩, by
      show (interior (RamanujanSelberg.KO w π'.f.n : Set ((LocalCorrespondence.lf w).G π'.f.n))).Nonempty
      rw [hop.interior_eq]; exact ⟨1, one_mem _⟩⟩
  have : BorelSpace ((LocalCorrespondence.lf w).G π'.f.n) := ⟨rfl⟩
  set μ : Measure ((LocalCorrespondence.lf w).G π'.f.n) := Measure.haarMeasure K₀ with hμ
  have h1 : μ (RamanujanSelberg.KO w π'.f.n : Set ((LocalCorrespondence.lf w).G π'.f.n)) = 1 := Measure.haarMeasure_self
  obtain ⟨c, hc⟩ := hSph ⟨a0, ε0, r0, hL⟩ (LocalCorrespondence.lf w) π'.f.n σ τ B μ Φ a b inferInstance h1 hBinv hΦ
    (fun k hk => (hfix k hk).1) (fun k hk => (hfix k hk).2)
  set f : (LocalCorrespondence.lf w).G π'.f.n → ℂ := fun g => B (σ.π g a) b with hf
  have hfk : ∀ k ∈ RamanujanSelberg.KO w π'.f.n, ∀ g, f (g * k) = f g := fun k hk g => by
    simp only [hf]; rw [map_mul, Module.End.mul_apply, (hfix k hk).1]
  set e : ℝ := ((π'.N : ℝ) - 1) / 2 + π'.x with he
  set cc : HermiteFormIndex π'.f.n w → ℂ := fun i => f (hr i) * ((qv w : ℂ) ^ (-(e : ℂ))) ^ dgr i with hcc
  have hq : ((qv w : ℝ) : ℂ) = ((LocalCorrespondence.lf w).q : ℂ) := by simp [qv, LocalCorrespondence.LF.q]
  have hT : ∀ (s' : ℂ) (i : HermiteFormIndex π'.f.n w), f (hr i) * ((‖(hr i).val.det‖ : ℝ) : ℂ) ^ ((e : ℂ) + s') =
      cc i * ((qv w : ℂ) ^ (-s')) ^ dgr i := fun s' i => by
    rw [norm_det_hermiteForm, cpow_split]; simp only [hcc]; ring
  have hmaj : Summable fun i : HermiteFormIndex π'.f.n w => (qv w ^ (-r)) ^ dgr i := by
    have := ((cls_inj w).summable_iff (fun q hq => phi_eq_zero w r q hq)).2 hsum
    refine this.congr fun i => ?_
    rw [Function.comp_apply, phi_cls, rp2 (residueCard_pos₃ w)]
  have hccb : ∀ i, ‖cc i‖ ≤ ‖((qv w : ℂ) ^ (-(e : ℂ))) ^ dgr i‖ := fun i => by
    simp only [hcc]; rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbd _)
  have hcont := cont w cc (π'.euler w) e r hccb hmaj (c - π'.x) (fun s' hs1 hs2 => ?_) s hs
  · rw [← (cls_inj w).hasSum_iff (fun q hq => ser_zero w _ _ s q hq)]
    convert hcont using 1
    · funext i
      rw [Function.comp_apply, ser_cls w _ f hfk s i, hT]
    · rw [hq]
  · have q0 := residueCard_pos₃ w
    have hX : ‖(qv w : ℂ) ^ (-s')‖ ≤ qv w ^ (e - r) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ w).le (by linarith)
    have hsumm : Summable fun i : HermiteFormIndex π'.f.n w => ‖f (hr i) * ((‖(hr i).val.det‖ : ℝ) : ℂ) ^ ((e : ℂ) + s')‖ := by
      simp only [hT]
      refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) hmaj
      refine le_trans ?_ (coef_bd (e := e) (dgr i) hX)
      rw [norm_mul, norm_mul, norm_mul (((qv w : ℂ) ^ (-(e : ℂ))) ^ dgr i)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hbd (hr i))) (norm_nonneg _)
    have hI := int_sum μ h1 hfk ((e : ℂ) + s') hsumm
    have hz : s' + (π'.x : ℂ) + (((π'.f.n : ℕ) : ℂ) - 1) / 2 = (e : ℂ) + s' := by
      simp only [he, ArtinSoluble.Z.Form.N]; push_cast; ring
    have hgj := hc (s' + π'.x) (by simp; linarith)
    have hI' : HasSum (fun i => cc i * ((qv w : ℂ) ^ (-s')) ^ dgr i)
        (ArtinGalois.AutZ.godementJacquetZeta₂ μ (fun l : Fin π'.f.n → Fin π'.f.n → (LocalCorrespondence.lf w).K => if ∀ i j, ‖l i j‖ ≤ 1 then (1 : ℂ) else 0) f
          (s' + π'.x)) := by
      unfold ArtinGalois.AutZ.godementJacquetZeta₂
      rw [hz]
      simpa only [hT] using hI
    rw [hBab] at hgj
    rw [hI'.tsum_eq, hq, hEul s', ← inverse_LFactor_eq_of_iso hIso Φ hΦ]
    exact hgj

end ArtinGaloisProofs.z6sph
