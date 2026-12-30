import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.BiasBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegInsertion
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.A6Poly

theorem insertion_assembly : AuxiliaryFactorMean.InsertionAssembly := by
  intro hLegCutAsLineIntegral hMeanInsideLineIntegral hAuxAll hCrossEq hSwap hT _hMass hE71 _hExch
  obtain ⟨⟨hM, -, -, -, hMe, -, hPt⟩, -, -, -, -, hE61, -⟩ := hT
  intro c
  obtain ⟨f₁, hf₁⟩ := hLegCutAsLineIntegral c
  obtain ⟨g₁, hg₁⟩ := hSwap c
  refine ⟨max f₁ g₁, fun e₁ he₁ => ?_⟩
  obtain ⟨f₂, hf₂⟩ := hf₁ e₁ (le_of_max_le_left he₁)
  obtain ⟨g₂, hg₂⟩ := hg₁ e₁ (le_of_max_le_right he₁)
  refine ⟨max (max f₂ g₂) 0, fun e₂ he₂ => ?_⟩
  have he₂0 : 0 ≤ e₂ := le_of_max_le_right he₂
  obtain ⟨N₁, hN₁⟩ := hf₂ e₂ (le_of_max_le_left (le_of_max_le_left he₂))
  obtain ⟨N₂, hN₂⟩ := hg₂ e₂ (le_of_max_le_right (le_of_max_le_left he₂))
  obtain ⟨C', hE7⟩ := hE71 c e₂ he₂0
  refine ⟨max N₁ N₂, fun B W hN hW nB => ?_⟩
  have hB := hW.pl
  have hW3 := hW.a3
  obtain ⟨K₁, T₁, hK₁, hI⟩ := hN₁ B W (le_of_max_le_left hN) hW nB
  obtain ⟨K₂, T₂, hK₂, hSw0⟩ := hN₂ B W (le_of_max_le_right hN) hW nB
  obtain ⟨Kk, Tk, hKk, hkuz⟩ := hW.a5.kuz
  obtain ⟨K₃, T₃, hK₃, hMU⟩ := hMeanInsideLineIntegral B c W hW
  obtain ⟨K₄, T₄, hK₄, hAA⟩ := hAuxAll c e₂ he₂0 B W hW
  obtain ⟨K₅, T₅, hK₅, hCE⟩ := hCrossEq c B W hW
  obtain ⟨K₆, T₆, hK₆, hE7W⟩ := hE7 B W hW nB
  obtain ⟨Ka, hKa⟩ := (hE61 B c W hW nB).1
  obtain ⟨hϑ, hMeanStatement⟩ := hMe B c W hB hW3
  have hy : 0 < c.y := by unfold Consts.y; linarith
  refine ⟨Kk * K₁, max (max (max T₁ T₂) (max Tk T₃)) (max (max T₄ T₅) (max T₆ (Real.exp (1 / c.y)))),
    by positivity, fun i hTi => ?_⟩
  have hT1 : T₁ ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hTi)
  have hT2 : T₂ ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hTi)
  have hTk : Tk ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hTi)
  have hT3 : T₃ ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hTi)
  have hT4 : T₄ ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hTi)
  have hT5 : T₅ ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hTi)
  have hT6 : T₆ ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hTi)
  have hT7 : Real.exp (1 / c.y) ≤ W.T i :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hTi)
  have hT2' : (2 : ℝ) ≤ W.T i := hW.T1 i
  have hlog : 0 < Real.log (W.T i) := Real.log_pos (by linarith)
  have hι0 : 0 < W.ι i := by simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]; positivity
  have hιy : W.ι i ≤ c.y := by
    have h1 : 1 / c.y ≤ Real.log (W.T i) := (Real.le_log_iff_exp_le (by linarith)).2 hT7
    simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]
    rw [div_le_iff₀ hlog]
    rw [div_le_iff₀ hy] at h1
    linarith
  have hιϑ : W.ι i ≤ c.ϑ / 2 := by unfold Consts.y at hιy; linarith
  have hX1 : 1 ≤ W.X i := one_le_pow₀ (by linarith)
  have hXA : W.X i ≤ W.X i ^ c.A := le_self_pow₀ hX1 (by have := hW.A1.1; omega)
  have hXh : W.X i ^ (1 / 2 : ℝ) ≤ W.X i ^ c.A := by
    refine le_trans ?_ hXA
    calc W.X i ^ (1 / 2 : ℝ) ≤ W.X i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = W.X i := Real.rpow_one _
  obtain ⟨o₀, hΓ, hint, hPf⟩ := hPt B c W hW i
  obtain ⟨KJ, hKJ⟩ := J_bd W c i hM hB hW
  intro a ha r₁ r₂ k hr
  obtain ⟨hfL, hfn, hfz⟩ := hI i hT1 a ha r₁ r₂ k hr
  have hk := hkuz i hTk _ hfL (W.ι i) le_rfl hιy
  have hSw := hSw0 i hT2 a ha r₁ r₂ k hr
  have hSa : ∀ p, pl p ∈ W.S → a p = 0 := tame_S W c i hM hB ha
  have hpS : ∀ (lo hi : ℝ) p, pl p ∈ W.S → part lo hi a p = 0 := fun lo hi p hp => by simp [part, hSa p hp]
  have hpf : ∀ lo hi : ℝ, (Function.support (part lo hi a)).Finite := fun lo hi => part_fin hM hB lo hi a
  have hKa' : ∀ p, ‖a p‖ ≤ |Ka| * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro p
    have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast ArtinGaloisProofs.A6Wick.placeNorm_pos₇ hM hB p
    refine (hKa i a ha p).trans ?_
    calc Ka * (nm p : ℝ) ^ (-c.ϑ) ≤ |Ka| * (nm p : ℝ) ^ (-c.ϑ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Ka| * (nm p : ℝ) ^ (-c.ϑ / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (abs_nonneg _)
  have hshb : ∀ (lo hi : ℝ) (u : ℂ), 0 ≤ u.re → ∀ p, ‖sh (part lo hi a) u p‖ ≤ |Ka| * (nm p : ℝ) ^ (-c.ϑ / 2) :=
    fun lo hi u hu p => ((sh_le hM hB _ hu p).trans (part_le _ _ _ _)).trans (hKa' p)
  have hshS : ∀ (lo hi : ℝ) (u : ℂ) p, pl p ∈ W.S → sh (part lo hi a) u p = 0 := fun lo hi u p hp => by
    simp [sh, hpS lo hi p hp]
  have hE7i := hE7W i hT6
  set Lb : ℝ := max (W.X i ^ c.A) (K₆ * W.T i ^ e₂) with hLbdef
  have hLb1 : 1 ≤ Lb := le_trans (one_le_pow₀ hX1) (le_max_left _ _)
  have hre : ∀ t : ℝ, (((3 * W.ι i : ℝ) : ℂ) + t * I).re = 3 * W.ι i := fun t => by simp
  have hbiasK : ∀ t : ℝ, (fun g => bias W c i e₂ (sh (part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a)
      (((3 * W.ι i : ℝ) : ℂ) + t * I)) (o₀, g)) ∈ W.LenK i Lb := fun t =>
    len_slice W hM hB hW3 i (len_mono W i (le_max_right _ _) ((hE7i.2 _ (tame_part W c i ha _ _) _
      (Or.inl (by rw [hre]; linarith))).1)) o₀
  have hlfmem : ∀ (lo hi : ℝ), hi ≤ W.X i ^ c.A → ∀ u : ℂ,
      (fun g => AuxiliaryFactorMean.lf W i (sh (part lo hi a) u) g) ∈ W.LenK i Lb := fun lo hi hhi u =>
    lf_mem_lenK W i hM hB (sh_fin (hpf lo hi) u) (hshS lo hi u) fun p hp =>
      ((part_ne (sh_ne hp)).2.trans hhi).trans (le_max_left _ _)
  have hβM : ∀ p, IsMeasurableBounded (β W c i e₂ p) := fun p => measurableBounded_of_mem_lengthSpace W hM hB hW3 i (hE7i.1 p).1
  choose Mb hMb using fun p => (hβM p).2
  have hβmeas : ∀ p, Measurable fun g => β W c i e₂ p (o₀, g) := fun p => (hβM p).1.comp measurable_prodMk_left
  obtain ⟨H, hH⟩ : ∃ H : ℝ → W.K → ℂ, H = fun (t : ℝ) (g : W.K) =>
      pr (sh (part (W.T i ^ e₁) (W.X i ^ c.A) a) (((3 * W.ι i : ℝ) : ℂ) + t * I))
        (sh (part (W.T i ^ e₁) (W.X i ^ c.A) a) (((3 * W.ι i : ℝ) : ℂ) + t * I)) ^ k *
      AuxiliaryFactorMean.lf W i (sh (part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a) (((3 * W.ι i : ℝ) : ℂ) + t * I)) g ^ r₁ *
      (AuxiliaryFactorMean.lf W i (sh (part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a) (((3 * W.ι i : ℝ) : ℂ) + t * I)) g -
        bias W c i e₂ (sh (part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a) (((3 * W.ι i : ℝ) : ℂ) + t * I)) (o₀, g)) ^ r₂ :=
    ⟨_, rfl⟩
  have hHmem : ∀ t, H t ∈ W.LenK i (Lb ^ (r₁ + r₂)) := by
    intro t
    have hA := hlfmem (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) hXh (((3 * W.ι i : ℝ) : ℂ) + t * I)
    have hS' := Submodule.sub_mem _ (hlfmem (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) le_rfl
      (((3 * W.ι i : ℝ) : ℂ) + t * I)) (hbiasK t)
    have h3 := Submodule.smul_mem _ (pr (sh (part (W.T i ^ e₁) (W.X i ^ c.A) a) (((3 * W.ι i : ℝ) : ℂ) + t * I))
        (sh (part (W.T i ^ e₁) (W.X i ^ c.A) a) (((3 * W.ι i : ℝ) : ℂ) + t * I)) ^ k)
      (mul_mem_compactLengthSpace W hM hB i (pow_mem W i hM hB hA r₁) (pow_mem W i hM hB hS' r₂))
    rw [← pow_add] at h3
    convert h3 using 1
    rw [hH]; funext g; simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hHmeas : Measurable fun x : ℝ × W.K => H x.1 x.2 := by
    rw [hH]
    exact ((((measurable_pairing_shift_shift hM hB (hpf _ _) (3 * W.ι i)).comp measurable_fst).pow_const k).mul
      ((measurable_lf_shift W i hM hB (hpf _ _) _).pow_const r₁)).mul
      (((measurable_lf_shift W i hM hB (hpf _ _) _).sub (meas_bias W c i hM hB (hpf _ _) _ o₀ hβmeas)).pow_const r₂)
  set MH : ℝ := (∑ p ∈ (hpf (W.T i ^ e₁) (W.X i ^ c.A)).toFinset, ‖part (W.T i ^ e₁) (W.X i ^ c.A) a p‖ *
      ‖part (W.T i ^ e₁) (W.X i ^ c.A) a (bar p)‖) ^ k *
    ((∑ p ∈ (hpf (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ))).toFinset, ‖part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a p‖) *
      (W.N + 1)) ^ r₁ *
    ((∑ p ∈ (hpf (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A)).toFinset, ‖part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a p‖) *
      (W.N + 1) + ∑ p ∈ (hpf (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A)).toFinset,
        ‖part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a p‖ * |Mb p|) ^ r₂ with hMH
  have hMH0 : 0 ≤ MH := by positivity
  have hHbd : ∀ t g, ‖H t g‖ ≤ MH := by
    intro t g
    have hu : 0 ≤ (((3 * W.ι i : ℝ) : ℂ) + t * I).re := by rw [hre]; linarith
    rw [hH]
    simp only [norm_mul, norm_pow]
    rw [hMH]
    gcongr
    · exact norm_pairing_shift_shift_le hM hB (hpf _ _) hu
    · exact norm_lf_shift_le W i hM hB (hpf _ _) hu g
    · refine (norm_sub_le _ _).trans (add_le_add (norm_lf_shift_le W i hM hB (hpf _ _) hu g) ?_)
      exact bias_bd W c i hM hB (hpf _ _) hu (o₀, g) (fun p => |Mb p|) fun p => (hMb p _).trans (le_abs_self _)
  have hXp : 0 < W.X i ^ (c.A : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [← hSw]
  refine le_trans (le_of_eq ?_) (hk.trans ?_)
  rotate_left
  · calc Kk * W.X i ^ (-(c.A : ℝ)) * W.nrm i 2 (cut (legSer W c i e₁ e₂ r₁ r₂ k) a (W.X i ^ (c.A - 1)))
        ≤ Kk * W.X i ^ (-(c.A : ℝ)) * (K₁ * W.X i ^ (c.A : ℝ)) := by gcongr
      _ = Kk * K₁ := by rw [Real.rpow_neg (by linarith)]; field_simp
  congr 2
  symm
  refine nu_congr W c i _ fun cf hcf => ?_
  have hcf' : ∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ |ξ.2.re| ≤ c.ϑ / 2 := fun ξ h =>
    ⟨(hcf ξ h).1, by rw [(hcf ξ h).2.1, abs_of_pos hι0]; exact hιϑ⟩
  have hJb : ∀ p, ‖W.J cf p‖ ≤ (2 * |KJ| * cf.length) * (nm p : ℝ) ^ (-c.ϑ / 2) := fun p =>
    (hKJ cf hcf' p).trans (mul_le_mul_of_nonneg_right (by gcongr; exact le_abs_self _) (by positivity))
  have hJs := summable_norm_sq_sh_J W c i hM hB hW (σ := W.ι i) (x := 3 * W.ι i / 2) (by linarith) hι0.le cf
    (fun ξ h => ⟨(hcf ξ h).1, (hcf ξ h).2.1⟩)
  set M₀ : ℝ := |Ka| + 2 * |KJ| * cf.length + MH with hM₀
  have hLJ : 0 ≤ 2 * |KJ| * (cf.length : ℝ) := by positivity
  have hKa0 := abs_nonneg Ka
  have hM₀a : |Ka| ≤ M₀ := by rw [hM₀]; linarith
  have hM₀J : 2 * |KJ| * (cf.length : ℝ) ≤ M₀ := by rw [hM₀]; linarith
  have hM₀H : MH ≤ M₀ := by rw [hM₀]; linarith
  rw [(hPf _).2.2.1]
  refine (congrArg (fun F => W.placewiseMean i F (W.J cf)) (funext fun g => ?_)).trans
    ((hMU i hT3 (W.X i ^ (c.A - 1)) (Lb ^ (r₁ + r₂)) M₀ (part 0 (W.T i ^ e₁) a) (W.J cf) H
      (pow_pos (by linarith) _) (one_le_pow₀ hLb1) (hpf _ _) (hpS _ _)
      (fun p => ((part_le _ _ _ _).trans (hKa' p)).trans (mul_le_mul_of_nonneg_right hM₀a (by positivity)))
      (fun p => (hJb p).trans (mul_le_mul_of_nonneg_right hM₀J (by positivity))) hJs hHmem hHmeas
      (fun t g => (hHbd t g).trans hM₀H)).trans ?_)
  · rw [hΓ, mul_one, hfz]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hH]
    ring
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hH]
    set u : ℂ := ((3 * W.ι i : ℝ) : ℂ) + t * I with hu_def
    set A1 := sh (part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a) u with hA1
    set AS := sh (part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a) u with hAS
    set A' := sh (part (W.T i ^ e₁) (W.X i ^ c.A) a) u with hA'
    have hu : 0 ≤ u.re := by rw [hu_def, hre]; linarith
    set MΘ : ℝ := 2 * |KJ| * cf.length + |Ka| with hMΘ
    have hKaΘ : |Ka| ≤ MΘ := by rw [hMΘ]; linarith
    have hΘb : ∀ p, ‖(W.J cf + sh (part 0 (W.T i ^ e₁) a) u) p‖ ≤ MΘ * (nm p : ℝ) ^ (-c.ϑ / 2) := fun p => by
      refine (norm_add_le _ _).trans ?_
      have h1 := hJb p
      have h2 := hshb 0 (W.T i ^ e₁) _ hu p
      rw [hMΘ, add_mul]; linarith
    have hΘs : Summable fun p => ‖sh (W.J cf + sh (part 0 (W.T i ^ e₁) a) u) (3 * W.ι i / 2 : ℝ) p‖ ^ 2 := by
      rw [sh_add]; exact summable_norm_sq_add hJs (summable_norm_sq_of_finite_support (sh_fin (sh_fin (hpf _ _) _) _))
    have hmemb : ∀ (s : Finset (Fin r₂)), ∀ b ∈ loL r₁ A1 AS s, (fun x => ∑' p, b p * W.x i p x) ∈ W.LenK i Lb := by
      intro s b hb
      simp only [loL, List.mem_append, List.mem_replicate, List.mem_map] at hb
      rcases hb with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
      · exact hlfmem _ _ hXh _
      · exact hlfmem _ _ le_rfl _
    have hmemS : ∀ (s : Finset (Fin r₂)), ∀ b ∈ laL AS s, (fun x => bias W c i e₂ b (o₀, x)) ∈ W.LenK i Lb := by
      intro s b hb
      simp only [laL, List.mem_map] at hb
      obtain ⟨-, -, rfl⟩ := hb
      exact hbiasK t
    have hcondS : ∀ (s : Finset (Fin r₂)), ∀ b ∈ laL AS s, (Function.support b).Finite ∧
        (∀ p, b p ≠ 0 → W.X i ^ (1 / 2 : ℝ) < nm p) ∧ (∀ p, pl p ∈ W.S → b p = 0) ∧
        ∀ p, ‖b p‖ ≤ MΘ * (nm p : ℝ) ^ (-c.ϑ / 2) := by
      intro s b hb
      simp only [laL, List.mem_map] at hb
      obtain ⟨-, -, rfl⟩ := hb
      exact ⟨sh_fin (hpf _ _) _, fun p hp => (part_ne (sh_ne hp)).1, hshS _ _ _,
        fun p => (hshb _ _ _ hu p).trans (mul_le_mul_of_nonneg_right hKaΘ (by positivity))⟩
    have hlen : ∀ s : Finset (Fin r₂), (loL r₁ A1 AS s).length + (laL AS s).length = r₁ + r₂ := by
      intro s
      simp only [loL, laL, List.length_append, List.length_replicate, List.length_map, Finset.length_sort]
      have h1 := Finset.card_compl s
      have h2 : s.card ≤ r₂ := by simpa using Finset.card_le_univ s
      simp only [Fintype.card_fin] at h1
      omega
    have hgm : ∀ s : Finset (Fin r₂), gL W i r₁ A1 AS s ∈ W.LenK i (Lb ^ (loL r₁ A1 AS s).length) :=
      fun s => list_prod_mem_lenK W i hM hB (fun (b : B.P → ℂ) (x : W.K) => ∑' p, b p * W.x i p x) hLb1 _ (hmemb s)
    have hkey := key W c i (e₂ := e₂) (o₀ := o₀) (cf := cf) (a₀ := sh (part 0 (W.T i ^ e₁) a) u) (a₁ := A1)
      (aS := AS) (P := pr A' A') (r₁ := r₁) (r₂ := r₂) (k := k) (l := Lb ^ (r₁ + r₂))
      (fun f hf f' hf' s => (hMeanStatement i _ (one_le_pow₀ hLb1) f hf).2.2.1 f' hf' s MΘ _ hΘb)
      (fun s => by
        have h3 := mul_mem_compactLengthSpace W hM hB i (hgm s)
          (list_prod_mem_lenK W i hM hB (fun (b : B.P → ℂ) (x : W.K) => bias W c i e₂ b (o₀, x)) hLb1 _ (hmemS s))
        rw [← pow_add, hlen s] at h3
        exact h3)
      (fun s => hAA i hT4 (laL AS s) o₀ (gL W i r₁ A1 AS s) _ MΘ _ (one_le_pow₀ hLb1) (hgm s) (hcondS s) hΘb hΘs)
      (fun gs hgs => hCE i hT5 _ cf gs (sh_fin (hpf _ _) _) hcf hgs) hΓ (hint fun _ => 1)
    linear_combination (((W.X i ^ (c.A - 1) : ℝ) : ℂ) ^ u * kk u) * hkey

end ArtinGaloisProofs.LegInsertion

theorem ArtinGalois.AuxiliaryFactorMean.iAsm_holds : ArtinGalois.AuxiliaryFactorMean.InsertionAssembly := ArtinGaloisProofs.LegInsertion.insertion_assembly
