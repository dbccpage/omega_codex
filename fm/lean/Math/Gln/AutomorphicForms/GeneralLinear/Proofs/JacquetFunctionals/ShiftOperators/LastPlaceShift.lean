import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.Basic
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.ExponentLoweringOperator
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastPlaceShiftOperator
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

def ccL (𝕜 : Type) [RCLike 𝕜] : 𝕜 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := cc
    map_add' := fun x y => by unfold cc; simp only [map_add]; push_cast; ring
    map_smul' := fun r x => by
      unfold cc
      simp only [RCLike.smul_re, RCLike.smul_im, RingHom.id_apply, Complex.real_smul]
      push_cast; ring }

def rw' (g₀ : GL (Fin (n + 1)) 𝕜) (j : Fin (n + 1)) (x : V 𝕜 (n + 1)) : 𝕜 := ∑ c, g₀.val (Fin.last n) c * x c j

lemma contDiff_rowEntry (g₀ : GL (Fin (n + 1)) 𝕜) (j : Fin (n + 1)) : ContDiff ℝ ω' (rw' g₀ j) :=
  ContDiff.sum fun c _ => contDiff_const.mul (contDiff_apply_apply ℝ 𝕜 c j)

lemma rw_eq (g₀ h : GL (Fin (n + 1)) 𝕜) (j : Fin (n + 1)) : (g₀ * h).val (Fin.last n) j = rw' g₀ j (vl h) := by
  rw [Units.val_mul, Matrix.mul_apply]; rfl

lemma Sm_vv₂ (j : Fin (n + 1)) : Sm (vv (𝕜 := 𝕜) (n := n) j) :=
  smooth_of_forall_exists_representative fun g₀ => ⟨fun x => cc (rw' g₀ j x), ((ccL 𝕜).contDiff.comp (contDiff_rowEntry g₀ j)).contDiffOn, fun h => by
    show cc ((g₀ * h).val (Fin.last n) j) = _
    rw [rw_eq]⟩

lemma contDiff_norm_sq_rclike : ContDiff ℝ ω' (fun z : 𝕜 => ‖z‖ ^ 2) := by
  have e : (fun z : 𝕜 => ‖z‖ ^ 2) = fun z : 𝕜 => RCLike.re z * RCLike.re z + RCLike.im z * RCLike.im z :=
    funext fun z => by rw [← RCLike.normSq_apply, RCLike.normSq_eq_def']
  rw [e]
  have h1 : ContDiff ℝ ω' (fun v : 𝕜 => RCLike.re v) := (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ω' (fun v : 𝕜 => RCLike.im v) := (RCLike.imCLM : 𝕜 →L[ℝ] ℝ).contDiff
  exact (h1.mul h1).add (h2.mul h2)

lemma rowNorm_pos (g : GL (Fin (n + 1)) 𝕜) : 0 < nv g := by
  unfold nv
  have hdet : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  by_contra hcon
  have h0 : ∑ k, ‖g.val (Fin.last n) k‖ ^ 2 = 0 := le_antisymm (not_lt.mp hcon) (Finset.sum_nonneg fun _ _ => by positivity)
  apply hdet
  apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last n)
  intro k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp h0 k (Finset.mem_univ k)
  exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp this)

lemma smooth_lastPlace_auxFunction (j : Fin (n + 1)) : Sm (ub (𝕜 := 𝕜) (n := n) j) := by
  refine smooth_of_forall_exists_representative fun g₀ => ⟨fun x => conj (cc (rw' g₀ j x)) * ((∑ k, ‖rw' g₀ k x‖ ^ 2 : ℝ) : ℂ)⁻¹, ?_, fun h => ?_⟩
  · refine ContDiffOn.mul (Complex.conjCLE.contDiff.comp ((ccL 𝕜).contDiff.comp (contDiff_rowEntry g₀ j))).contDiffOn ?_
    have hs : ContDiff ℝ ω' (fun x : V 𝕜 (n + 1) => ∑ k, ‖rw' g₀ k x‖ ^ 2) := ContDiff.sum fun k _ => contDiff_norm_sq_rclike.comp (contDiff_rowEntry g₀ k)
    have hs2 : ContDiff ℝ ω' (fun x : V 𝕜 (n + 1) => ((∑ k, ‖rw' g₀ k x‖ ^ 2 : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hs
    refine ContDiffOn.inv hs2.contDiffOn ?_
    intro x hx
    let h : GL (Fin (n + 1)) 𝕜 := ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)).unit
    have := rowNorm_pos (g₀ * h)
    unfold nv at this
    simp only [rw_eq] at this
    show ((∑ k, ‖rw' g₀ k x‖ ^ 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast this.ne'
  · show conj (cc ((g₀ * h).val (Fin.last n) j)) / ((∑ k, ‖(g₀ * h).val (Fin.last n) k‖ ^ 2 : ℝ) : ℂ) = _
    simp only [rw_eq]
    rw [div_eq_mul_inv]

lemma li_vv_eq_cc_mul_last (X : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (j : Fin (n + 1)) (g : GL (Fin (n + 1)) 𝕜) : li X (vv j) g = cc ((g.val * X) (Fin.last n) j) := by
  rw [lieDeriv_eq_deriv]
  have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 (curve1 g X) (Fin.last n)) j
  exact ((ccL 𝕜).hasFDerivAt.comp_hasDerivAt 0 h1).deriv

lemma ms (M : Matrix (Fin n) (Fin n) 𝕜) (a b i j : Fin n) (z : 𝕜) : (M * single a b z) i j = if b = j then M i a * z else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : b = j
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single a]
    · simp
    · intro c _ hc; simp [Matrix.single_apply, Ne.symm hc]
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun c _ => by simp [Matrix.single_apply, h]

lemma getD_ofFn {m : ℕ} (f : Fin m → CharacterEntry) (i : ℕ) (h : i < m) : (List.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]

lemma cc_ne (v : 𝕜) (hv : v ≠ 0) : cc v ≠ 0 := by
  intro h1
  unfold cc at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  exact hv (RCLike.ext (by simpa using hre) (by simpa using him))

lemma character_add₄ (x e : CharacterEntry) (t : 𝕜ˣ) : ArchimedeanWhittaker.ch (x + e) t = ArchimedeanWhittaker.ch x t * ArchimedeanWhittaker.ch e t := by
  unfold ArchimedeanWhittaker.ch
  have h0 : cc t.val / (‖t.val‖ : ℂ) ≠ 0 := div_ne_zero (cc_ne _ t.ne_zero) (by exact_mod_cast norm_ne_zero_iff.mpr t.ne_zero)
  rw [Prod.fst_add, Prod.snd_add, zpow_add₀ h0, add_mul, Complex.exp_add]; ring

lemma character_tau_apply (t : 𝕜ˣ) : ArchimedeanWhittaker.ch (tau 𝕜) t = cc t.val := by
  unfold ArchimedeanWhittaker.ch tau md
  have hn : (0 : ℝ) < ‖t.val‖ := norm_pos_iff.mpr t.ne_zero
  have hd : (dd 𝕜 : ℂ) ≠ 0 := by
    have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
    exact_mod_cast this.ne'
  have e : (1 / (dd 𝕜 : ℂ)) * ((Real.log (‖t.val‖ ^ dd 𝕜) : ℝ) : ℂ) = ((Real.log ‖t.val‖ : ℝ) : ℂ) := by
    rw [Real.log_pow]; push_cast; field_simp
  simp only [zpow_one]
  rw [e, ← Complex.ofReal_exp, Real.exp_log hn, div_mul_cancel₀]
  exact_mod_cast hn.ne'

lemma ch_neg_tau_eq_inv_cc (t : 𝕜ˣ) : ArchimedeanWhittaker.ch (-tau 𝕜) t = (cc t.val)⁻¹ := by
  have h := character_add₄ (tau 𝕜) (-tau 𝕜) t
  rw [add_neg_cancel, character_tau_apply] at h
  have h0 : ArchimedeanWhittaker.ch (0 : CharacterEntry) t = 1 := by simp [ArchimedeanWhittaker.ch]
  rw [h0] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

lemma last_row (y : GL (Fin (n + 1)) 𝕜) (t : Fin (n + 1) → 𝕜ˣ) (g : GL (Fin (n + 1)) 𝕜) (hy : Uni y) (b : Fin (n + 1)) :
    (y * dg t * g).val (Fin.last n) b = (t (Fin.last n)).val * g.val (Fin.last n) b := by
  have hb : ∀ c : Fin (n + 1), (y * dg t).val (Fin.last n) c = if c = Fin.last n then (t (Fin.last n)).val else 0 := by
    intro c
    have : (y * dg t).val (Fin.last n) c = y.val (Fin.last n) c * (t c).val := by
      rw [Units.val_mul]
      show (y.val * diagonal fun i => (t i).val) (Fin.last n) c = _
      rw [Matrix.mul_diagonal]
    rw [this, hy _ _ (Fin.le_last c)]
    by_cases hc : c = Fin.last n
    · subst hc; simp
    · simp [hc, Ne.symm hc]
  rw [Units.val_mul, Matrix.mul_apply]
  simp [hb]

lemma prod_sh (L : List CharacterEntry) (e : CharacterEntry) (t : Fin (n + 1) → 𝕜ˣ) :
    (∏ i : Fin (n + 1), ArchimedeanWhittaker.ch ((sh1 L n e).getD i 0) (t i) * mp (t i).val ((((n + 1 : ℕ) : ℂ) - 1) / 2 - i.val)) =
      ArchimedeanWhittaker.ch e (t (Fin.last n)) * ∏ i : Fin (n + 1), ArchimedeanWhittaker.ch (L.getD i 0) (t i) * mp (t i).val ((((n + 1 : ℕ) : ℂ) - 1) / 2 - i.val) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have h1 : ∀ i : Fin n, (sh1 L n e).getD (i.castSucc : Fin (n + 1)).val 0 = L.getD (i.castSucc : Fin (n + 1)).val 0 := by
    intro i
    unfold sh1
    rw [getD_ofFn _ _ (i.castSucc).2]
    have : ¬ (i : ℕ) = n := i.2.ne
    simp [this]
  have h2 : (sh1 L n e).getD (Fin.last n : Fin (n + 1)).val 0 = L.getD (Fin.last n : Fin (n + 1)).val 0 + e := by
    unfold sh1
    rw [getD_ofFn _ _ (Fin.last n).2]
    simp
  simp only [h1]
  rw [h2, character_add₄]; ring

theorem main : LieDerivativeRules → ArchimedeanWhittakerIntegrals.St_rc → PartitionOfUnityLeibnizRule := by
  intro hk1b hrc 𝕜 _ n f hf
  obtain ⟨hcc, -, -, hdd⟩ := hrc 𝕜
  have hI : (1 - I * cc (RCLike.I : 𝕜)) = (Module.finrank ℝ 𝕜 : ℂ) := by
    rcases hdd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hI0 : (RCLike.I : 𝕜) = 0 := by
        rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
        · exact h
        · rw [h2] at h; exact absurd h zero_ne_one
      have : Module.finrank ℝ 𝕜 = 1 := h1
      rw [hI0, this]; simp [cc]
    · have him : RCLike.im (RCLike.I : 𝕜) = 1 := by
        rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
        · obtain ⟨x, hx⟩ := h2.2 Complex.I
          have := congrArg Complex.im hx
          unfold cc at this
          simp [RCLike.im_eq_zero h] at this
        · exact h
      have : Module.finrank ℝ 𝕜 = 2 := h1
      rw [this]
      unfold cc
      rw [RCLike.I_re, him]
      push_cast
      ring_nf
      rw [Complex.I_sq]; ring
  have hd0 : (Module.finrank ℝ 𝕜 : ℂ) ≠ 0 := by
    have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
    exact_mod_cast this.ne'
  refine ⟨fun j => ⟨Sm_vv₂ j, smooth_lastPlace_auxFunction j⟩, ?_, ?_, ?_⟩
  · intro g
    have hn := rowNorm_pos g
    have e : ∀ j, vv j g * ub j g = ((‖g.val (Fin.last n) j‖ ^ 2 : ℝ) : ℂ) / (nv g : ℂ) := by
      intro j
      unfold ub vv
      rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, (hcc _ 0).2.2]
    simp only [e]
    rw [← Finset.sum_div, ← Complex.ofReal_sum]
    exact div_self (by exact_mod_cast hn.ne')
  · intro a b j
    funext g
    have L1 := congrFun (hk1b 𝕜 (n + 1) (vv j) f (Sm_vv₂ j) hf (single a b 1)).2.2.2.2 g
    have L2 := congrFun (hk1b 𝕜 (n + 1) (vv j) f (Sm_vv₂ j) hf (single a b RCLike.I)).2.2.2.2 g
    simp only [Pi.add_apply, Pi.mul_apply, li_vv_eq_cc_mul_last, ms] at L1 L2
    show (li (single a b 1) (vv j * f) g - I * li (single a b RCLike.I) (vv j * f) g) / (Module.finrank ℝ 𝕜 : ℂ) =
      (if b = j then vv a g * f g else 0) + vv j g * ((li (single a b 1) f g - I * li (single a b RCLike.I) f g) / (Module.finrank ℝ 𝕜 : ℂ))
    rw [L1, L2]
    by_cases hbj : b = j
    · simp only [hbj, if_true, mul_one, (hcc _ _).2.1]
      have : vv a g = cc (g.val (Fin.last n) a) := rfl
      rw [← this]
      field_simp
      rw [← hI]; ring
    · simp only [hbj, if_false]
      have : cc (0 : 𝕜) = 0 := by simp [cc]
      rw [this]
      field_simp
      ring
  · intro L hL j
    refine ⟨⟨smooth_mul_of_smooth (Sm_vv₂ j) hf, fun y t g hy => ?_⟩, ⟨smooth_mul_of_smooth (smooth_lastPlace_auxFunction j) hf, fun y t g hy => ?_⟩⟩
    · rw [prod_sh, character_tau_apply]
      beta_reduce
      rw [hL.2 y t g hy]
      unfold vv
      rw [last_row y t g hy, (hcc _ _).2.1]; ring
    · rw [prod_sh, ch_neg_tau_eq_inv_cc]
      beta_reduce
      rw [hL.2 y t g hy]
      have hu : ub j (y * dg t * g) = (cc (t (Fin.last n)).val)⁻¹ * ub j g := by
        unfold ub vv nv
        simp only [last_row y t g hy, (hcc _ _).2.1, norm_mul, mul_pow, map_mul]
        rw [← Finset.mul_sum]
        have hc := cc_ne _ (t (Fin.last n)).ne_zero
        have hn : ((‖(t (Fin.last n)).val‖ ^ 2 : ℝ) : ℂ) = cc (t (Fin.last n)).val * conj (cc (t (Fin.last n)).val) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (hcc _ 0).2.2]
        push_cast at hn ⊢
        rw [hn]
        have hc' : conj (cc (t (Fin.last n)).val) ≠ 0 := (map_ne_zero _).mpr hc
        field_simp
      rw [hu]; ring

end GeneralLinearForms.Proofs₂.LastPlaceShiftOperator
