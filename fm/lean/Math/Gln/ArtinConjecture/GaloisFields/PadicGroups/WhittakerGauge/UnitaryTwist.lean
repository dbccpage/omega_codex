import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.AnnihilatingPolynomial
set_option autoImplicit false
open NumberField Matrix Filter
noncomputable section
namespace ArtinGaloisProofs.WhittakerGaugeRecursion
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem q_pos (x : LocalCorrespondence.LF) : (0 : ℝ) < x.q := by
  have := SymplecticTransfer.residueCard_pos₃ x.v
  exact this

theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  have := q_pos x
  exact_mod_cast this.ne'

theorem deg_mul (w w' : x.W) : deg (w * w') = deg w + deg w' := rfl

theorem nrm_mul (s : ℂ) (w w' : x.W) : nrm s (w * w') = nrm s w * nrm s w' := by
  unfold nrm; rw [deg_mul]; push_cast; rw [add_mul, Complex.cpow_add _ _ (q_ne x)]

theorem nrm_add (s s' : ℂ) (w : x.W) : nrm (s + s') w = nrm s w * nrm s' w := by
  unfold nrm; rw [mul_add, Complex.cpow_add _ _ (q_ne x)]

theorem norm_nrm_I (y : ℝ) (w : x.W) : ‖nrm ((y : ℂ) * Complex.I) w‖ = 1 := by
  unfold nrm
  rw [show (x.q : ℂ) = ((x.q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos (q_pos x)]
  simp

theorem nrm_ne (s : ℂ) (w : x.W) : nrm s w ≠ 0 := by
  unfold nrm; exact Complex.cpow_ne_zero_iff.2 (Or.inl (q_ne x))

def twρ (y : ℝ) {d : ℕ} (ρ : x.W →* Mat d) : x.W →* Mat d where
  toFun w := nrm ((y : ℂ) * Complex.I) w • ρ w
  map_one' := by simp [nrm, deg]
  map_mul' w w' := by rw [map_mul, nrm_mul, smul_mul_smul_comm]

theorem twρ_apply (y : ℝ) {d : ℕ} (ρ : x.W →* Mat d) (w : x.W) :
    twρ y ρ w = nrm ((y : ℂ) * Complex.I) w • ρ w := rfl

def weilDegreeHom₁₁ (x : LocalCorrespondence.LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype

theorem open_deg : IsOpen ((weilDegreeHom₁₁ x).ker : Set x.W) := by
  have hc : Continuous (weilDegreeHom₁₁ x) := continuous_snd.comp continuous_subtype_val
  have : ((weilDegreeHom₁₁ x).ker : Set x.W) = weilDegreeHom₁₁ x ⁻¹' {1} := by ext w; simp [MonoidHom.mem_ker]
  rw [this]; exact (isOpen_discrete _).preimage hc

def tw (y : ℝ) {d : ℕ} (V : WD x d) : WD x d where
  ρ := twρ y V.ρ
  N := V.N
  smooth := by
    have h0 : IsOpen ((V.ρ.ker ⊓ (weilDegreeHom₁₁ x).ker : Subgroup x.W) : Set x.W) := by
      have h1 : ((V.ρ.ker : Subgroup x.W) : Set x.W) = {w | V.ρ w = 1} := by ext w; simp [MonoidHom.mem_ker]
      rw [Subgroup.coe_inf, h1]; exact V.smooth.inter open_deg
    have hle : V.ρ.ker ⊓ (weilDegreeHom₁₁ x).ker ≤ (twρ y V.ρ).ker := fun w hw => by
      rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hw
      rw [MonoidHom.mem_ker, twρ_apply, hw.1]
      have : deg w = 0 := by
        have := hw.2; simp only [weilDegreeHom₁₁, MonoidHom.coe_comp, Function.comp_apply] at this
        exact congrArg Multiplicative.toAdd this
      simp [nrm, this]
    have := Subgroup.isOpen_mono hle h0
    have e : (((twρ y V.ρ).ker : Subgroup x.W) : Set x.W) = {w | twρ y V.ρ w = 1} := by ext w; simp [MonoidHom.mem_ker]
    rwa [e] at this
  nil := V.nil
  rel w := by
    rw [twρ_apply, smul_mul_assoc, V.rel, mul_smul_comm, smul_comm]
  ss w := by
    have : (twρ y V.ρ w).mulVecLin = nrm ((y : ℂ) * Complex.I) w • (V.ρ w).mulVecLin :=
      LinearMap.ext fun v => by simp [twρ_apply]
    rw [this]; exact Module.End.IsSemisimple_smul _ (V.ss w)


theorem tw_mulVec (y : ℝ) {d : ℕ} (V : WD x d) (w : x.W) (a : Fin d → ℂ) :
    (tw y V).ρ w *ᵥ a = nrm ((y : ℂ) * Complex.I) w • (V.ρ w *ᵥ a) := by
  show twρ y V.ρ w *ᵥ a = _
  rw [twρ_apply, Matrix.smul_mulVec]

theorem tw_irr (y : ℝ) {d : ℕ} {V : WD x d} (h : V.Irr) : (tw y V).Irr := by
  refine ⟨h.1, fun S hS => h.2 S fun w a ha => ?_⟩
  have := Submodule.smul_mem S (nrm ((y : ℂ) * Complex.I) w)⁻¹ (hS w a ha)
  rwa [tw_mulVec, smul_smul, inv_mul_cancel₀ (nrm_ne _ w), one_smul] at this

theorem isSpecial_twist (y : ℝ) {m d k : ℕ} {V : WD x m} {U : WD x d} (h : V.IsSpecialTwist k U) : (tw y V).IsSpecialTwist k (tw y U) := by
  obtain ⟨e, j, h1, h2⟩ := h
  refine ⟨e, j, h1, fun w => ?_⟩
  show twρ y U.ρ w * j = nrm (-(k : ℂ) / 2) w • (j * twρ y V.ρ w)
  rw [twρ_apply, twρ_apply, Matrix.smul_mul, h2, Matrix.mul_smul, smul_comm]

theorem ess_zero_twist (y : ℝ) {d : ℕ} {V : WD x d} (h : V.IsEssentiallyDiscreteParameter 0) : (tw y V).IsEssentiallyDiscreteParameter 0 := by
  obtain ⟨⟨m, k, V0, i0, s0⟩, hd⟩ := h
  refine ⟨⟨m, k, tw y V0, tw_irr y i0, isSpecial_twist y s0⟩, fun w => ?_⟩
  show ‖(twρ y V.ρ w).det‖ = _
  rw [twρ_apply, Matrix.det_smul, norm_mul, norm_pow, norm_nrm_I, one_pow, one_mul, hd w]

theorem sum_re {k : ℕ} {d : Fin k → ℕ} {V : ∀ i, WD x (d i)} {t : Fin k → ℂ} {U : WD x n}
    (h : WD.IsSum V t U) : WD.IsSum (fun i => tw (t i).im (V i)) (fun i => (((t i).re : ℝ) : ℂ)) U := by
  obtain ⟨e, j, h1, h2⟩ := h
  refine ⟨e, j, h1, fun i => ⟨(h2 i).1, fun w => ?_⟩⟩
  show U.ρ w * j i = nrm (((t i).re : ℝ) : ℂ) w • (j i * twρ (t i).im (V i).ρ w)
  rw [(h2 i).2 w, twρ_apply, Matrix.mul_smul, smul_smul, ← nrm_add, Complex.re_add_im]

end ArtinGaloisProofs.WhittakerGaugeRecursion
