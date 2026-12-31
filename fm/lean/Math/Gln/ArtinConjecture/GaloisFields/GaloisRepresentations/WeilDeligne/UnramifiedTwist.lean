import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
set_option autoImplicit false
open LocalCorrespondence
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneUnramifiedTwist
open LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF} {n m : ℕ}

def weilDegreeHom₁₃ (x : LocalCorrespondence.LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype

theorem deg_eq (w : x.W) : deg w = Multiplicative.toAdd (weilDegreeHom₁₃ x w) := rfl

theorem deg_mul (w w' : x.W) : deg (w * w') = deg w + deg w' := by
  simp [deg_eq, map_mul]

theorem deg_one : deg (1 : x.W) = 0 := by simp [deg_eq]

theorem deg_inv (w : x.W) : deg w⁻¹ = - deg w := by simp [deg_eq, map_inv]

theorem deg_pow (w : x.W) (k : ℕ) : deg (w ^ k) = k * deg w := by
  induction k with
  | zero => simp [deg_one]
  | succ k ih => rw [pow_succ, deg_mul, ih]; push_cast; ring

theorem deg_zpow (w : x.W) (k : ℤ) : deg (w ^ k) = k * deg w := by
  simp [deg_eq, map_zpow]

theorem continuous_deg : Continuous (fun w : x.W => deg w) := by unfold LocalCorrespondence.LF.deg; fun_prop

theorem isOpen_deg0 : IsOpen {w : x.W | deg w = 0} :=
  (isOpen_discrete ({0} : Set ℤ)).preimage continuous_deg

theorem isOpen_deg_ne_zero : IsOpen {w : x.W | deg w ≠ 0} :=
  (isOpen_discrete ({0}ᶜ : Set ℤ)).preimage continuous_deg

theorem isOpen_sub (ρ : x.W →* LocalCorrespondence.Mat n) (hρ : IsOpen {w | ρ w = 1}) (K : Subgroup x.W)
    (hK : ∀ w, ρ w = 1 → deg w = 0 → w ∈ K) : IsOpen (K : Set x.W) := by
  have h1 : IsOpen ((ρ.ker ⊓ (weilDegreeHom₁₃ x).ker : Subgroup x.W) : Set x.W) := by
    have : ((ρ.ker ⊓ (weilDegreeHom₁₃ x).ker : Subgroup x.W) : Set x.W) = {w | ρ w = 1} ∩ {w | deg w = 0} := by
      ext w; simp [MonoidHom.mem_ker, deg_eq]
    rw [this]; exact hρ.inter isOpen_deg0
  refine Subgroup.isOpen_mono ?_ h1
  intro w hw
  simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hw
  exact hK w hw.1 (by simp [deg_eq, hw.2])

theorem q_gt_one : 1 < x.q := by
  unfold LocalCorrespondence.LF.q
  have h0 : Ideal.absNorm x.v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  have h1 : Ideal.absNorm x.v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  omega

theorem residue_card_cast_ne_zero₂ : (x.q : ℂ) ≠ 0 := by
  have := q_gt_one (x := x); exact_mod_cast (by omega : x.q ≠ 0)

theorem nrm_mul (s : ℂ) (w w' : x.W) : nrm s (w * w') = nrm s w * nrm s w' := by
  unfold nrm; rw [deg_mul, ← Complex.cpow_add _ _ residue_card_cast_ne_zero₂]; push_cast; ring_nf

theorem nrm_add (s t : ℂ) (w : x.W) : nrm (s + t) w = nrm s w * nrm t w := by
  unfold nrm; rw [← Complex.cpow_add _ _ residue_card_cast_ne_zero₂]; ring_nf

theorem nrm_zero (w : x.W) : nrm 0 w = 1 := by simp [nrm]

theorem nrm_one' (s : ℂ) : nrm s (1 : x.W) = 1 := by simp [nrm, deg_one]

theorem nrm_deg0 (s : ℂ) (w : x.W) (h : deg w = 0) : nrm s w = 1 := by simp [nrm, h]

theorem nrm_ne (s : ℂ) (w : x.W) : nrm s w ≠ 0 := by
  unfold nrm; exact Complex.cpow_ne_zero_iff.2 (Or.inl residue_card_cast_ne_zero₂)

theorem nrm_neg_mul (s : ℂ) (w : x.W) : nrm (-s) w * nrm s w = 1 := by
  rw [← nrm_add]; simp [nrm_zero]

theorem norm_nrm (t : ℝ) (w : x.W) : ‖nrm (t : ℂ) w‖ = (x.q : ℝ) ^ ((deg w : ℝ) * t) := by
  unfold nrm
  have hq : (0 : ℝ) < x.q := by have := q_gt_one (x := x); exact_mod_cast (by omega : 0 < x.q)
  rw [show ((x.q : ℂ)) = ((x.q : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hq]
  simp

theorem mulVecLin_smul' (c : ℂ) (M : LocalCorrespondence.Mat n) : (c • M).mulVecLin = c • M.mulVecLin := by
  ext a i; simp [Matrix.mulVecLin_apply, Matrix.smul_mulVec]

def twρ (V : WD x n) (z : ℂ) : x.W →* LocalCorrespondence.Mat n where
  toFun w := nrm z w • V.ρ w
  map_one' := by simp [nrm_one']
  map_mul' w w' := by rw [map_mul, nrm_mul, smul_mul_smul_comm]

theorem twρ_apply (V : WD x n) (z : ℂ) (w : x.W) : twρ V z w = nrm z w • V.ρ w := rfl

def tw (V : WD x n) (z : ℂ) : WD x n where
  ρ := twρ V z
  N := V.N
  smooth := by
    refine isOpen_sub V.ρ V.smooth (twρ V z).ker ?_
    intro w h1 h2; simp [MonoidHom.mem_ker, twρ_apply, h1, nrm_deg0 z w h2]
  nil := V.nil
  rel w := by
    rw [twρ_apply, Matrix.smul_mul, V.rel w, Matrix.mul_smul, smul_comm]
  ss w := by
    rw [twρ_apply, mulVecLin_smul']
    exact Module.End.IsSemisimple_smul _ (V.ss w)

@[simp] theorem tw_ρ (V : WD x n) (z : ℂ) (w : x.W) : (tw V z).ρ w = nrm z w • V.ρ w := rfl
@[simp] theorem tw_N (V : WD x n) (z : ℂ) : (tw V z).N = V.N := rfl

theorem isSum_tw (V : WD x n) (z : ℂ) : WD.IsSum (fun _ : Unit => V) (fun _ => z) (tw V z) := by
  refine ⟨by simp, fun _ => 1, ?_, ?_⟩
  · apply eq_top_iff.2
    intro a _
    exact Submodule.mem_iSup_of_mem () ⟨a, by simp⟩
  · intro _; simp

end ArtinGaloisProofs.WeilDeligneUnramifiedTwist
