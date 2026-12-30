import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.IrreducibleClasses
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneLocalComparison
open LocalCorrespondence (WD)
open Matrix

section tw
variable {x : LocalCorrespondence.LF}

theorem deg_open (x : LocalCorrespondence.LF) : IsOpen {w : x.W | LocalCorrespondence.LF.deg w = 0} := by
  have hc : Continuous (fun w : x.W => (w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).2) :=
    continuous_snd.comp continuous_subtype_val
  have : {w : x.W | LocalCorrespondence.LF.deg w = 0} = (fun w : x.W => (w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).2) ⁻¹' {1} := by
    ext w; simp [LocalCorrespondence.LF.deg]
  rw [this]; exact (isOpen_discrete _).preimage hc

theorem deg_one : LocalCorrespondence.LF.deg (1 : x.W) = 0 := by simp [LocalCorrespondence.LF.deg]

theorem nrm_mul (z : ℂ) (a b : x.W) : LocalCorrespondence.LF.nrm z (a * b) = LocalCorrespondence.LF.nrm z a * LocalCorrespondence.LF.nrm z b := by
  unfold LocalCorrespondence.LF.nrm
  rw [deg_mul, ← Complex.cpow_add _ _ (by exact_mod_cast q_ne x)]
  push_cast; ring_nf

theorem nrm_one (z : ℂ) : LocalCorrespondence.LF.nrm z (1 : x.W) = 1 := by simp [LocalCorrespondence.LF.nrm, deg_one]

theorem nrm_of_deg0 (z : ℂ) (a : x.W) (h : LocalCorrespondence.LF.deg a = 0) : LocalCorrespondence.LF.nrm z a = 1 := by simp [LocalCorrespondence.LF.nrm, h]

theorem nrm_add (z z' : ℂ) (a : x.W) : LocalCorrespondence.LF.nrm (z + z') a = LocalCorrespondence.LF.nrm z a * LocalCorrespondence.LF.nrm z' a := by
  unfold LocalCorrespondence.LF.nrm
  rw [← Complex.cpow_add _ _ (by exact_mod_cast q_ne x)]; ring_nf

theorem nrm_zero (a : x.W) : LocalCorrespondence.LF.nrm 0 a = 1 := by simp [LocalCorrespondence.LF.nrm]

theorem nrm_inv (z : ℂ) (a : x.W) : LocalCorrespondence.LF.nrm z a⁻¹ = LocalCorrespondence.LF.nrm (-z) a := by
  unfold LocalCorrespondence.LF.nrm; rw [deg_inv]; push_cast; ring_nf

def unramifiedNormCharacter (x : LocalCorrespondence.LF) (z : ℂ) : x.W →* ℂˣ where
  toFun w := Units.mk0 (LocalCorrespondence.LF.nrm z w) (nrm_ne z w)
  map_one' := by ext; simp [nrm_one]
  map_mul' a b := by ext; simp [nrm_mul]

theorem unramifiedNormCharacter_apply (z : ℂ) (w : x.W) : ((unramifiedNormCharacter x z w : ℂˣ) : ℂ) = LocalCorrespondence.LF.nrm z w := rfl

theorem isOpen_ker_unramifiedNormCharacter (z : ℂ) : IsOpen {w | unramifiedNormCharacter x z w = 1} := by
  rw [isOpen_iff_forall_mem_open]
  intro w0 hw0
  refine ⟨(fun u => w0 * u) '' {u | LocalCorrespondence.LF.deg u = 0}, ?_, (isOpenMap_mul_left w0) _ (deg_open x), ⟨1, deg_one, mul_one w0⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  simp only [Set.mem_setOf_eq] at hw0 ⊢
  rw [map_mul, hw0, one_mul]
  ext; simp [unramifiedNormCharacter_apply, nrm_of_deg0 z u hu]

def weilDeligneNormTwist {n : ℕ} (V : WD x n) (z : ℂ) : WD x n where
  ρ := { toFun := fun w => LocalCorrespondence.LF.nrm z w • V.ρ w
         map_one' := by simp [nrm_one]
         map_mul' := fun a b => by rw [map_mul, nrm_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]; ring_nf }
  N := V.N
  smooth := by
    rw [isOpen_iff_forall_mem_open]
    intro w0 hw0
    refine ⟨(fun u => w0 * u) '' ({u | V.ρ u = 1} ∩ {u | LocalCorrespondence.LF.deg u = 0}), ?_,
      (isOpenMap_mul_left w0) _ (V.smooth.inter (deg_open x)), ⟨1, ⟨by simp, deg_one⟩, mul_one w0⟩⟩
    rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
    simp only [Set.mem_setOf_eq, MonoidHom.coe_mk, OneHom.coe_mk] at hw0 hu1 ⊢
    rw [nrm_mul, map_mul, hu1, Matrix.mul_one, nrm_of_deg0 z u hu2, mul_one, hw0]
  nil := V.nil
  rel := fun w => by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Matrix.smul_mul, V.rel w, Matrix.mul_smul, smul_comm]
  ss := fun w => by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [show (LocalCorrespondence.LF.nrm z w • V.ρ w).mulVecLin = LocalCorrespondence.LF.nrm z w • (V.ρ w).mulVecLin by
      ext; simp [Matrix.smul_mulVec]]
    exact Module.End.IsSemisimple_smul _ (V.ss w)

theorem norm_twist_rho {n : ℕ} (V : WD x n) (z : ℂ) (w : x.W) : (weilDeligneNormTwist V z).ρ w = LocalCorrespondence.LF.nrm z w • V.ρ w := rfl
theorem norm_twist_monodromy {n : ℕ} (V : WD x n) (z : ℂ) : (weilDeligneNormTwist V z).N = V.N := rfl
theorem norm_twist_trace {n : ℕ} (V : WD x n) (z : ℂ) : (weilDeligneNormTwist V z).tr = fun w => LocalCorrespondence.LF.nrm z w * V.tr w := by
  funext w; simp [WD.tr, norm_twist_rho, Matrix.trace_smul]

theorem twJ_norm_twist {n : ℕ} (V : WD x n) (z : ℂ) : TwJ V (weilDeligneNormTwist V z) (LocalCorrespondence.LF.nrm z) :=
  ⟨1, 1, by simp, by simp, fun w => by simp [norm_twist_rho]⟩

theorem q_gt_one (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h0 := q_ne x
  by_contra h
  have : x.q = 1 := by omega
  unfold LocalCorrespondence.LF.q at this
  rw [Ideal.absNorm_eq_one_iff] at this
  exact x.v.isPrime.ne_top this

theorem entry_bound {n : ℕ} (A N B : Matrix (Fin n) (Fin n) ℂ) (C : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ C)
    (hB : ∀ i j, ‖B i j‖ ≤ C) (i j : Fin n) : ‖(A * N * B) i j‖ ≤ C ^ 2 * ∑ a, ∑ b, ‖N a b‖ := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hA i i)
  rw [Matrix.mul_apply]
  calc ‖∑ b, (A * N) i b * B b j‖ ≤ ∑ b, ‖(A * N) i b * B b j‖ := norm_sum_le _ _
    _ ≤ ∑ b, (∑ a, C * ‖N a b‖) * C := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [norm_mul, Matrix.mul_apply]
        refine mul_le_mul ?_ (hB b j) (norm_nonneg _) (Finset.sum_nonneg fun a _ => mul_nonneg hC (norm_nonneg _))
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA i a) (norm_nonneg _)
    _ = C ^ 2 * ∑ a, ∑ b, ‖N a b‖ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

theorem N_of_bdd {n : ℕ} (V : WD x n) (hB : ArtinGalois.ConverseMainTheoremsReduction.Bdd V) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) : V.N = 0 := by
  obtain ⟨C, hC⟩ := hB
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 1 ⟨0, hn⟩ ⟨0, hn⟩)
  have hq : (1 : ℝ) < x.q := by exact_mod_cast q_gt_one x
  have key : ∀ k : ℕ, V.N = ((x.q : ℂ) ^ (k : ℕ))⁻¹ • (V.ρ (Φ ^ k)⁻¹ * V.N * V.ρ (Φ ^ k)) := by
    intro k
    have hr := V.rel ((Φ ^ k)⁻¹)
    have hd : LocalCorrespondence.LF.deg ((Φ ^ k)⁻¹) = k := by
      rw [deg_inv]
      have : ∀ m : ℕ, LocalCorrespondence.LF.deg (Φ ^ m) = -(m : ℤ) := by
        intro m; induction m with
        | zero => simp [deg_one]
        | succ m ih => rw [pow_succ, deg_mul, ih, hΦ]; push_cast; ring
      rw [this]; ring
    have hn' : LocalCorrespondence.LF.nrm 1 ((Φ ^ k)⁻¹) = (x.q : ℂ) ^ (k : ℕ) := by
      simp [LocalCorrespondence.LF.nrm, hd]
    rw [hn'] at hr
    have hinv : V.ρ (Φ ^ k)⁻¹ * V.ρ (Φ ^ k) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hq0 : ((x.q : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast q_ne x)
    rw [hr, Matrix.smul_mul, Matrix.mul_assoc, hinv, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  set S : ℝ := ∑ i, ∑ j, ‖V.N i j‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hbound : ∀ k : ℕ, S ≤ ((x.q : ℝ) ^ k)⁻¹ * ((n : ℝ) ^ 2 * (C ^ 2 * S)) := by
    intro k
    have hqk : (0 : ℝ) < (x.q : ℝ) ^ k := pow_pos (by linarith) k
    have he : ∀ i j, ‖V.N i j‖ ≤ ((x.q : ℝ) ^ k)⁻¹ * (C ^ 2 * S) := by
      intro i j
      have := congrFun (congrFun (key k) i) j
      rw [this, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow]
      have hqn : ‖(x.q : ℂ)‖ = (x.q : ℝ) := by simp
      rw [hqn]
      exact mul_le_mul_of_nonneg_left (entry_bound _ _ _ C (hC _) (hC _) i j) (inv_nonneg.2 hqk.le)
    calc S ≤ ∑ i : Fin n, ∑ j : Fin n, ((x.q : ℝ) ^ k)⁻¹ * (C ^ 2 * S) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((n : ℝ) ^ 2 * C ^ 2 + 1) hq
  have hqk : (0 : ℝ) < (x.q : ℝ) ^ k := pow_pos (by linarith) k
  have h1 := hbound k
  have hS' : S = 0 := by
    by_contra hne
    have hpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hne)
    have : (x.q : ℝ) ^ k * S ≤ (n : ℝ) ^ 2 * (C ^ 2 * S) := by
      have := mul_le_mul_of_nonneg_left h1 hqk.le
      rwa [← mul_assoc, mul_inv_cancel₀ hqk.ne', one_mul] at this
    nlinarith
  ext i j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (V.N i j))).1 hS' i
    (Finset.mem_univ _)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => norm_nonneg (V.N i j))).1 this j (Finset.mem_univ _)
  simpa using this

end tw
end ArtinGaloisProofs.WeilDeligneLocalComparison
