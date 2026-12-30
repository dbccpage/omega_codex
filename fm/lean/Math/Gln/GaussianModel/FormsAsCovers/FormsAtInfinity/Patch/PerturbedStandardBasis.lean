import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.ApproximateValues
import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.SparseZeroCellAtoms

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.Entry Grand.𝔸 Filter Set Topology
open Grand.BallForms (gauss)
open Matrix hiding vec

variable {n j j' : ℕ} {c : Chain n} {b : BlurredBall n j}

theorem isBlurred_of_atoms (h : c.IsSmoothedChain b) {b' : BlurredBall n j'} (e : (Fin j' → ℚ) ≃ (Fin j → ℚ))
    (hq : b'.q' = b.q') (fin : ∀ t, b'.fin t = b.fin (e t))
    (pos : ∀ t : Fin j' → ℚ, (b'.pos fun i => t i) = b.pos fun i => e t i)
    (quad : ∀ t : Fin j' → ℚ, (b'.quad fun i => t i) = b.quad fun i => e t i) : c.IsSmoothedChain b' := by
  have (a : ℝ) : (b'.flow a).measure = (b.flow a).measure := by
    rw [BlurredBall.measure, BlurredBall.measure, ← Measure.sum_comp_equiv e]
    congr 1
    funext t
    simp only [Function.comp_apply, Chain.SmoothedBallAction.quad_flow, quad]
    change _ • (gauss (_ • b'.q')).map (fun v => vec (b'.pos _ + v) (b'.fin t)) = _
    rw [hq, pos, fin]; rfl
  obtain ⟨ρ, H⟩ := h.hidden
  exact ⟨h.z_pos, ρ, ⟨H.pos, hq ▸ H.ne_zero, H.mono, H.lower, by simpa only [this] using H.upto_sub, H.carried⟩, H.tendsto⟩

theorem quad_mul (q : Matrix (Fin j) (Fin j) ℝ) (A : Matrix (Fin j) (Fin j') ℝ) (t) :
    t ⬝ᵥ (Aᵀ * q * A) *ᵥ t = (A *ᵥ t) ⬝ᵥ q *ᵥ (A *ᵥ t) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem exists_rebase (h : c.IsSmoothedChain b) {γ : Matrix (Fin j) (Fin j) ℤ} (hγ : IsUnit γ) :
    ∃ b' : BlurredBall n j, c.IsSmoothedChain b' ∧ b'.q' = b.q' ∧ b'.g = b.g * γ.map (Int.cast : ℤ → ℝ) ∧
      b'.q = (γ.map (Int.cast : ℤ → ℝ))ᵀ * b.q * γ.map (Int.cast : ℤ → ℝ) ∧
      ∀ t, b'.fin t = b.fin (γ.map (Int.cast : ℤ → ℚ) *ᵥ t) := by
  have U (R : Type) [CommRing R] : IsUnit (γ.map (Int.cast : ℤ → R)) := hγ.map (Int.castRingHom R).mapMatrix
  let A := γ.map (Int.cast : ℤ → ℝ)
  have psd : (Aᵀ * b.q * A).PosSemidef := b.q_nonneg.conjTranspose_mul_mul_same A
  obtain ⟨k, hk⟩ := b.primitive
  obtain ⟨δ, hδ⟩ := (U Zhat).exists_left_inv
  let b' : BlurredBall n j := ⟨⟨b.g * A, Aᵀ * b.q * A, b.q', b.rank_le, psd, b.q'_nonneg,
    (BallForms.posDef_add_gram_iff psd).2 fun t h₁ h₂ => mulVec_injective_of_isUnit (U ℝ) <|
      (b.eq_zero_of_quad (t := A *ᵥ t) (by rwa [quad_mul] at h₁) (by simpa using h₂)).trans (by simp)⟩,
    b.gf * γ.map (Int.cast : ℤ → Zhat), δ * k, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc k, hk, Matrix.one_mul, hδ]⟩
  have fin (t) : b'.fin t = b.fin (γ.map (Int.cast : ℤ → ℚ) *ᵥ t) := by
    rw [b.fin_apply, b'.fin_apply, Matrix.map_mul, ← mulVec_mulVec]
    congr 1; funext i; simp [mulVec, dotProduct]
  have cast (t : Fin j → ℚ) : (fun i => ((γ.map (Int.cast : ℤ → ℚ) *ᵥ t) i : ℝ)) = A *ᵥ fun i => t i := by
    funext i; simp [A, mulVec, dotProduct]
  refine ⟨b', isBlurred_of_atoms h (.ofBijective (γ.map (Int.cast : ℤ → ℚ)).mulVec
    ⟨mulVec_injective_of_isUnit (U ℚ), mulVec_surjective_iff_isUnit.2 (U ℚ)⟩) rfl fin (fun t => ?_) (fun t => ?_),
    rfl, rfl, rfl, fin⟩
  · exact Eq.trans (by simp only [BallForms.pos_apply, mulVec_mulVec]; rfl) (congrArg b.pos (cast t)).symm
  · exact (quad_mul ..).trans (congrArg b.quad (cast t)).symm

theorem abs_le_of_diag {q : Matrix (Fin n) (Fin n) ℝ} (h : q.PosSemidef) {ε : ℝ} (l : ∀ i, q i i ≤ ε) (i k) :
    |q i k| ≤ ε := by
  have s : q k i = q i k := h.1.apply i k
  have a := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single k 1)
  have b := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single k 1)
  simp [mulVec_add, mulVec_sub, s] at a b
  rw [abs_le]; constructor <;> linarith [l i, l k]

variable (n) in
theorem exists_basis : ∃ ε > 0, ∀ {j : ℕ} {c : Chain n} {b : BlurredBall n j} (γ : Matrix (Fin j) (Fin n) ℤ) {θ : ℝ},
    c.IsSmoothedChain b → c.mirror.z ≤ 3 / 2 * c.z → 0 < θ → θ ^ 2 * b.q'.trace ≤ ε →
    (∀ i, (b.quad fun a => γ a i) ≤ θ ^ 2 * ε ∧ ‖(b.pos fun a => γ a i) - EuclideanSpace.single i 1‖ ≤ ε) →
    ∃ e : j = n, IsUnit (γ.submatrix (Fin.cast e.symm) id) := by
  let X := Fin n → Fin n → ℝ
  have : ∀ᶠ x : X × X × X in 𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ), 0, 0),
      (of x.1).det ≠ 0 ∧ (fromBlocks (of x.2.1) (of x.1)ᵀ (-of x.1) (of x.2.2)).det < 3 / 2 := by
    have c₁ : Continuous fun x : X × X × X => of x.1 := continuous_fst
    refine (c₁.matrix_det.continuousAt.eventually_ne ?_).and (((Continuous.matrix_fromBlocks
      (A := fun x : X × X × X => of x.2.1) (D := fun x => of x.2.2) continuous_snd.fst c₁.matrix_transpose c₁.neg
      continuous_snd.snd).matrix_det.tendsto _).eventually_lt_const ?_)
    · change (1 : Matrix (Fin n) (Fin n) ℝ).det ≠ 0; simp
    · change (fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ (-1) 0).det < _
      have := congrArg det (show fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ (-1) 0 * (fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ (-1) 0)ᵀ = 1 by
        simp [fromBlocks_transpose, fromBlocks_multiply])
      rw [det_mul, det_transpose, det_one] at this
      nlinarith
  obtain ⟨ε, hε, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 this
  refine ⟨ε, hε, fun {j c b} γ θ h hz hθ sp near => ?_⟩
  let A := γ.map (Int.cast : ℤ → ℝ)
  have le {x y : X} (h : ∀ i k, |x i k - y i k| ≤ ε) : dist x y ≤ ε :=
    (dist_pi_le_iff hε.le).2 fun i => (dist_pi_le_iff hε.le).2 (h i)
  obtain ⟨ne, lt⟩ := @H (b.g * A, (θ⁻¹ ^ 2 • (Aᵀ * b.q * A) : Matrix _ _ ℝ), (θ ^ 2 • b.q' : Matrix _ _ ℝ)) <| by
    refine max_le (le fun i k => ?_) (max_le (le fun i k => ?_) (le fun i k => ?_))
    · refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans (near k).2)
      simp [BallForms.pos_apply, mul_apply, mulVec, dotProduct, A, one_apply]
    · refine (congrArg _ (sub_zero _)).trans_le (abs_le_of_diag
        ((b.q_nonneg.conjTranspose_mul_mul_same A).smul (sq_nonneg θ⁻¹)) (fun i => ?_) i k)
      have := quad_mul b.q A (Pi.single i 1)
      simp only [mulVec_single_one, single_dotProduct, one_mul] at this
      rw [Matrix.smul_apply, smul_eq_mul, inv_pow, inv_mul_le_iff₀ (by positivity)]
      exact this.trans_le (near i).1
    · refine (congrArg _ (sub_zero _)).trans_le (abs_le_of_diag (b.q'_nonneg.smul (sq_nonneg θ)) (fun i => ?_) i k)
      grw [Matrix.smul_apply, smul_eq_mul, ← sp]
      gcongr
      exact Finset.single_le_sum (f := b.q'.diag) (fun _ _ => b.q'_nonneg.diag_nonneg) (Finset.mem_univ i)
  change (b.g * A).det ≠ 0 at ne
  obtain rfl : j = n := b.rank_le.antisymm <| by
    simpa using (rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 ne.isUnit)).ge.trans
      ((rank_mul_le_left ..).trans (rank_le_width b.g))
  refine ⟨rfl, (isUnit_iff_isUnit_det γ).2 ?_⟩
  let Q : Matrix (Fin j ⊕ Fin j) (Fin j ⊕ Fin j) ℝ := fromBlocks (θ⁻¹ • A) 0 0 (θ • 1)
  have hA : A.det = γ.det := ((Int.castRingHom ℝ).map_det γ).symm
  have hQ : Q.det = γ.det := by
    simp only [Q, det_fromBlocks_zero₂₁, det_smul, det_one, hA, inv_pow]; field_simp
  replace lt : (Qᵀ * b.block * Q).det < 3 / 2 := by
    convert lt using 2
    change _ = fromBlocks (θ⁻¹ ^ 2 • (Aᵀ * b.q * A)) (b.g * A)ᵀ (-(b.g * A)) (θ ^ 2 • b.q')
    simp [Q, BallForms.block, fromBlocks_transpose, fromBlocks_multiply, smul_smul, hθ.ne', sq]
  rw [det_mul, det_mul, det_transpose, hQ] at lt
  rw [det_mul, hA] at ne
  have p := h.det_pos
  have z := h.z_pos
  rw [h.mirror_z, div_le_iff₀ (sqrt_pos.2 p)] at hz
  have l : 2 / 3 ≤ √b.block.det := by nlinarith
  rw [le_sqrt' (by norm_num)] at l
  have : |(γ.det : ℝ)| < 2 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (γ.det : ℝ)]) two_pos.le
  have h₁ : |γ.det| < 2 := mod_cast this
  have h₂ : γ.det ≠ 0 := (Int.cast_ne_zero (α := ℝ)).1 (right_ne_zero_of_mul ne)
  rw [Int.isUnit_iff]; rw [abs_lt] at h₁; omega

end FormsAsCovers.Infinity.Patch
