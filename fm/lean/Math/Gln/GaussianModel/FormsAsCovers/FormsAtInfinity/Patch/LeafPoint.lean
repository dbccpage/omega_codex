import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.GreenFunction
import Gln.GaussianModel.AllRanks.Values.Rank.PlanarChains

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.𝔸 Set Filter Topology
open Matrix hiding vec

variable {n k : ℕ} {K : Complexify n k} {c : Chain n} {b b' : BlurredBall n n} {ε : ℝ}

theorem exists_matrix {g : GL (Fin n) 𝔸} (e : b.measure.map (g.1 *ᵥ ·) = b'.measure) :
    ∃ Γ : Matrix (Fin n) (Fin n) ℚ, (∀ t, b'.fin (Γ *ᵥ t) = (finiteGL g).1 *ᵥ b.fin t) ∧
      b'.g * Γ.map Rat.cast = (realGL g).1 * b.g ∧ (Γ.map (Rat.cast : ℚ → ℝ))ᵀ * b'.q * Γ.map Rat.cast = b.q := by
  choose r F G Q using (Chain.Motion.exists_atom e).2
  obtain ⟨Γ, E⟩ : ∃ Γ : Matrix (Fin n) (Fin n) ℚ, ∀ t, Γ *ᵥ t = r t :=
    ⟨LinearMap.toMatrix' ⟨⟨r, fun _ _ => b'.injective_fin (by simp [F, mulVec_add])⟩,
      fun _ _ => b'.injective_fin (by simp [F, mulVec_smul])⟩, fun _ => LinearMap.toMatrix'_mulVec ..⟩
  have C (t : Fin n → ℚ) : (Γ.map (Rat.cast : ℚ → ℝ) *ᵥ fun i => t i) = fun i => (r t i : ℝ) := by
    ext; simp [← E, mulVec, dotProduct]
  refine ⟨Γ, fun t => by rw [E, F], ext_of_mulVec_single fun l => ?_,
    BallForms.eq_of_form_eq (b'.q_nonneg.conjTranspose_mul_mul_same _).1 b.q_nonneg.1 fun t => ?_⟩
  · rw [← cast_single, ← mulVec_mulVec, C, G, mulVec_mulVec]
  · have := Q fun i => t i
    rw [← C] at this
    simpa only [quad_mul, Rat.cast_intCast, BallForms.quad] using this

theorem fin_single_mem (b : BlurredBall n n) (i) : b.fin (Pi.single i 1) ∈ lattice (Fin n) 1 :=
  b.fin_mem_lattice.2 ⟨Pi.single i 1, by simp only [one_mul, int_single]⟩

theorem InPatch.eq_of_near (h : InPatch c ε b) (l : n * ε ≤ 2⁻¹) {Γ : Matrix (Fin n) (Fin n) ℚ} {A : Matrix (Fin n) (Fin n) ℤ}
    (int : ∀ i, b.fin (Γ *ᵥ Pi.single i 1) ∈ lattice (Fin n) 1)
    (near : ∀ i, ‖(WithLp.toLp 2 ((b.g * Γ.map Rat.cast - b.g * A.map Int.cast) *ᵥ Pi.single i 1) : Euc (Fin n))‖ < 2⁻¹) :
    Γ = A.map Int.cast := by
  ext a i
  obtain ⟨m, e⟩ := b.fin_mem_lattice.1 (int i)
  simp only [mulVec_single_one, funext_iff, col_apply, one_mul] at e
  suffices m - A.col i = 0 by simp [e, sub_eq_zero.1 this]
  by_contra ne
  refine (near i).not_ge ((h.half_le l ne).trans_eq ?_)
  rw [← mul_sub, ← mulVec_mulVec, BallForms.pos_apply]
  congr; ext; simp [e]

theorem InPatch.unique (h : InPatch c ε b) (h' : InPatch c ε b') (l : n * ε ≤ 5⁻¹) : b' = b := by
  have m : b.measure = b'.measure := h.1.measure_eq_of_G h'.1 rfl
  obtain ⟨Γ, F, G, Q⟩ := exists_matrix (g := 1) (b := b) (b' := b') (by simpa)
  simp only [map_one, Units.val_one, one_mulVec, Matrix.one_mul] at F G
  have hn : (1 : ℝ) ≤ n := mod_cast Nat.pos_of_ne_zero c.dim_ne_zero
  obtain rfl : Γ = 1 := (h'.eq_of_near (A := 1) (by linarith) (fun i => F _ ▸ fin_single_mem b i) fun i => by
    have := dist_triangle_right (b.pos (Pi.single i 1)) (b'.pos (Pi.single i 1)) (EuclideanSpace.single i 1)
    simp only [dist_eq_norm] at this
    grw [h.near, h'.near] at this
    rw [G, Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one, sub_mulVec]
    exact this.trans_lt (by nlinarith)).trans (by simp)
  simp only [one_mulVec] at F
  refine BlurredBall.ext (by simpa using G) (by simpa using Q) (Chain.SmoothedBallAction.exists_atom_eq m).1 ?_
  ext1 a i
  simpa [BlurredBall.fin_apply, mulVec, dotProduct, Pi.single_apply, apply_ite] using congrFun (F (Pi.single i 1)) a

def IsComplex (K : Complexify n k) (c : Chain n) : Prop := ∀ b : BlurredBall n n, c.IsSmoothedChain b →
  b.q.rank ≤ 2 ∧ b.q'.rank ≤ 2 ∧ ∃ g : GL (Fin n) 𝔸, g.1 = K.rot.map Int.cast ∧ b.measure.map (g.1 *ᵥ ·) = b.measure

theorem isComplex_of_fixed [HasField n] (fixed : c.IsFixed) (planar : c.IsPlanar) {i : (Fld n)ˣ} (hi : i ^ 4 = 1)
    {g : GL (Fin n) 𝔸} (e : (g⁻¹ * multGL n i * g).1 = K.rot.map Int.cast) : IsComplex K (g⁻¹ • c) := by
  intro b hb
  obtain ⟨b', hb', m, -⟩ := Chain.Motion.exists_isBlurred hb g
  rw [smul_inv_smul] at hb'
  generalize (g⁻¹ • c).G _ / _ = a at m
  replace m := (m (-a)).symm
  rw [neg_add_cancel, Chain.SmoothedBallAction.flow_zero] at m
  have comp (μ : Measure (Fin n → 𝔸)) (g h : GL (Fin n) 𝔸) : μ.map ((g * h).1 *ᵥ ·) = (μ.map (h.1 *ᵥ ·)).map (g.1 *ᵥ ·) := by
    rw [Measure.map_map (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))]; simp [Function.comp_def]
  have back : (b'.flow (-a)).measure.map (g⁻¹.1 *ᵥ ·) = b.measure := by rw [← m, ← comp]; simp
  obtain ⟨Γ, -, -, Q⟩ := exists_matrix m
  have zero : c.fieldAnomaly i = 0 := by simpa [zpow_ofNat, hi] using fixed.fieldAnomaly_zpow i 4
  refine ⟨?_, ?_, _, e, ?_⟩
  · grw [← Q, rank_mul_le_left, rank_mul_le_right, Chain.SmoothedBallAction.rank_flow]; exact planar.1 hb'
  · grw [(Chain.Motion.exists_atom back).1, rank_mul_le_left, rank_mul_le_right]
    change (exp _ • b'.q').rank ≤ 2
    grw [smul_eq_diagonal_mul, rank_mul_le_right]
    exact planar.2 hb' ((c.inTube_iff (.int 1)).2 ⟨0, by simp [c.times_of_z_pos _ hb'.z_pos], by simp [hb'.ball_eq]⟩)
  · rw [comp, comp, m, Chain.Motion.map_flow fixed hb', zero, neg_zero, zero_div, add_zero, back]

variable (K) in
theorem exists_leaf : ∃ ε > 0, ∀ {c : Chain n} {b}, IsComplex K c → InPatch c ε b → ∃ x, Represents K b.toBallForms x := by
  have : ∀ᶠ g : Fin n → Fin n → ℝ in 𝓝 (1 : Matrix (Fin n) (Fin n) ℝ), ∀ i,
      ‖(WithLp.toLp 2 ((K.J * of g - of g * K.J) *ᵥ Pi.single i 1) : Euc (Fin n))‖ < 2⁻¹ := eventually_all.2 fun i =>
    (Continuous.tendsto (f := fun g : Matrix (Fin n) (Fin n) ℝ =>
      ‖(WithLp.toLp 2 ((K.J * g - g * K.J) *ᵥ Pi.single i 1) : Euc (Fin n))‖) (by fun_prop) 1).eventually_lt_const
      (by rw [mul_one, one_mul, sub_self, zero_mulVec]; simp)
  obtain ⟨ε, hε, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 this
  refine ⟨min ε (2⁻¹ / (n + 1)), by positivity, fun {c b} hc h => ?_⟩
  obtain ⟨r, r', g, e, m⟩ := hc b h.1
  have R : (realGL g).1 = K.J := by change g.1.map Prod.fst = _; rw [e]; rfl
  have Z : (finiteGL g).1 = (K.rot.map (Int.cast : ℤ → Zhat)).map Zhat.subtype := by change g.1.map Prod.snd = _; rw [e]; rfl
  obtain ⟨Γ, F, G, Q⟩ := exists_matrix m
  have q' := (Chain.Motion.exists_atom m).1
  rw [R] at G q'
  have : Γ.map Rat.cast = K.J := by
    rw [h.eq_of_near (Γ := Γ) (A := K.rot) (by grw [min_le_right, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)
      (fun i => by rw [F, Z]; exact Chain.integral_mulVec_mem _ (fin_single_mem b i)) (G ▸ @H b.g ?_)]
    · ext; simp [Complexify.J]
    refine (dist_pi_le_iff hε.le).2 fun i => (dist_pi_le_iff hε.le).2 fun a =>
      le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans ((h.near a).trans (min_le_left ..)))
    simp [BallForms.pos_apply, one_apply, Real.dist_eq]
  rw [this] at G Q
  exact exists_represents K r r' G Q q'.symm

end FormsAsCovers.Infinity.Patch
