import Gln.GaussianModel.AllRanks.Chart.Heights

noncomputable section

namespace Grand.HodgeSignConclusion

open Matrix Tube 𝔸 AtomicBall

variable {n M : ℕ} [NeZero M] {R : ℝ} {x y : Coord n} {N : Window}

theorem shapeLE_of_inverse (h : x.ShapeLE R) (v : y.Valid) (e : y.Q * x.Q = 1) : y.ShapeLE R := by
  have e' (t) : x.Q *ᵥ y.Q *ᵥ t = t := by rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
  have q (t) : quad x.Q (y.Q *ᵥ t) = quad y.Q t := by rw [quad, e', dotProduct_comm, quad]
  have key {a b : ℝ} (hb : 0 ≤ b) (l : a ^ 2 ≤ R * a * b) : a ≤ R * b := le_of_not_gt fun g => by nlinarith [mul_nonneg h.pos.le hb]
  refine ⟨v, h.one_le, fun t => key (v.nonneg t) ?_, fun t => key (dot_nonneg t) ?_⟩
  · have := dot_sq_le h.posDef.posSemidef t (y.Q *ᵥ t)
    rw [e', q] at this
    exact this.trans (mul_le_mul_of_nonneg_right (h.upper t) (v.nonneg t))
  · exact (dot_sq_le_dot t (y.Q *ᵥ t)).trans ((mul_le_mul_of_nonneg_left (h.lower _) (dot_nonneg t)).trans_eq (by rw [q, mul_comm]))

theorem Q_mul_Q {F F' : BallForms n n} (h : F'.blockᵀ * F.block = 1) : F'.Q * F.Q = 1 := by
  have s : F'.qᵀ = F'.q := F'.q_nonneg.1
  have s' : F'.q'ᵀ = F'.q' := F'.q'_nonneg.1
  simp only [BallForms.block, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj, s, s', transpose_neg, transpose_transpose] at h
  obtain ⟨a, b, c, d⟩ := h
  have u (F : BallForms n n) := (PosDef.one.add_posSemidef F.q'_nonneg).det_pos.ne'.isUnit
  have i := mul_nonsing_inv _ (u F)
  have i' := nonsing_inv_mul _ (u F')
  simp only [BallForms.Q, form]
  generalize (1 + F.q')⁻¹ = A at *
  generalize (1 + F'.q')⁻¹ = A' at *
  have k : F'.g * (F.q + F.gᵀ * A * F.g) = (1 + F'.q') * (A * F.g) := by
    linear_combination (norm := noncomm_ring) c + d * (A * F.g) - F'.q' * i * F.g
  linear_combination (norm := noncomm_ring) F'.gᵀ * A' * k + F'.gᵀ * i' * (A * F.g) + a + b * (A * F.g) + F'.gᵀ * i * F.g

theorem det_block_flow (F : BallForms n n) (a : ℝ) : (F.flow a).block.det = F.block.det := by
  let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks (Real.exp (-a) • 1) 0 0 (Real.exp a • 1)
  have e : (F.flow a).block = D * F.block * D := by simp [D, BallForms.block, BallForms.flow, fromBlocks_multiply, smul_smul, ← Real.exp_add, two_mul]
  have d : D.det = 1 := by simp [D, ← mul_pow, ← Real.exp_add]
  simp [e, d]

theorem det_block_sharp {F : BallForms n n} (q : F.q = 0) (q' : F.q' = 0) : F.block.det = F.Q.det := by
  have e : F.block = fromBlocks F.gᵀ 0 0 F.g * (fromBlocks 1 1 0 1 * fromBlocks 1 0 (-1) 1 * fromBlocks 1 1 0 1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
    simp [BallForms.block, q, q', fromBlocks_multiply]
  simp [e, BallForms.Q, form, q, q']

theorem meanMass_sharp {B : AtomicBall n N} (s : B.IsSharp) (r : B.rank = n) : B.meanMass = B.density := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  obtain rfl : j = n := r
  rw [meanMass_ball, density_ball, det_block_sharp s.1 s.2, Coord.density, BallForms.coords_Q, div_eq_mul_inv]

theorem sqrt_det_block_le {F : BallForms n n} (h : F.coords.HeightLE R) : √F.block.det ≤ (n + n).factorial * (2 * R) ^ (n + n) := by
  have e (i j) : |F.block i j| ≤ 2 * R := by
    refine le_trans ?_ h.norm_le
    rcases i with i | i <;> rcases j with j | j
    exacts [by simpa [BallForms.block] using F.coords.abs_q_le i j, by simpa [BallForms.block] using F.coords.abs_g_le j i,
      by simpa [BallForms.block] using F.coords.abs_g_le i j, by simpa [BallForms.block] using F.coords.abs_q'_le i j]
  have d : |F.block.det| ≤ (n + n).factorial * (2 * R) ^ (n + n) := by simpa using Matrix.det_le (abv := AbsoluteValue.abs) e
  have o : 1 ≤ (n + n).factorial * (2 * R) ^ (n + n) :=
    one_le_mul_of_one_le_of_one_le (mod_cast Nat.factorial_pos _) (one_le_pow₀ (by linarith [h.one_le]))
  exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [le_abs_self F.block.det]⟩

theorem flow_le_of_blur {s : ℝ} {w} (h : x.ShapeLE R) (b : w ⬝ᵥ w < quad x.q' w) (hs : 1 ≤ s) (l : ∀ t, t ⬝ᵥ t ≤ R * quad (x.flow s).Q t) : s ≤ 2 * R ^ 2 := by
  obtain ⟨t, v, t0, e, hv⟩ : ∃ t v, t ≠ 0 ∧ x.g *ᵥ t = x.q' *ᵥ v ∧ v ⬝ᵥ v ≤ quad x.q' v := by
    by_cases d : x.g.det = 0
    · obtain ⟨t, a, e⟩ := exists_mulVec_eq_zero_iff.2 d
      exact ⟨t, 0, a, by simpa, by simp⟩
    obtain ⟨t, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (Ne.isUnit d)) (x.q' *ᵥ w)
    exact ⟨t, w, fun z => (dot_nonneg w).not_gt (by simpa [quad, ← e, z] using b), e, b.le⟩
  have s0 : 0 < s := by linarith
  have a := le_quad_form x.g x.q h.q' t ((2 : ℝ)⁻¹ • v)
  rw [e, quad_smul_vec, smul_dotProduct, smul_dotProduct, dotProduct_smul, ← quad] at a
  have c := quad_form_le x.g (s⁻¹ • x.q) (h.q'.smul s0.le) t (s⁻¹ • v)
  rw [smul_mulVec, mulVec_smul, smul_inv_smul₀ s0.ne', e, sub_self, zero_dotProduct, quad_smul, quad_smul, quad_smul_vec] at c
  have c' : s * quad (x.flow s).Q t ≤ quad x.q t + quad x.q' v := by
    rw [Coord.Q, Coord.g_flow, Coord.q_flow, Coord.q'_flow]
    exact (mul_le_mul_of_nonneg_left c s0.le).trans_eq (by field_simp; ring)
  have u : s * quad (x.flow s).Q t ≤ 2 * R * (t ⬝ᵥ t) := by
    have := h.upper t
    simp only [smul_eq_mul] at a
    rw [Coord.Q] at this
    linarith [quad_nonneg h.q t]
  have p : 0 < t ⬝ᵥ t := by simpa using quad_pos PosDef.one t0
  exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left (l t) s0.le, mul_le_mul_of_nonneg_left u h.pos.le]) p

def Orth (ξ x : (Window.sym M).Point n) : Prop := ∃ k : ℤ, (M : ℝ) ^ 2 * (ξ.1 ⬝ᵥ x.1) = k ∧ ξ.2 ⬝ᵥ x.2 = k

theorem psi_eq_one_iff {ξ x : (Window.sym M).Point n} : psi ((Window.sym M).point ξ ⬝ᵥ (Window.sym M).point x) = 1 ↔ Orth ξ x := by
  have M0 : (M : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨s, e, r⟩ : ∃ s : ℤ, ((Window.sym M).point ξ ⬝ᵥ (Window.sym M).point x).2 = algebraMap ℚ 𝔸f (s / M ^ 2) ∧ ξ.2 ⬝ᵥ x.2 = s := by
    refine ⟨∑ i, (ξ.2 i).val * (x.2 i).val, ?_, by simp [dotProduct]⟩
    simp only [dotProduct, Prod.snd_sum, Prod.snd_mul, Window.point, vec_apply, Window.lift, Test.cellPoint, ratToFinite_apply, ← map_mul, ← map_sum,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_div]
    congr 2 with i; ring
  have f : ((Window.sym M).point ξ ⬝ᵥ (Window.sym M).point x).1 = ξ.1 ⬝ᵥ x.1 := by simp [dotProduct, Prod.fst_sum, Window.point]
  rw [psi_eq (q := s / M ^ 2) (by rw [e, sub_self]; exact zero_mem _), fourierChar_eq_one, f, Orth, r]
  push_cast
  constructor
  · rintro ⟨m, h⟩
    exact ⟨s + M ^ 2 * m, by push_cast; rw [h]; field_simp; ring, (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 ⟨m, by simp⟩⟩
  · rintro ⟨k, a, b⟩
    obtain ⟨m, h⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 b
    have h : (k : ℝ) - s = M ^ 2 * m := mod_cast h
    exact ⟨m, by field_simp; linarith⟩

def annihilator (L : AddSubgroup ((Window.sym M).Point n)) : AddSubgroup ((Window.sym M).Point n) where
  carrier := {ξ | ∀ x ∈ L, Orth ξ x}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' h h' x m := by
    obtain ⟨k, a, b⟩ := h x m
    obtain ⟨k', a', b'⟩ := h' x m
    exact ⟨k + k', by simp [mul_add, a, b, a', b']⟩
  neg_mem' h x m := by
    obtain ⟨k, a, b⟩ := h x m
    exact ⟨-k, by simp [a, b]⟩

def dual (B : AtomicBall n (.sym M)) : AtomicBall n (.sym M) := .sharp (annihilator B.points)

theorem mem_points {f : FramedBall n N n} {x} : x ∈ f.ball.points ↔
    ∃ t : Fin n → ℤ, x.1.ofLp = (N.den : ℝ)⁻¹ • f.g *ᵥ pt t ∧ x.2 - f.cell *ᵥ (fun i => (t i : ZMod N.size)) ∈ f.tors := by
  rw [← f.ball_coords, Datum.points_ball _ f.proper]
  exact ⟨by rintro ⟨p, h, rfl⟩; exact ⟨p.1, by simp, h⟩, fun ⟨t, a, b⟩ => ⟨(t, x.2), b, by rw [Datum.point_apply, BallForms.coords_g, ← a]⟩⟩

theorem dual_ball {f f' : FramedBall n (.sym M) n} (s : f'.ball.IsSharp) (t : f.tors = ⊥) (t' : f'.tors = ⊥) (g : f'.gᵀ * f.g = 1) (k : f'.cellᵀ * f.cell = 1) :
    dual f.ball = f'.ball := by
  have M0 : (M : ℝ) ≠ 0 := NeZero.ne _
  have dot {K : Type} [CommRing K] {A B : Matrix (Fin n) (Fin n) K} (h : Aᵀ * B = 1) (u v) : (A *ᵥ u) ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ v := by
    rw [dotProduct_mulVec, vecMul_mulVec, h, vecMul_one]
  have solve {K : Type} [CommRing K] {A B : Matrix (Fin n) (Fin n) K} (h : Aᵀ * B = 1) {u v} (e : ∀ i, u ⬝ᵥ B.col i = v i) : u = A *ᵥ v := by
    rw [← show u ᵥ* B = v from funext e, ← vecMul_transpose, vecMul_vecMul, mul_eq_one_comm.1 h, vecMul_one]
  rw [dual, ← s.sharp_points]
  congr 1 with ξ
  refine ⟨fun h => ?_, fun h x m => ?_⟩
  · choose u a b using fun i => h (WithLp.toLp 2 ((M : ℝ)⁻¹ • f.g.col i), f.cell.col i)
      (mem_points.2 ⟨Pi.single i 1, by simp, by rw [t, AddSubgroup.mem_bot]; ext j; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    refine mem_points.2 ⟨u, ?_, by simp [← solve k b]⟩
    rw [← mulVec_smul]
    exact solve g fun i => by simp [← a]; field_simp
  · simp only [mem_points, t, t', AddSubgroup.mem_bot, sub_eq_zero] at h m
    obtain ⟨u, a, b⟩ := h
    obtain ⟨v, a', b'⟩ := m
    refine ⟨u ⬝ᵥ v, ?_, by rw [b, b', dot k]; simp [dotProduct]⟩
    rw [a, a', smul_dotProduct, dotProduct_smul, dot g]
    simp [dotProduct]; field_simp

theorem minima_dual {B B' : AtomicBall n (.sym M)} (s : B.IsSharp) (s' : B'.IsSharp) (e : B'.points = annihilator B.points) (h : B.ShapeLE R) :
    B'.Spaced R ∧ B'.Spans (M ^ 4 * R) := by
  have M0 : (M : ℝ) ≠ 0 := NeZero.ne _
  have MM : (M : ZMod (M ^ 2)) ^ 2 = 0 := mod_cast ZMod.natCast_self (M ^ 2)
  obtain ⟨f, rfl, h⟩ := h
  have Q : f.Q = f.gᵀ * f.g := by simp [BallForms.Q, form, (isSharp_ball f).1 s]
  have u : IsUnit f.g.det := by simpa [Q] using f.Q_posDef.det_pos.ne'
  have inv : f.g⁻¹ * f.g⁻¹ᵀ * f.Q = 1 := by
    rw [Q, Matrix.mul_assoc, ← Matrix.mul_assoc f.g⁻¹ᵀ, ← transpose_mul, mul_nonsing_inv _ u, transpose_one, Matrix.one_mul, nonsing_inv_mul _ u]
  let f₀ : FramedBall n (.sym M) n := ⟨⟨f.g⁻¹ᵀ, 0, 0, le_rfl, .zero, .zero, by simpa [inv_eq_left_inv inv] using f.Q_posDef.inv⟩, ⊥, 0⟩
  have s₀ : f₀.ball.IsSharp := (isSharp_ball f₀).2 ⟨rfl, rfl⟩
  have h₀ : f₀.ball.ShapeLE R := ⟨f₀, rfl, shapeLE_of_inverse h f₀.proper.toValid (by simp only [BallForms.coords_Q, ← inv]; simp [f₀, BallForms.Q, form])⟩
  constructor
  · refine ((s'.embeds s₀ one_ne_zero fun ξ m => ?_).spaced h.pos.le h₀.spaced).mono (by simp [M0])
    rw [e] at m
    choose k a b using fun i => m (WithLp.toLp 2 ((M : ℝ) • f.g.col i), 0)
      (mem_points.2 ⟨(M : ℤ) ^ 2 • Pi.single i 1, by rw [pt_smul, mulVec_smul, smul_smul]; simp [sq, M0], by simp [MM, ← Pi.zero_def]⟩)
    choose t b using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((b i).symm.trans (dotProduct_zero _))
    have : pt t = (M : ℝ) • ξ.1 ᵥ* f.g := funext fun i => mul_left_cancel₀ (pow_ne_zero 2 M0) (by simpa [b] using! (a i).symm)
    refine ⟨(ξ.1, 0), mem_points.2 ⟨t, ?_, by simp [f₀]⟩, by simp⟩
    simp [f₀, this, mulVec_transpose, smul_vecMul, mul_nonsing_inv _ u, M0]
  · refine ((s₀.embeds s' (pow_ne_zero 2 M0) fun ξ m => ⟨(_, 0), ?_, rfl⟩).spans (sq_nonneg _) h₀.spans).mono (by simp [M0, ← pow_mul])
    rw [e]
    intro x m'
    obtain ⟨t, a, -⟩ := mem_points.1 m
    obtain ⟨v, b, -⟩ := mem_points.1 m'
    refine ⟨M ^ 2 * (t ⬝ᵥ v), ?_, by simp [MM]⟩
    simp only [WithLp.ofLp_smul, a, b, smul_dotProduct, dotProduct_smul]
    rw [dotProduct_mulVec, vecMul_mulVec, transpose_transpose, nonsing_inv_mul _ u, vecMul_one]
    simp [dotProduct]; field_simp; simp

end Grand.HodgeSignConclusion
