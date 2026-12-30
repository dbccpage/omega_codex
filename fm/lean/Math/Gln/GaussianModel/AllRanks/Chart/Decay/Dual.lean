import Gln.GaussianModel.AllRanks.Chart.Decay.DistantAtoms
import Gln.GaussianModel.AllRanks.HodgeSign.ReflectedHalves

noncomputable section

namespace Grand

open MeasureTheory Matrix Tube Limit AtomicBall

variable {n M : ℕ} [NeZero M] {N N' : Window} {c : Chain n} {T t : ℝ} {x : Coord n} {φ : Euc (Fin n) → ℝ}

namespace Tube

theorem block_turn (F : BallForms n n) (γ) : (F.turn γ).block = (fromBlocks (ofInt γ.1) 0 0 1)ᵀ * F.block * fromBlocks (ofInt γ.1) 0 0 1 := by
  simp [BallForms.block, BallForms.turn, fromBlocks_transpose, fromBlocks_multiply]

theorem dualMass_ball (f : FramedBall n N n) (φ) : f.ball.dualMass φ = f.ball.meanMass * ∫ v, φ v ∂BallForms.gauss f.block⁻¹.toBlocks₂₂ᵀ := by
  suffices ∀ j (f' : FramedBall n N j), f'.ball = f.ball → f'.block⁻¹.toBlocks₂₂ = f.block⁻¹.toBlocks₂₂ by
    rw [dualMass, this _ _ f.ball.exists_frame.choose_spec.choose_spec]
  intro j f' h
  obtain rfl : j = n := by simpa using congrArg AtomicBall.rank h
  obtain ⟨γ, e, -⟩ := FramedBall.exists_turn h.symm
  have : (fromBlocks (ofInt γ.1) 0 0 (1 : Matrix (Fin j) (Fin j) ℝ))⁻¹ = fromBlocks (ofInt γ⁻¹.1) 0 0 1 :=
    inv_eq_left_inv (by rw [fromBlocks_multiply, ← ofInt_mul, Units.inv_mul]; simp)
  rw [e, block_turn, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, this]
  conv_lhs => rw [← fromBlocks_toBlocks f.block⁻¹]
  simp [fromBlocks_transpose, fromBlocks_multiply]

theorem dualMass_of_block {f : FramedBall n N n} {F : BallForms n n} (h : F.blockᵀ * f.block = 1) (φ) :
    f.ball.dualMass φ = f.ball.meanMass * ∫ v, φ v ∂BallForms.gauss F.q' := by rw [dualMass_ball, inv_eq_left_inv h]; rfl

theorem exists_block {F : BallForms n n} (q : F.q = 0) (q' : F.q' = 0) : ∃ G : BallForms n n, G.q = 0 ∧ G.q' = 0 ∧ G.gᵀ * F.g = 1 ∧ G.blockᵀ * F.block = 1 := by
  have u : IsUnit F.g.det := by simpa [q] using F.posDef.det_pos.ne'
  refine ⟨⟨F.g⁻¹ᵀ, 0, 0, le_rfl, .zero, .zero, ?_⟩, rfl, rfl, nonsing_inv_mul _ u, ?_⟩
  · simpa using PosDef.one.conjTranspose_mul_mul_same (B := F.g⁻¹ᵀ) (mulVec_injective_of_isUnit (by simpa [isUnit_iff_isUnit_det] using u))
  · simp [BallForms.block, q, q', fromBlocks_transpose, fromBlocks_multiply, ← transpose_mul, nonsing_inv_mul _ u, mul_nonsing_inv _ u]

theorem dualMass_sharp {B : AtomicBall n N} (s : B.IsSharp) (r : B.rank = n) (φ) : B.dualMass φ = B.density * φ 0 := by
  rw [← HodgeSignConclusion.meanMass_sharp s r]
  obtain ⟨d, x, -, rfl⟩ := exists_datum r
  obtain ⟨G, -, q, -, e⟩ := exists_block ((isSharp_ball _).1 s).1 ((isSharp_ball _).1 s).2
  simp [Datum.ball, dualMass_of_block e, q]

theorem dualMass_flip (m : t ∈ c.fullTimes M) (φ) :
    (c.ball (.sym M) t).dualMass φ = (c.ball (.sym M) t).meanMass * (c.mirror.ball (.sym M) (c.flip M t)).zeroMass φ := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · rw [zeroMass_sharp (HodgeSignConclusion.isSharp_flip s m), dualMass_sharp (isSharp_of_z s ..) (HodgeSignConclusion.rank_of_full m), HodgeSignConclusion.meanMass_sharp (isSharp_of_z s ..) (HodgeSignConclusion.rank_of_full m)]
  obtain ⟨b, k⟩ := HodgeSignConclusion.exists_blurred (HodgeSignConclusion.inTube_of_full m) s
  obtain ⟨b', k', -, e⟩ := k.exists_mirror
  rw [k.ball_eq, k'.ball_eq, k.flip_eq M, ← k.flip_eq 1, zeroMass, q'_ball]
  exact dualMass_of_block (f := (b.flow (t / c.z)).frame _) (e t) φ

theorem quad_inv_le {A B : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} (a : A.PosDef) (b : B.PosDef) (k : 0 < κ) (h : ∀ t, quad B t ≤ κ * quad A t) (η) :
    quad A⁻¹ η ≤ κ * quad B⁻¹ η := by
  have e {A : Matrix (Fin n) (Fin n) ℝ} (a : A.PosDef) : A *ᵥ A⁻¹ *ᵥ η = η := by rw [mulVec_mulVec, mul_nonsing_inv _ a.det_pos.ne'.isUnit, one_mulVec]
  have u := two_mul_dot_le b.posSemidef (A⁻¹ *ᵥ η) (κ • B⁻¹ *ᵥ η)
  have v := h (A⁻¹ *ᵥ η)
  simp only [quad_smul_vec, mulVec_smul, dotProduct_smul, smul_eq_mul] at u
  simp only [quad, e a, e b, dotProduct_comm _ η] at u v ⊢
  exact le_of_mul_le_mul_left (by linarith) k

variable (n) in
theorem exists_meanMass_le : ∃ C : ℕ, ∀ {M} [NeZero M] (c : Chain n), ∀ᵐ t, t ∈ c.fullTimes M → ∀ R, (c.ball (.sym M) t).ShapeLE R → (Window.sym M).size ≤ R →
    (c.ball (.sym M) t).meanMass * HodgeSignConclusion.bellMass (c.mirror.ball (.sym M) (c.flip M t)).q' ≤ big R ^ C := by
  obtain ⟨θ, l, h⟩ := HodgeSignConclusion.exists_wide n
  obtain ⟨k, C, hC⟩ := HodgeSignConclusion.mass_le n
  obtain ⟨D, hD⟩ := Bounded.exists_le (R := fun R : ℝ => R) (b := fun R => max (R ^ n * R ^ n) (2 * (big R ^ C * θ.mirror.mirror.seminorm k)))
    (by have := Bounded.self (R := fun T : ℝ => T); bounded)
  refine ⟨D, fun {M} _ c => (c.mass_flip M).mono fun t e m R a b => le_trans ?_ (hD R)⟩
  have p := HodgeSignConclusion.meanMass_nonneg (c.ball (.sym M) t)
  rcases c.z_nonneg.eq_or_lt' with s | s
  · exact le_max_of_le_left ((mul_le_of_le_one_right p (bellMass_le_one _)).trans ((HodgeSignConclusion.meanMass_sharp (isSharp_of_z s ..) a.rank_eq).trans_le (a.density_le b)))
  have z := mirror_z_pos (HodgeSignConclusion.inTube_of_full m) s
  have u := mul_le_mul_of_nonneg_left (h z M (c.flip M t)) p
  have d := ((Test.level_mirror_dvd _).trans ((Test.level_mirror_dvd _).trans l)).trans (one_dvd M)
  rw [mul_left_comm, ← e m, c.mass_eq_ball (.sym M) m.1 (Window.fits_of_level d d)] at u
  obtain ⟨j, b', k'⟩ := c.mirror.exists_isBlurred z
  simp only [Entry.blur, k'.ball_eq, q'_ball, BlurredBall.frame] at u ⊢
  have v := le_of_abs_le ((le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.2 (by simp))).trans (hC a.spaced b θ.mirror.mirror))
  exact le_max_of_le_right (by linarith)

end Tube

namespace Chart

def Misses (U : Chart n N) (T : ℝ) (ψ : (Fin n → 𝔸) → ℝ) : Prop :=
  ∀ t ≠ 0, quad U.box.center.Q ((N.den : ℝ)⁻¹ • pt t) < T → ∀ u, ψ (N.point (u, U.datum.cell *ᵥ fun i => (t i : ZMod N.size))) = 0

def DualMisses (U : Chart n N) (T : ℝ) (θ : (Fin n → 𝔸) → ℝ) : Prop :=
  ∀ t ≠ 0, quad U.box.center.Q⁻¹ ((N.den : ℝ)⁻¹ • pt t) < T → ∀ u a, (a ᵥ* U.datum.cell = fun i => (t i : ZMod N.size)) → θ (N.point (u, a)) = 0

theorem _root_.Grand.Tube.misses_frame {f : FramedBall n N n} {ψ} (e : f.tors = ⊥)
    (h : ∀ t ≠ 0, quad f.Q ((N.den : ℝ)⁻¹ • pt t) < T → ∀ u, ψ (N.point (u, f.cell *ᵥ fun i => (t i : ZMod N.size))) = (0 : ℝ)) : Tube.Misses f.ball T ψ := by
  refine ⟨n, f, rfl, fun u z l x => ?_⟩
  have o : u.2.1 = 0 := e.le u.2.2
  rw [FramedBall.addr_snd, o, add_zero]
  exact h u.1 (fun w => z (Prod.ext w (Subtype.ext o))) (coord_eq f u ▸ l) x

theorem Misses.ball {U : Chart n N} {ψ} (h : U.Misses T ψ) (k : U.datum.Clean) (m : x ∈ U.box) : Tube.Misses (U.datum.ball x) (T / 2) ψ :=
  misses_frame k.1 fun t z l => h t z <| by
    rw [Datum.frame_forms, ← BallForms.coords_Q, (Box.proper m).coords_forms] at l
    linarith [Box.quad_le U.box.center_mem m ((N.den : ℝ)⁻¹ • pt t), m.1.nonneg ((N.den : ℝ)⁻¹ • pt t)]

def IsDual (U : Chart n N) (x : Coord n) (B : AtomicBall n N) : Prop :=
  ∃ f : FramedBall n N n, f.ball = B ∧ f.tors = ⊥ ∧ f.Q * x.Q = 1 ∧ f.cellᵀ * U.datum.cell = 1

namespace IsDual

variable {U : Chart n N} {B : AtomicBall n N}

theorem shapeLE (h : U.IsDual x B) (m : x ∈ U.box) : B.ShapeLE (2 * U.height) :=
  h.imp fun f h => ⟨h.1, HodgeSignConclusion.shapeLE_of_inverse (Box.heightLE m).1 f.proper.1 h.2.2.1⟩

theorem density (h : U.IsDual x B) (k : U.datum.Clean) (p : x.Proper) : B.density * (U.datum.ball x).density = 1 := by
  obtain ⟨f, rfl, a, b, -⟩ := h
  simp [density_ball, Datum.density_ball _ p, a, k.1, Coord.density, ← mul_inv, ← Real.sqrt_mul f.Q_posDef.det_pos.le, ← det_mul, b]

theorem misses {θ} (h : U.IsDual x B) (m : x ∈ U.box) (d : U.DualMisses T θ) : Tube.Misses B (T / 2) θ := by
  obtain ⟨f, rfl, a, b, c⟩ := h
  refine misses_frame a fun t z l u => d t z ?_ u _ (by rw [← vecMul_transpose, vecMul_vecMul, c, vecMul_one])
  have := quad_inv_le U.box.center_le.posDef (Box.proper m).posDef (by norm_num) (Box.quad_le m U.box.center_mem) ((N.den : ℝ)⁻¹ • pt t)
  rw [inv_eq_left_inv b] at this
  linarith [quad_nonneg f.Q_posDef.posSemidef ((N.den : ℝ)⁻¹ • pt t)]

end IsDual

variable {U : Chart n (.sym M)}

theorem Meets.isDual (h : U.Meets c t x) (s : 0 < c.z) : U.IsDual x (c.mirror.ball _ (c.flip M t)) := by
  obtain ⟨b, k⟩ := exists_isBlurred h.patch s
  obtain ⟨b', k', u, v⟩ := k.exists_mirror
  obtain ⟨-, γ, rfl, e⟩ := (meets_iff_blurred k).1 h
  obtain ⟨δ, a⟩ : ∃ δ : GL (Fin n) ℤ, δ.1ᵀ * γ.1 = 1 := ⟨((isUnit_transpose _).2 γ⁻¹.isUnit).unit, γ.inv_mul⟩
  have r {K : Type} [CommRing K] {A B : Matrix (Fin n) (Fin n) K} (w : A * B = 1) : (δ.1.map Int.cast)ᵀ * A * (B * γ.1.map Int.cast) = 1 := by
    rw [mul_assoc, ← mul_assoc A, w, one_mul]; exact (map_mul (Int.castRingHom K).mapMatrix δ.1ᵀ γ.1).symm.trans (by rw [a, map_one])
  rw [k'.ball_eq, k.flip_eq M, ← k.flip_eq 1]
  refine ⟨_, FramedBall.ball_turn _ δ, rfl, ?_, ?_⟩
  · have : ofInt δ.1 * (ofInt γ.1)ᵀ = 1 := mul_eq_one_comm.1 (by simpa [ofInt] using congrArg transpose (r (K := ℝ) (mul_one 1)))
    rw [FramedBall.turn, BallForms.Q_turn, Coord.Q_act, mul_assoc, mul_assoc (ofInt γ.1)ᵀ, ← mul_assoc (ofInt δ.1), this, one_mul]
    exact r (HodgeSignConclusion.Q_mul_Q (v t))
  · rw [e, FramedBall.turn, transpose_mul]
    exact r ((map_mul (Window.sym M).residue.mapMatrix b'.gfᵀ b.gf).symm.trans (by rw [u, map_one]))

theorem ae_isDual (k : U.datum.Clean) (c : Chain n) : ∀ᵐ t, ∀ x, U.Meets c t x → t ∈ c.fullTimes M ∧ U.IsDual x (c.mirror.ball _ (c.flip M t)) := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  swap
  · exact (HodgeSignConclusion.ae_full M c).mono fun t a x h => ⟨a h.time h.heightLE.rank_eq, h.isDual s⟩
  filter_upwards [HodgeSignConclusion.ae_full M c, HodgeSignConclusion.ball_flip M s] with t a b x h
  have m := a h.time h.heightLE.rank_eq
  obtain ⟨G, q, q', g, e⟩ := exists_block (h.proper.forms_q.trans (h.sharp s).1) (h.proper.forms_q'.trans (h.sharp s).2)
  obtain ⟨A, u⟩ := k.2.exists_left_inv
  refine ⟨m, ⟨G, ⊥, Aᵀ⟩, ?_, rfl, h.proper.coords_forms ▸ HodgeSignConclusion.Q_mul_Q e, u⟩
  rw [← b m, h.ball]
  exact (HodgeSignConclusion.dual_ball ((isSharp_ball _).2 ⟨q, q'⟩) k.1 rfl g u).symm

theorem exists_isDual (k : U.datum.Clean) (m : c ∈ U.patch) : ∃ t ∈ c.mirror.times M, ∃ x ∈ U.box, U.IsDual x (c.mirror.ball _ t) := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · have h : U.IsSharp c := ⟨m, s⟩
    obtain ⟨t, l, e⟩ := HodgeSignConclusion.exists_good (ae_isDual k c) h.enter_lt
    obtain ⟨a, b⟩ := e _ (h.meets ⟨l.1.le, l.2⟩)
    exact ⟨_, (c.flip_mem M a).1, _, h.point_mem, b⟩
  · obtain ⟨t, x, h⟩ := m
    exact ⟨_, mem_times_of_pos (mirror_z_pos (inTube h.patch) s) .., x, h.mem, h.isDual s⟩

theorem IsSheet.zeroMass {U : Chart n N} {U' : Chart n N'} (_ : U'.IsSheet U) (x φ) : (U'.datum.ball x).zeroMass φ = (U.datum.ball x).zeroMass φ := by
  simp [Datum.ball, AtomicBall.zeroMass]

theorem IsSheet.dualMass {U : Chart n N} {U' : Chart n N'} (h : U'.IsSheet U) (x φ) : (U'.datum.ball x).dualMass φ = (U.datum.ball x).dualMass φ := by
  simp [Datum.ball, dualMass_ball, meanMass_ball, h.clean.1, h.clean_base.1]

end Chart

end Grand
