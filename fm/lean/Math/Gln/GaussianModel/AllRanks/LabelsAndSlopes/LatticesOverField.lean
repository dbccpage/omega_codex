import Gln.GaussianModel.AllRanks.Chart.Field.Defs
import Gln.GaussianModel.AllRanks.Chart.Sheets

namespace Grand

open Matrix Tube 𝔸 Filter

variable {n M : ℕ} {N : Window} {U : Chart n N} {c : Chain n} {G : GL (Fin n) 𝔸} {B : AtomicBall n N} {a b : Matrix (Fin n) (Fin n) ℝ} {R R' : ℝ}

def Chart.Shows (U : Chart n N) (G : GL (Fin n) 𝔸) (g : Matrix (Fin n) (Fin n) ℝ) : Prop := ∃ (δ : GL (Fin n) ℚ) (l : GL (Fin n) Zhat),
  (realGL (G * ratGL δ)).1 = g ∧ finiteGL (G * ratGL δ) = .map Zhat.subtype l ∧ U.datum = .clean (.map N.residue l)

theorem Chart.Shows.clean (h : U.Shows G a) : U.datum.Clean := let ⟨_, _, _, _, e⟩ := h; e ▸ Datum.clean_clean _

theorem Label.realGL_rationalGL (δ : GL (Fin n) ℚ) : realGL (ratGL δ) = .map (algebraMap ℚ ℝ) δ := by ext; simp [realGL, ratGL]

theorem Label.finiteGL_rationalGL (δ : GL (Fin n) ℚ) : finiteGL (ratGL δ) = .map (algebraMap ℚ 𝔸f) δ := by ext; simp [finiteGL, ratGL]

theorem Label.val_map_unitsMulGL [HasField n] (R : Type) [CommRing R] [Algebra ℚ R] (a) : (GeneralLinearGroup.map (algebraMap ℚ R) (unitsMulGL n a)).1 = multIn n R a.1 := by
  rw [multIn_eq, ← val_unitsMulGL]; rfl

theorem Chart.exists_shows [HasField n] [NeZero M] {U : Chart n (.sym M)} (d : fieldLevel n ∣ M) (cl : U.datum.Clean) (f : c.IsFixed) (s : U.IsSharp c) :
    ∃ G ∈ linearGL n, U.Shows G (U.g c) := by
  obtain ⟨l, e, m⟩ := (IsSheet.refl cl).exists_linear d f s.mem
  have x : Chain.join (.mkOfDetNeZero _ s.det_ne_zero) l * ratGL U.frame * ratGL U.frame⁻¹ = Chain.join (.mkOfDetNeZero _ s.det_ne_zero) l := by simp
  refine ⟨_, mem_linearGL.2 fun a => eq_of_realGL_eq_of_finiteGL_eq ?_ ?_, _, l, congrArg (realGL · |>.1) x, (congrArg finiteGL x).trans (finiteGL_joinGL ..), e⟩ <;>
    simp only [map_mul, multGL_eq, Label.realGL_rationalGL, Label.finiteGL_rationalGL, Units.ext_iff, Units.val_mul, Label.val_map_unitsMulGL]
  · exact commute_g d f s.mem a
  · exact mem_linearIn.1 m a

namespace Label

theorem valid_mk (a : Matrix (Fin n) (Fin n) ℝ) : (Coord.mk a 0 0).Valid := ⟨by simpa using .zero, by simpa using .zero⟩

theorem proper_mk (h : a.det ≠ 0) : (Coord.mk a 0 0).Proper := ⟨valid_mk a, form_posDef .zero .zero fun t z => by
  simpa using (dot_nonneg (a *ᵥ t)).lt_of_ne' fun e => z (eq_zero_of_mulVec_eq_zero h (dotProduct_self_eq_zero.1 e))⟩

theorem act_mk (a : Matrix (Fin n) (Fin n) ℝ) (γ) : (Coord.mk a 0 0).act γ = .mk (a * ofInt γ.1) 0 0 := by ext : 1 <;> simp

theorem quad_mk (a : Matrix (Fin n) (Fin n) ℝ) (t) : quad (Coord.mk a 0 0).Q t = (a *ᵥ t) ⬝ᵥ (a *ᵥ t) := by
  rw [show (Coord.mk a 0 0).Q = aᵀ * a by simp [Coord.Q, form], quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem heightLE_mul (h : (Coord.mk a 0 0).HeightLE R) (h' : (Coord.mk b 0 0).HeightLE R') : (Coord.mk (a * b) 0 0).HeightLE (R * R') := by
  have e (t) : quad (Coord.mk (a * b) 0 0).Q t = quad (Coord.mk a 0 0).Q (b *ᵥ t) := by rw [quad_mk, quad_mk, mulVec_mulVec]
  refine ⟨⟨valid_mk _, one_le_mul_of_one_le_of_one_le h.one_le h'.one_le, fun t => ?_, fun t => ?_⟩, fun t => ?_⟩
  · rw [e, mul_comm R, mul_assoc]
    exact (h'.lower t).trans (mul_le_mul_of_nonneg_left ((quad_mk b t).trans_le (h.lower _)) h'.pos.le)
  · rw [e, mul_assoc]
    exact (h.upper _).trans (mul_le_mul_of_nonneg_left ((quad_mk b t).ge.trans (h'.upper t)) h.pos.le)
  · simpa [quad] using mul_nonneg (mul_pos h.pos h'.pos).le (dot_nonneg t)

theorem exists_heightLE_mk (g : GL (Fin n) ℝ) : ∃ R, (Coord.mk g.1 0 0).HeightLE R := by
  have h := proper_mk g.det_ne_zero
  generalize Coord.mk g.1 0 0 = x at h
  have {A : Matrix (Fin n) (Fin n) ℝ} (p : A.PosSemidef) : ∀ᶠ R in atTop, ∀ t, quad A t ≤ R * (t ⬝ᵥ t) := (eventually_ge_atTop _).mono fun R l t =>
    (quad_le_of_diag p (fun j => (le_abs_self _).trans (norm_le_pi_norm A.diag j)) t).trans (mul_le_mul_of_nonneg_right l (dot_nonneg t))
  obtain ⟨T, o, u⟩ := ((eventually_ge_atTop 1).and (this h.posDef.posSemidef)).exists
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (T ^ n / x.Q.det), this h.posDef.posSemidef, this h.q'] with R r l a b
  refine ⟨⟨h.1, r, fun t => le_trans ?_ (mul_le_mul_of_nonneg_right l (h.nonneg t)), a⟩, b⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' h.posDef.det_pos]
  exact lower_of_upper h.posDef o u t

theorem act_clean (h : a.det ≠ 0) (u k : GL (Fin n) (ZMod N.size)) (g : GL (Fin n) ℝ) :
    ((Datum.clean u).ball (.mk a 0 0)).act g k = (Datum.clean (k * u)).ball (.mk (g.1 * a) 0 0) := by
  have p := proper_mk h
  have q := proper_mk (a := g.1 * a) (det_mul g.1 a ▸ mul_ne_zero g.det_ne_zero h)
  rw [Datum.ball, AtomicBall.act_ball, Datum.ball]; congr 1
  ext1 <;> simp only [FramedBall.act, BallForms.act, Datum.frame, p.forms_g, p.forms_q, p.forms_q', q.forms_g, q.forms_q, q.forms_q'] <;> simp

def IsBall (G : GL (Fin n) 𝔸) (B : AtomicBall n N) : Prop :=
  ∃ δ g l, G * ratGL δ = Chain.join g l ∧ B = (Datum.clean (.map N.residue l)).ball (.mk g.1 0 0)

theorem join_mul (g g' : GL (Fin n) ℝ) (k k') : Chain.join g k * Chain.join g' k' = Chain.join (g * g') (k * k') := by
  simp only [Chain.join, joinGL_mul, map_mul]

theorem IsBall.act (h : IsBall G B) (g k) : IsBall (Chain.join g k * G) (B.act g (.map N.residue k)) := by
  obtain ⟨δ, y, l, e, rfl⟩ := h
  exact ⟨δ, g * y, k * l, by rw [mul_assoc, e, join_mul], by rw [act_clean y.det_ne_zero, map_mul]; rfl⟩

theorem shows_iff (s : U.IsSharp c) : U.Shows G (U.g c) ↔ IsBall G (U.ball c) := by
  refine ⟨fun ⟨δ, l, a, b, e⟩ => ⟨δ, realGL (G * ratGL δ), l, by rw [Chain.join, ← b, joinGL_parts], by rw [a, ← e]; rfl⟩, fun ⟨δ, g, l, a, b⟩ => ?_⟩
  obtain ⟨γ, x, e⟩ := (Datum.ball_eq_iff (proper_mk g.det_ne_zero) s.proper).1 b.symm
  have : G * ratGL (δ * .map (Int.castRingHom _) γ) = Chain.join (g * .map (Int.castRingHom _) γ) (l * .map (Int.castRingHom _) γ) := by
    rw [map_mul, ← mul_assoc, a, ← join_mul]; congr 1
    ext <;> simp [ratGL, Chain.join, joinGL]
  refine ⟨_, _, ((congrArg (realGL · |>.1) this).trans ?_), (congrArg finiteGL this).trans (finiteGL_joinGL ..), (Datum.eq_of_atoms rfl e).trans ?_⟩
  · exact congr($(x).g).symm
  · rw [map_mul]
    exact Datum.ext rfl (congrArg (_ * ·) (by ext; simp))

theorem exists_act_eq (cl : U.datum.Clean) (s : U.IsSharp c) (g k) :
    ∃ u, (U.ball c).act g k = (Datum.clean u).ball (.mk (g.1 * U.g c) 0 0) := let ⟨u, e⟩ := cl.exists_eq; ⟨_, by rw [Chart.ball, e, Chart.point, act_clean s.det_ne_zero]⟩

end Grand.Label
