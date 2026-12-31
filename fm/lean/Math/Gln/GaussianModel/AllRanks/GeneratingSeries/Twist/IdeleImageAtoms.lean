import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.TwistedBall
import Gln.GaussianModel.AllRanks.Chart.Field.Defs

noncomputable section

namespace Grand.Series.Twist.Twister
open Filter Topology 𝔸 Set Chain Tube Limit AtomicBall NumberField IsDedekindDomain
open Matrix hiding vec

variable {n M M' : ℕ} [HasField n] {c c' : Chain n} {t t' : ℝ} (T : Twister n)

def fibre (c : Chain n) : ℝ := c.zFin c.prime * Real.log (FinitePlace.mk c.prime (T.gen c.prime).1)

def lag (c : Chain n) : ℝ := T.fibre c + c.G (T.A⁻¹ • origin n)

theorem fibre_blurred (s : 0 < c.z) : T.fibre c = 0 := by rw [fibre, c.zFin_of_z_pos s, zero_mul]

variable [NeZero M] [NeZero M'] (f : c.IsFixed)
include f

variable (M) in
theorem frequently_group (s : c.z = 0) : ∃ᶠ e in 𝓝 1, ∃ x, (finiteGL (multGL n x * T.A⁻¹)).1 = e ∧ c.prime.valuation _ x.1 = c.prime.valuation _ (T.gen c.prime).1 ∧
    ∀ t, (t ∈ (T.A • c).times M ↔ t + T.lag c ∈ c.times M) ∧
      (t ∈ (T.A • c).times M → ∀ w, (multGL n x * T.A⁻¹).1 *ᵥ w ∈ c.group M (t + T.lag c) ↔ w ∈ (T.A • c).group M t) := by
  refine (T.near c.prime).mp ((eventually_sub_mem (T.A • c).leg_prime.ne_zero 0 M (NeZero.ne (M : ℚ))).mono ?_)
  rintro _ l ⟨x, rfl, v⟩
  have s' := (c.smul_z T.A).trans s
  have same : Same ((multGL n x * T.A⁻¹) • T.A • c) c := by rw [smul_smul, inv_mul_cancel_right]; exact f.same x
  have e : EqOn (track (multGL n x * T.A⁻¹) (T.A • c) M M) (· + T.lag c) ((T.A • c).times M) := fun t m => by
    have := track_eq (g := multGL n x * T.A⁻¹) (M := M) s' m fun w k r => by
      replace l := l (𝔸.finite w) (by simpa using isLocal_of_mem_group _ M s' m k r)
      exact ⟨fun h => by simpa only [sub_sub_cancel] using sub_mem h (l (.inr h)), fun h => by simpa only [sub_add_cancel] using add_mem (l (.inl h)) h⟩
    have a : c.fieldAnomaly x = -T.fibre c := by
      simp only [f.fieldAnomaly_eq, fibre, s, zero_mul, sub_zero, FinitePlace.mk_apply, FinitePlace.norm_embedding', v]
    rw [smul_G, _root_.mul_inv_rev, inv_inv, mul_smul, inv_smul_smul, ← fieldAnomaly, a] at this
    simp only [Test.integral_act, Chain.integral_origin c.dim_ne_zero] at this
    simp at this
    simp only [lag]; linarith
  refine ⟨x, rfl, v, fun t => ⟨?_, fun m w => ?_⟩⟩
  · rw [← same.times M, ← image_track (c := T.A • c) (M' := M), e.image_eq]; simp
  · rw [← same.group M, ← mem_group_track (g := multGL n x * T.A⁻¹) (M := M) m, e m]

theorem mem_times (s : c.z = 0) : t ∈ (T.A • c).times M ↔ t + T.lag c ∈ c.times M :=
  let ⟨_, _, _, _, h⟩ := (T.frequently_group M f s).exists; (h t).1

theorem ball_time (s : c.z = 0) (m : t ∈ c.times M') : c.ball (.sym M) (T.time M M' c t) = c.ball (.sym M) (track T.A c M M' t + T.lag c) := by
  obtain ⟨_, x, -, v, h⟩ := (T.frequently_group M f s).exists
  rw [c.ball_of_sharp _ s, c.ball_of_sharp _ s, time_sharp s, (moved_le f m s v.ge).antisymm (moved_le f m s v.le)]
  refine congrArg _ (congrArg (Window.image _) (AddSubgroup.ext <| (mulVec_surjective_iff_isUnit.2 (multGL n x).isUnit).forall.2 fun w => ?_))
  have := (h _).2 (track_mem m) (T.A.1 *ᵥ w)
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, mem_group_track m] at this
  exact (mem_group_moved f m x w).trans this.symm

theorem frequently_atoms (s : c.z = 0) (m : t ∈ (T.A • c).times M) (v : Fin n → ℝ) (a) : ∃ᶠ e in 𝓝 1, ∃ x, (finiteGL (multGL n x * T.A⁻¹)).1 = e ∧
    ((WithLp.toLp 2 v, a) ∈ (T.A • c).atoms (.sym M) t ↔ (WithLp.toLp 2 (multIn n ℝ x.1 *ᵥ v), a) ∈ c.atoms (.sym M) (t + T.lag c)) := by
  refine (T.frequently_group M f s).mp ((eventually_cells (N := .sym M) ((c.smul_z T.A).trans s) m (WithLp.toLp 2 v) a).mono ?_)
  rintro _ l ⟨x, rfl, -, h⟩
  have r : (realGL (multGL n x * T.A⁻¹)).1 = multIn n ℝ x.1 := by
    rw [map_mul, map_inv, T.real, inv_one, mul_one, ← map_multIn n (RingHom.fst ℝ 𝔸f), ← val_multGL]; rfl
  refine ⟨x, rfl, .trans (exists_congr fun y => ?_) (mulVec_surjective_iff_isUnit.2 (finiteGL (multGL n x * T.A⁻¹)).isUnit).exists.symm⟩
  have := (h t).2 m (vec (WithLp.toLp 2 v) y)
  rw [gl_vec, r] at this
  exact (and_congr_left (l y)).symm.trans (and_congr_right' this.symm)

variable {U : Chart n (.sym M)} (d : fieldLevel n ∣ M) (s : U.IsSharp c)
include s

theorem time_of_mem (m : t + T.lag c ∈ Ico (U.enter c) (U.leave c)) : t ∈ (T.A • c).times M := (T.mem_times f s.z_eq).2 (s.mem_times m.2)

include d

theorem mem_atoms (m : t + T.lag c ∈ Ico (U.enter c) (U.leave c)) (v : Fin n → ℝ) (a) : (WithLp.toLp 2 v, a) ∈ (T.A • c).atoms (.sym M) t ↔
    ∃ τ : Fin n → ℚ, v = U.g c *ᵥ (U.frameIn ℝ).1 *ᵥ (fun i => τ i) ∧ Above U.datum ((U.frameIn 𝔸f).1 *ᵥ (finiteGL T.A).1 *ᵥ ratToFinite τ) a := by
  have h := T.frequently_atoms f s.z_eq (T.time_of_mem f s m) v a
  simp only [(s.mem_Ico_iff.1 m).2, mem_lattice_above] at h
  have cast (R : Type) [CommRing R] [Algebra ℚ R] (x : Fld n) (τ) :
      algebraMap ℚ R ∘ (U.frame.1 *ᵥ mult n x *ᵥ τ) = (U.frameIn R).1 *ᵥ multIn n R x *ᵥ algebraMap ℚ R ∘ τ := by
    rw [multIn_eq]; exact (funext (RingHom.map_mulVec _ _ _)).trans (congrArg _ (funext (RingHom.map_mulVec _ _ _)))
  have key (x : Fld n) (τ : Fin n → ℚ) : multIn n ℝ x *ᵥ U.g c *ᵥ (U.frameIn ℝ).1 *ᵥ (fun i => τ i) = U.g c *ᵥ fun i => (U.frame.1 *ᵥ mult n x *ᵥ τ) i := by
    refine .trans ?_ (congrArg _ (cast ℝ x τ).symm)
    simp only [mulVec_mulVec, ← (Chart.commute_g d f s.mem x).eq, mul_assoc]; rfl
  have both (τ : Fin n → ℚ) (e : v = U.g c *ᵥ (U.frameIn ℝ).1 *ᵥ fun i => τ i) :
      (WithLp.toLp 2 v, a) ∈ (T.A • c).atoms (.sym M) t ↔ Above U.datum ((U.frameIn 𝔸f).1 *ᵥ (finiteGL T.A).1 *ᵥ ratToFinite τ) a := by
    have : Continuous fun e : Matrix (Fin n) (Fin n) 𝔸f => (U.frameIn 𝔸f).1 *ᵥ e *ᵥ (finiteGL T.A).1 *ᵥ ratToFinite τ := by fun_prop
    obtain ⟨_, ⟨x, rfl, h⟩, l⟩ := (h.and_eventually ((this.tendsto 1).eventually (eventually_above U.datum _ a))).exists
    have r : (finiteGL (multGL n x)).1 = multIn n 𝔸f x.1 := by rw [← map_multIn n (RingHom.snd ℝ 𝔸f), ← val_multGL]; rfl
    rw [one_mulVec, mulVec_mulVec (ratToFinite τ), ← Units.val_mul, ← map_mul, inv_mul_cancel_right, r] at l
    rw [h, ← l, e, key, ← show ratToFinite _ = _ *ᵥ _ *ᵥ ratToFinite τ from cast 𝔸f x.1 τ]
    refine ⟨fun ⟨τ', e, k⟩ => ?_, fun k => ⟨_, rfl, k⟩⟩
    rwa [show U.frame.1 *ᵥ mult n x.1 *ᵥ τ = τ' from Rat.cast_injective.comp_left (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 s.det_ne_zero.isUnit) e)]
  refine ⟨fun k => ?_, fun ⟨τ, e, k⟩ => (both τ e).2 k⟩
  obtain ⟨_, x, -, h⟩ := h.exists
  obtain ⟨τ, e, -⟩ := h.1 k
  obtain ⟨τ, rfl⟩ := mulVec_surjective_iff_isUnit.2 (U.frame.isUnit.mul (x.isUnit.map (mult n))) τ
  rw [← mulVec_mulVec, ← key, (mulVec_injective_iff_isUnit.2 (x.isUnit.map (multIn n ℝ))).eq_iff] at e
  exact ⟨τ, e, (both τ e).1 k⟩

omit f s in
variable (U) in
theorem exists_datum : ∃ (d : Datum n (.sym M)) (Γ : GL (Fin n) ℝ), ∀ {c : Chain n} {t}, c.IsFixed → U.IsSharp c → t + T.lag c ∈ Ico (U.enter c) (U.leave c) →
    (T.A • c).ball _ t = d.ball (.mk (U.g c * Γ.1) 0 0) := by
  by_cases ex : ∃ (c : Chain n) (t : ℝ), c.IsFixed ∧ U.IsSharp c ∧ t + T.lag c ∈ Ico (U.enter c) (U.leave c); swap
  · exact ⟨U.datum, 1, fun f s m => (ex ⟨_, _, f, s, m⟩).elim⟩
  obtain ⟨c, t, f, s, m⟩ := ex
  have z := (c.smul_z T.A).trans s.z_eq
  obtain ⟨d', y, e⟩ := exists_sharp (isSharp_of_z z (.sym M) t) <| by
    obtain ⟨M', ne, h⟩ := (divisible_ne_zero.and (T.eventually_high (M := M))).exists
    have : NeZero M' := ⟨ne⟩
    obtain ⟨t, k, rfl⟩ := (image_track (M' := M')).ge (T.time_of_mem f s m)
    obtain ⟨κ, o, e⟩ := exists_embeds (.sym M') (.sym M) T.real one_ne_zero
    exact ((e s.z_eq z k (track_mem k) fun w => by rw [Nat.cast_one, one_smul]; exact (mem_group_track k).2).spans o
      ((h.exists_power.choose_spec f k).1 (T.ball_time (M := M) f s.z_eq k ▸ (s.meets m).heightLE)).shapeLE.spans).rank_eq
  obtain ⟨g, hg⟩ := (isUnit_iff_isUnit_det _).2 s.det_ne_zero.isUnit
  refine ⟨d', g⁻¹ * y, fun {c' t'} f' s' m' => ?_⟩
  obtain ⟨g', hg'⟩ := (isUnit_iff_isUnit_det _).2 s'.det_ne_zero.isUnit
  have z' := (c'.smul_z T.A).trans s'.z_eq
  rw [← hg', ← Units.val_mul, ← mul_assoc]
  refine ball_of_map (isSharp_of_z z' ..) ?_
  rw [← e, Chain.points_ball _ (.sym M) z (T.time_of_mem f s m), Chain.points_ball _ (.sym M) z' (T.time_of_mem f' s' m')]
  ext ⟨⟨v⟩, a⟩
  rw [mem_map_move, T.mem_atoms f d s m, T.mem_atoms f' d s' m', ← hg, ← hg', _root_.mul_inv_rev, inv_inv, Units.val_mul, ← mulVec_mulVec]
  refine exists_congr fun τ => and_congr_left' ?_
  rw [(mulVec_injective_iff_isUnit.2 g.isUnit).eq_iff, ← (mulVec_injective_iff_isUnit.2 g'⁻¹.isUnit).eq_iff, mulVec_mulVec, g'.inv_mul, one_mulVec]

end Grand.Series.Twist.Twister
