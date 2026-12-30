import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.SharpBalls
import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.TwistedWeights
import Gln.GaussianModel.AllRanks.Chain.Structure

noncomputable section

namespace Grand.Series.Twist
open Filter Topology 𝔸 Set Chain Tube Limit AtomicBall NumberField IsDedekindDomain
open Matrix hiding vec

variable {n M M' : ℕ} {c c' : Chain n} {t t' R : ℝ}

def between (a b : Matrix (Fin n) (Fin n) ℝ) : Coord n →L[ℝ] Coord n := LinearMap.toContinuousLinearMap
  ⟨⟨fun x => .mk (a * x.g * b) 0 0, fun _ _ => by ext1 <;> simp [mul_add, add_mul]⟩, fun _ _ => by ext1 <;> simp⟩

@[simp] theorem between_apply (a b : Matrix (Fin n) (Fin n) ℝ) (x) : between a b x = .mk (a * x.g * b) 0 0 := rfl

variable [HasField n]

variable (n) in
structure Twister where
  A : GL (Fin n) 𝔸
  linear : A ∈ linearGL n
  real : realGL A = 1
  gen : HeightOneSpectrum (𝓞 (Fld n)) → (Fld n)ˣ
  finite : (range gen).Finite
  le (v w : HeightOneSpectrum (𝓞 (Fld n))) : v.valuation _ (gen w).1 ≤ v.valuation _ (gen v).1
  near (v : HeightOneSpectrum (𝓞 (Fld n))) : ∃ᶠ e in 𝓝 1, ∃ x, (finiteGL (multGL n x * A⁻¹)).1 = e ∧ v.valuation _ x.1 = v.valuation _ (gen v).1

structure Twister.High (T : Twister n) (M M' : ℕ) : Prop where
  den : ∃ m : ℕ, m * M ∣ M' ∧ ∀ (v : HeightOneSpectrum (𝓞 (Fld n))) w, v.valuation _ ((m : ℚ) • (T.gen w).1) ≤ 1 ∧ v.valuation _ ((m : ℚ) • (T.gen w)⁻¹.1) ≤ 1
  gen : ∀ v, Inside M M' (multGL n (T.gen v))
  inside : Inside M M' T.A

variable [NeZero M]

theorem Twister.eventually_high (T : Twister n) : ∀ᶠ M' in divisible, T.High M M' := by
  have den (x : Fld n) : ∀ᶠ m : ℕ in divisible, ∀ v : HeightOneSpectrum (𝓞 (Fld n)), v.valuation _ ((m : ℚ) • x) ≤ 1 := by
    obtain ⟨m, z, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 (.of_finite ℚ x)).exists_integral_multiple
    filter_upwards [divisible_dvd (Int.natAbs_ne_zero.2 z)] with k d v
    obtain ⟨r, e⟩ := Int.dvd_natCast.2 d
    rw [Nat.cast_smul_eq_nsmul, ← natCast_zsmul, e, mul_comm, mul_smul]
    exact v.valuation_le_one (K := Fld n) (⟨_, i.zsmul r⟩ : 𝓞 (Fld n))
  obtain ⟨m, z, h⟩ := (divisible_ne_zero.and (T.finite.eventually_all.2 fun b _ => (den b.1).and (den b⁻¹.1))).exists
  filter_upwards [divisible_dvd (mul_ne_zero z (NeZero.ne M)), T.finite.eventually_all.2 fun b _ => eventually_inside M (multGL n b), eventually_inside M T.A] with M' d g a
  exact ⟨⟨m, d, fun v w => (h _ ⟨w, rfl⟩).imp (· v) (· v)⟩, fun v => g _ ⟨v, rfl⟩, a⟩

variable [NeZero M']

variable (M M') in
def moved (c : Chain n) (b : (Fld n)ˣ) (t : ℝ) : ℝ := c.shift M b (c.modulusChangeTime M' M t)

section
variable (f : c.IsFixed) (m : t ∈ c.times M')
include f m

theorem moved_mem (b) : moved M M' c b t ∈ c.times M := f.shift_mem M b (c.timeChange_mem_times M' M m)

theorem mem_group_moved (b w) : (multGL n b).1 *ᵥ w ∈ c.group M (moved M M' c b t) ↔ w ∈ c.group M' t := by
  rw [moved, f.mem_group_shift M b (c.timeChange_mem_times M' M m), c.group_timeChange M' M m]

theorem moved_le (s : c.z = 0) {a b : (Fld n)ˣ} (l : c.prime.valuation _ a.1 ≤ c.prime.valuation _ b.1) : moved M M' c a t ≤ moved M M' c b t := by
  rw [← div_mul_cancel a b, moved, f.shift_mul M _ _ (c.timeChange_mem_times M' M m)]
  exact f.shift_le M s (by simpa using div_le_one_of_le₀ l zero_le) (moved_mem f m b)

theorem ball_moved (f' : c'.IsFixed) (m' : t' ∈ c'.times M') (s : c.z = 0) (s' : c'.z = 0) {b} (i : Inside M M' (multGL n b)) {d' : Datum n _} {d : Datum n _} {g g' y : GL (Fin n) ℝ}
    (e : c.ball (.sym M') t = d'.ball (.mk g.1 0 0)) (e' : c'.ball (.sym M') t' = d'.ball (.mk g'.1 0 0)) (k : c.ball (.sym M) (moved M M' c b t) = d.ball (.mk y.1 0 0)) :
    c'.ball (.sym M) (moved M M' c' b t') = d.ball (.mk (realGL (multGL n b) * (g' * g⁻¹) * (realGL (multGL n b))⁻¹ * y).1 0 0) := by
  have high : c'.atoms (.sym M') t' = (c.atoms (.sym M') t).map (movePoint (g' * g⁻¹) 1) := by
    rw [← c.points_ball (.sym M') s m, ← c'.points_ball (.sym M') s' m', e, e', d'.points_ball (proper_gl _), d'.points_ball (proper_gl _), Datum.lattice, Datum.lattice, AddSubgroup.map_map]
    exact congrArg (AddSubgroup.map · _) (AddMonoidHom.ext fun a => by simp [movePoint, mulVec_smul])
  refine ball_of_map (isSharp_of_z s' _ _) ?_
  rw [← k, c.points_ball (.sym M) s (moved_mem f m b), c'.points_ball (.sym M) s' (moved_mem f' m' b)]
  ext ⟨⟨v⟩, a⟩
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 (realGL (multGL n b)).isUnit v
  rw [mem_map_move, conj_inv]
  dsimp only
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, ← mulVec_mulVec, Chain.atoms, Chain.atoms, i.mem_image (mem_group_moved f m b),
    i.mem_image (mem_group_moved f' m' b)]
  exact exists_congr fun r => and_congr_left' ((SetLike.ext_iff.1 high _).trans mem_map_move)

end

namespace Twister

variable (M M') in
def time (T : Twister n) (c : Chain n) (t : ℝ) : ℝ := if c.z = 0 then moved M M' c (T.gen c.prime) t else t

variable {T : Twister n}

omit [NeZero M] [NeZero M'] in
theorem time_sharp (s : c.z = 0) : T.time M M' c t = moved M M' c (T.gen c.prime) t := ite_eq_left s

omit [NeZero M] [NeZero M'] in
theorem time_blurred (s : 0 < c.z) : T.time M M' c t = t := ite_eq_right s.ne'

theorem time_mem (f : c.IsFixed) (m : t ∈ c.times M') : T.time M M' c t ∈ c.times M :=
  c.z_nonneg.eq_or_lt'.elim (fun s => (time_sharp s).symm ▸ moved_mem f m _) (mem_times_of_pos · _ _)

namespace High
variable (h : T.High M M')
include h

omit [NeZero M] [NeZero M'] in
theorem dvd : M ∣ M' := dvd_of_mul_left_dvd h.den.choose_spec.1

theorem level {φ : Test (Fin n) ℝ} (l : φ.level ∣ M) : (T.A⁻¹ • φ).level ∣ M' := by
  have f : (Window.sym M).Fits φ := Window.fits_of_level l l
  refine Test.HasLevel.dvd ⟨NeZero.ne _, fun {x} z => h.inside.upper (finite_gl T.A x ▸ f.support z), fun {x y} r l => ?_⟩
  exact f.periodic (x := T.A.1 *ᵥ x) (y := T.A.1 *ᵥ y) (by rw [real_mulVec, real_mulVec, r]) (by rw [finite_gl, finite_gl, ← mulVec_sub]; exact h.inside.lower l)

theorem sandwich : ∃ m : ℕ, m * M ∣ M' ∧ ∀ {c : Chain n} {t}, c.IsFixed → c.z = 0 → t ∈ c.times M' →
    (∀ w ∈ c.group M (T.time M M' c t), (m : ℚ) • w ∈ c.group M' t) ∧ ∀ w ∈ c.group M' t, (m : ℚ) • w ∈ c.group M (T.time M M' c t) := by
  refine h.den.imp fun m => And.imp_right fun l c t f s mem => ?_
  rw [time_sharp s]
  refine ⟨fun w k => (mem_group_moved (M := M) f mem (T.gen c.prime) _).1 ?_, fun w k => ?_⟩
  · simpa only [map_smul, smul_mulVec, mulVec_smul, val_multGL] using f.mult_mem_group M s (l _ c.prime).1 k
  · simpa only [map_smul, smul_mulVec, mulVec_smul, ← val_multGL, mulVec_mulVec, map_inv, Units.mul_inv, one_mulVec] using
      (mem_group_moved (M := M) f mem (T.gen c.prime) _).2 (f.mult_mem_group M' s (l _ c.prime).2 k)

theorem exists_power : ∃ C : ℕ, ∀ {c : Chain n} {t R}, c.IsFixed → t ∈ c.times M' →
    ((c.ball (.sym M) (T.time M M' c t)).HeightLE R → (c.ball (.sym M') t).HeightLE (big R ^ C)) ∧
    ((c.ball (.sym M') t).HeightLE R → (c.ball (.sym M) (T.time M M' c t)).HeightLE (big R ^ C)) := by
  obtain ⟨m, dv, sand⟩ := h.sandwich
  have z := left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero (NeZero.ne M') dv)
  obtain ⟨κ, o, a⟩ := exists_embeds (n := n) (.sym M) (.sym M') (map_one _) z
  obtain ⟨κ', o', b⟩ := exists_embeds (n := n) (.sym M') (.sym M) (map_one _) z
  simp only [Units.val_one, one_mulVec] at a b
  have blur (N N' : Window) : ∀ᶠ C : ℕ in atTop, ∀ {c : Chain n} {t R}, 0 < c.z → (c.ball N t).HeightLE R → (c.ball N' t).HeightLE (big R ^ C) := by
    obtain ⟨A, k⟩ := exists_heightLE_timeChange n
    filter_upwards [beyond_of (H := fun R => max (big R) (max N.size N'.size) ^ A) (by bounded) fun _ _ => id] with C l c t R s u
    exact (c.timeChange_eq_of_z_pos N.mod N'.mod s t ▸ k N N' _ (le_max_of_le_left (two_le_big R)) (by simp) (by simp) c t (mem_times_of_pos s ..)
      (u.mono (le_max_of_le_left (le_big R))) : (c.ball N' t).HeightLE (max (big R) (max N.size N'.size) ^ A)).mono (l R _ le_rfl)
  refine (((eventually_heightLE n (N := .sym M) (N' := .sym M') (κ' := κ') o).and (eventually_heightLE n (N := .sym M') (N' := .sym M) (κ' := κ) o')).and
    ((blur (.sym M) (.sym M')).and (blur (.sym M') (.sym M)))).exists.imp fun C k c t R f mem => ?_
  rcases c.z_nonneg.eq_or_lt' with s | s
  · replace a := a s s (time_mem f mem) mem (sand f s mem).1
    replace b := b s s mem (time_mem f mem) (sand f s mem).2
    exact ⟨k.1.1 (isSharp_of_z s ..) a b, k.1.2 (isSharp_of_z s ..) b a⟩
  · rw [time_blurred s]; exact ⟨k.2.1 s, k.2.2 s⟩

theorem meets {U : Chart n (.sym M)} {V : Chart n (.sym M')} {x} (f : c.IsFixed) (sh : V.IsSheet U) (k : V.Meets c t x) : U.Meets c (T.time M M' c t) x := by
  refine ⟨time_mem f k.time, (sh.meets k).mem, .trans ?_ (sh.meets k).ball⟩
  rcases c.z_nonneg.eq_or_lt' with s | s; swap
  · rw [time_blurred s]
  obtain ⟨m, dv, sand⟩ := h.sandwich
  have := c.group_timeChange M' M k.time
  rw [show c.modulusChangeTime M' M t = t from sh.modulusChangeTime_eq_self k le_rfl] at this
  rw [c.ball_of_sharp _ s, c.ball_of_sharp _ s]
  exact congrArg _ ((image_of_clean sh.clean ((Chart.IsSharp.meets_iff_atoms ⟨k.patch, s⟩).1 ⟨x, k⟩).2 dv (sand f s k.time).1 (sand f s k.time).2).trans (congrArg _ this.symm))

theorem exists_twisted (f : c.IsFixed) (s : c.z = 0) (m : t ∈ c.times M') {d' : Datum n _} {x} (e : c.ball (.sym M') t = d'.ball x) :
    ∃ (d : Datum n _) (g : GL (Fin n) ℝ), c.ball (.sym M) (moved M M' c (T.gen c.prime) t) = d.ball (.mk g.1 0 0) := by
  obtain ⟨R, k⟩ := exists_heightLE (d'.rank_ball x)
  rw [← time_sharp s]
  exact exists_sharp (isSharp_of_z s ..) ((h.exists_power.choose_spec f m).2 (e ▸ k)).rank_eq

theorem exists_frame (three : 3 ≤ (Window.sym M).size) (d' : Datum n (.sym M')) : ∃ (d : Datum n (.sym M)) (L : Coord n →L[ℝ] Coord n) (A : ℝ), ∃ r > 0,
    ∀ {c : Chain n} {t} {x : Coord n}, c.IsFixed → t ∈ c.times M' → x.Proper → c.ball _ t = d'.ball x →
      (∀ R, x.ShapeLE R → (L x).ShapeLE (A * R)) ∧ c.ball _ (T.time M M' c t) = d.ball (L x) ∧ (d.ball (L x)).density = r * (d'.ball x).density := by
  have dv := divides_sym h.dvd
  have three' := three.trans (Nat.le_of_dvd (NeZero.pos _) dv.size)
  have chart {c : Chain n} {t} {x : Coord n} (m : t ∈ c.times M') (p : x.Proper) (e : c.ball _ t = d'.ball x) :
      ∃ γ b, Chart.Meets ⟨b, d'.turn γ, three'⟩ c t (x.act γ) := by
    obtain ⟨R, k⟩ := exists_heightLE (d'.rank_ball x)
    exact ((d'.heightLE_ball p).1 k).imp fun γ k => ⟨.about k, m, (Box.about k).center_mem, e.trans (d'.ball_turn p γ).symm⟩
  have turn (γ) : (d'.turn γ).Clean ↔ d'.Clean := and_congr_right' (Units.isUnit_mul_units d'.cell (GeneralLinearGroup.map (Int.castRingHom (ZMod (Window.sym M').size)) γ))
  by_cases cl : d'.Clean
  · refine ⟨⟨⊥, d'.cell.map dv.reduce⟩, .id .., 1, 1, one_pos, fun f m p e => ⟨by simp, ?_, by simp [Datum.density_ball _ p, cl.1]⟩⟩
    obtain ⟨γ, b, k⟩ := chart m p e
    refine (h.meets (U := ⟨b, .turn ⟨⊥, d'.cell.map dv.reduce⟩ γ, three⟩) f ⟨dv, by rfl, by exact (turn γ).2 cl, ?_⟩ k).ball.trans (Datum.ball_turn p ..)
    simp only [Datum.turn, Matrix.map_mul, Matrix.map_map, Function.comp_def, map_intCast]
  have sharp {c : Chain n} {t} {x : Coord n} (m : t ∈ c.times M') (p : x.Proper) (e : c.ball _ t = d'.ball x) : c.z = 0 ∧ ∃ g : GL (Fin n) ℝ, x = .mk g.1 0 0 := by
    obtain ⟨γ, b, k⟩ := chart m p e
    have s := c.z_nonneg.eq_or_lt'.resolve_right fun s => cl ((turn γ).1 (k.clean s))
    exact ⟨s, exists_gl p (e ▸ isSharp_of_z s _ t)⟩
  by_cases ex : ∃ (c : Chain n) (t : ℝ) (x : Coord n), c.IsFixed ∧ t ∈ c.times M' ∧ x.Proper ∧ c.ball _ t = d'.ball x; swap
  · exact ⟨⟨⊥, 1⟩, 0, 1, 1, one_pos, fun f m p e => (ex ⟨_, _, _, f, m, p, e⟩).elim⟩
  obtain ⟨c, t, x, f, m, p, e⟩ := ex
  obtain ⟨s, g, rfl⟩ := sharp m p e
  obtain ⟨d, y, k⟩ := h.exists_twisted f s m e
  obtain ⟨A, loss⟩ := exists_loss (realGL (multGL n (T.gen c.prime))) (g⁻¹ * (realGL (multGL n (T.gen c.prime)))⁻¹ * y)
  have pos {N} (d : Datum n N) (x) := density_pos (d.rank_ball x)
  have ratio (d : Datum n (.sym M)) (b g g' y : GL (Fin n) ℝ) : (d.ball (.mk (b * (g' * g⁻¹) * b⁻¹ * y).1 0 0)).density * (d'.ball (.mk g.1 0 0)).density =
      (d.ball (.mk y.1 0 0)).density * (d'.ball (.mk g'.1 0 0)).density := by
    simp only [density_gl, ← GeneralLinearGroup.val_det_apply, map_mul, map_inv, mul_inv_cancel_comm]
    have := abs_ne_zero.2 g.det.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, abs_mul, abs_inv]; field_simp
  refine ⟨d, between (realGL (multGL n (T.gen c.prime))).1 (g⁻¹ * (realGL (multGL n (T.gen c.prime)))⁻¹ * y).1, A, _,
    div_pos (pos d (.mk y.1 0 0)) (pos d' (.mk g.1 0 0)), fun {c' t' x} f' m' p' e' => ?_⟩
  obtain ⟨s', g', rfl⟩ := sharp m' p' e'
  refine ⟨loss _, ?_⟩
  have u := ball_moved f m f' m' s s' (h.gen _) e e' k
  rw [between_apply, Coord.g_mk, ← Units.val_mul, ← Units.val_mul, show ∀ b, b * g' * (g⁻¹ * b⁻¹ * y) = b * (g' * g⁻¹) * b⁻¹ * y from fun _ => by group]
  refine ⟨?_, by rw [div_mul_eq_mul_div, eq_div_iff (pos ..).ne', ratio]⟩
  obtain ⟨d₁, y', k'⟩ := h.exists_twisted f' s' m' e'
  have l := (precedes (N := .sym M) (moved_mem f m _) (moved_le f m s (T.le _ c'.prime))).density_le
  rw [ball_moved f' m' f m s' s (h.gen _) e' e k', k, ← mul_le_mul_iff_left₀ (pos d' (.mk g'.1 0 0)), ratio, ← ratio d (realGL (multGL n (T.gen c.prime))) g,
    mul_le_mul_iff_left₀ (pos ..)] at l
  rw [← u, time_sharp s']
  exact (isSharp_of_z s' ..).eq_of_density (isSharp_of_z s' ..) (points_mono s' (moved_mem f' m' _) (moved_le f' m' s' (T.le ..)))
    (by rw [u, k']; exact l.trans_lt (lt_two_mul_self (pos ..)))

theorem exists_partner (three : 3 ≤ (Window.sym M).size) {P : Type} {c : P → Chain n} (f : ∀ p, (c p).IsFixed) :
    ∃ σ : Partner c (.sym M) (.sym M'), σ.time = fun p => T.time M M' (c p) := by
  obtain ⟨C, k⟩ := h.exists_power
  choose d L A r pos e using h.exists_frame three
  exact ⟨⟨_, C, fun m => (k (f _) m).1, fun m => (k (f _) m).2, fun d => ⟨r d, pos d, fun p t m x q b => by rw [(e d (f p) m q b).2.1, (e d (f p) m q b).2.2]⟩,
    d, L, A, fun m s b => (e _ (f _) m s.proper b).imp (· _ s) And.left⟩, rfl⟩

end High
end Twister
end Grand.Series.Twist
