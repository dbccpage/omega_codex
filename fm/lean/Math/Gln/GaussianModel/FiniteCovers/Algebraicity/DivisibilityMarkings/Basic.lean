import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.Cokernels

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

structure Div (I : Index) (X : Primes) where
  s : PrimeSet I
  good : ∀ p ∈ s, p.Has X.Good

variable {I : Index} {X : Primes} {S : Type*} [Plots I S]

instance : Plots I (Div I X) := .induced Div.s

abbrev Div.B (D : Div I X) : Marking X Unit (int I) := .dvd D.s D.good 1

def Div.Below (D : Div I X) (m : I.K) : Prop := ∀ p ∈ D.s, p.log ≤ m

theorem Div.Below.pos {D : Div I X} {m} (h : D.Below m) : 0 < m := let ⟨p, k⟩ := D.s.exists_mem; p.log_pos.trans_le (h p k)
theorem Div.Below.mono {D : Div I X} {m m'} (h : D.Below m) (le : m ≤ m') : D.Below m' := fun p k => (h p k).trans le

theorem Div.Below.logConductor_le {D : Div I X} {m} (h : D.Below m) {p : I.P} (le : (I.logU + p.log).log ≤ m.log + D.s.logCard) :
    D.B.logConductor p ≤ (2 * m).log + D.s.logCard := by
  have a := I.isTameRepresentative_logU.add p.is_log
  have a₀ := add_pos I.large_logU.pos p.log_pos
  have b := D.s.is_mean (f := P.log) (r := fun _ k => Real.log k) fun q _ => q.is_log
  have b₀ : 0 < D.s.family.mean P.log := one_half_pos.trans_le (D.s.family.le_mean fun q _ => q.half_le_log)
  have c := (a.log a₀).max ((b.log b₀).add D.s.is_logCard)
  have d := ((I.is_ofNat 2).log two_pos).add c
  have key : ∀ {x y z : ℝ}, 0 < x → 0 < y / z → 0 < z → max x.log ((y / z).log + z.log) ≤ (x + y).log ∧
      (x + y).log ≤ Real.log 2 + max x.log ((y / z).log + z.log) := fun {x y z} hx hy hz => by
    rw [← Real.log_mul hy.ne' hz.ne', div_mul_cancel₀ _ hz.ne']
    have hy := (div_pos_iff_of_pos_right hz).1 hy
    refine ⟨max_le (by gcongr; linarith) (by gcongr; linarith), ?_⟩
    rw [add_max, ← Real.log_mul two_ne_zero hx.ne', ← Real.log_mul two_ne_zero hy.ne', le_max_iff]
    exact (le_total y x).imp (fun _ => Real.log_le_log (by positivity) (by linarith)) fun _ => Real.log_le_log (by positivity) (by linarith)
  have k := ((a.eventually_pos a₀).and (b.eventually_pos b₀)).mono fun i k =>
    key k.1 k.2 (Nat.cast_pos.2 (D.s.nonempty i).card_pos)
  have e : I.IsTameRepresentative (fun i => Real.log (Real.log (I.U i) + Real.log (p.out i) + ∑ q ∈ D.s.set i, Real.log q)) (D.B.logConductor p) :=
    ⟨(c.tame.abs.max d.tame.abs).of_le (k.mono fun i k => abs_le_max_abs_abs k.1 k.2), by simp [Marking.logConductor]⟩
  refine (e.le d (k.mono fun _ k => k.2)).trans ?_
  rw [K.log_mul two_pos h.pos, add_assoc]
  gcongr
  exact max_le le (by gcongr; exact D.s.family.mean_le fun q k => h q (by simpa using k))

def Pretheory.reward (T : Pretheory I X) (s : PrimeSet I) (θ w δ : I.K) (Y : T.gen.Noise (int I)) : I.K :=
  s.family.mean fun p => (T.marking₂ p none δ).coker w (p.pow θ) (T.hat Y)

@[fun_prop] theorem Internal.coker {T : Theory I X} {p : S → I.P} {δ w : S → I.K} {N : S → I.Z} {Y : S → T.loc.Noise (int I)}
    (hp : Internal p) (hδ : Internal δ) (hw : Internal w) (hN : Internal N) (hY : Internal Y) :
    Internal fun x => (T.marking₂ (p x) none (δ x)).coker (w x) (N x) (Y x) := by unfold Rank.coker; fun_prop

@[fun_prop] theorem Internal.reward {T : Theory I X} {s θ} {δ w : S → I.K} {Y : S → T.gen.Noise (int I)} (hw : Internal w)
    (hδ : Internal δ) (hY : Internal Y) : Internal fun x => T.reward s θ (w x) (δ x) (Y x) := by
  unfold Pretheory.reward; fun_prop

namespace Theory
variable (T : Theory I X) (D : Div I X) {s : PrimeSet I} {Y Z : T.gen.Noise (int I)} {θ w w' ξ ξ' δ δ' u u' m H : I.K}

theorem gap_β_hat (p γ δ) (hY : Y ≤ T.gen.β w) : (T.marking₂ p γ δ).gap (T.loc.β w) (T.hat Y) = T.rk.gap (T.gen.β w) Y := by
  rw [Rank.gap_of_ge _ (T.hat_le_β hY), Rank.gap_of_ge _ hY, T.dim_hat, Rank.dim_β_eq_max, Rank.dim_β_eq_max]

theorem coker_anti_depth (p γ N) (hY : Y ≤ T.gen.β w) (h : δ ≤ δ') :
    (T.marking₂ p γ δ').coker w N (T.hat Y) ≤ (T.marking₂ p γ δ).coker w N (T.hat Y) := by
  simpa [Rank.coker] using T.coker_anti p γ (N • T.loc.β (w - N.size) ⊔ T.hat Y) (Y := T.gen.β w)
    (by simpa using ⟨smul_β_le (by simp), T.hat_le_β hY⟩) h

theorem reward_nonneg (s θ w δ Y) : 0 ≤ T.reward s θ w δ Y := s.family.mean_nonneg fun _ _ => Rank.coker_nonneg ..

theorem reward_le_gap (s θ δ) (hY : Y ≤ T.gen.β w) : T.reward s θ w δ Y ≤ T.rk.gap (T.gen.β w) Y :=
  s.family.mean_le fun _ _ => (Rank.coker_le_gap_β ..).trans (T.gap_β_hat _ _ _ hY).le

theorem reward_le (w δ Y) (h : ∀ p ∈ s, p.log ≤ m) : T.reward s 1 w δ Y ≤ m :=
  s.family.mean_le fun p k => (Rank.coker_le_size _ _ _ (p.pow_ne_zero 1)).trans (by
    simpa [p.size_pow zero_le_one] using h p (by simpa using k))

theorem reward_anti_depth (s θ) (hY : Y ≤ T.gen.β w) (h : δ ≤ δ') : T.reward s θ w δ' Y ≤ T.reward s θ w δ Y :=
  s.family.mean_mono fun _ _ => T.coker_anti_depth _ _ _ hY h

theorem reward_le_add (s θ w δ Y Z) : T.reward s θ w δ Z ≤ T.reward s θ w δ Y + T.rk.gap Y Z := by
  refine (s.family.mean_mono (g := fun p => (T.marking₂ p none δ).coker w (p.pow θ) (T.hat Y) + T.rk.gap Y Z) fun p _ =>
    (Rank.coker_le_add _ _ _ (T.hat Y) _).trans (add_le_add le_rfl (T.gap_hat_le ..))).trans ?_
  rw [s.family.mean_add, Family.mean_const]
  rfl

theorem reward_anti (δ) (hw : ∀ p ∈ s, p.log ≤ w) (hZ : Z ≤ T.gen.β w') (h : Y ≤ Z) :
    T.reward s 1 w' δ Z ≤ T.reward s 1 w δ Y :=
  s.family.mean_mono fun p k => Rank.coker_le_of_le _ (p.pow_ne_zero 1)
    (by simpa [p.size_pow zero_le_one] using hw p (by simpa using k)) (T.hat_le_β hZ) (T.hat_mono h)

theorem gain_eq_reward (good ξ) (hθ : 0 ≤ θ) (hw : ∀ p ∈ s, θ * p.log ≤ w) (hY : Y ≤ T.gen.β w) :
    T.gain (.dvd s good θ) ξ Y = T.reward s θ w (ξ - s.logCard) Y - θ * s.family.mean P.log := by
  have := s.family.mean_congr fun p k => ((T.marking₂ p none (ξ - s.logCard)).coker_add_gap' (p.pow_ne_zero θ)
    ((p.size_pow hθ).trans_le (hw p (by simpa using k))) (T.hat_le_β hY)).trans (p.size_pow hθ)
  rw [s.family.mean_add, s.family.mean_const_mul _] at this
  rw [T.gain_dvd _ _ _ hY, Pretheory.reward]
  linarith

theorem degree_dvd (good) (hθ : 0 ≤ θ) (hw : ∀ p ∈ s, θ * p.log ≤ w) : T.degree (.dvd s good θ) w = -(θ * s.family.mean P.log) := by
  have := (T.reward_le_gap s θ (0 - s.logCard) (le_refl (T.gen.β w))).trans (Rank.gap_self ..).le
  rw [Pretheory.degree, Marking.dvd_width, box_zero, T.gain_eq_reward _ _ hθ hw le_rfl, this.antisymm (T.reward_nonneg ..), zero_sub]

theorem reward_le_h1 (good u) (hθ : 0 ≤ θ) (hw : ∀ p ∈ s, θ * p.log ≤ w) (hY : Y ≤ T.gen.β w) (h : T.Ht ξ Y H) :
    T.reward s θ w (ξ - s.logCard) Y - H - u * T.rk.gap (T.gen.β w) Y ≤ T.h1 (.dvd s good θ) w u := by
  have := T.le_h1 (.dvd s good θ) u (t := w) (by simpa using hY) h
  rw [T.gain_eq_reward _ _ hθ hw hY, T.degree_dvd _ hθ hw, Marking.dvd_width, box_zero, ← Rank.gap_of_ge _ hY] at this
  linarith

theorem piece_le_β (w ξ u) : T.piece D.B w ξ u ≤ T.gen.β w := by simpa using T.piece_le D.B w ξ u
theorem gap_piece (w ξ u) : T.rk.gap (T.gen.β w) (T.piece D.B w ξ u) = T.corank D.B w ξ u := by simp [T.corank_eq]

theorem gap_hat_piece (p γ δ w ξ u) : (T.marking₂ p γ δ).gap (T.loc.β w) (T.hat (T.piece D.B w ξ u)) = T.corank D.B w ξ u := by
  rw [T.gap_β_hat _ _ _ (T.piece_le_β ..), gap_piece]

theorem h1_le_corank (w ξ) (h : 0 ≤ u) : T.h1 D.B w u ≤ T.corank D.B w ξ u := by
  have := T.height_le_corank D.B w ξ u
  rw [Marking.dvd_down] at this
  linarith [T.height_nonneg D.B w ξ u, mul_nonneg h (T.corank_nonneg D.B w ξ u)]

theorem height_le_corank' (w ξ) (h : 0 ≤ u) : T.height D.B w ξ u ≤ T.corank D.B w ξ u := by
  have := T.height_le_corank D.B w ξ u
  rw [Marking.dvd_down] at this
  linarith [T.h1_nonneg D.B w u, mul_nonneg h (T.corank_nonneg D.B w ξ u)]

theorem ht_corank (w ξ) (h : 0 ≤ u) : T.Ht ξ (T.piece D.B w ξ u) (T.corank D.B w ξ u) :=
  (T.ht_piece ..).mono (T.height_le_corank' D w ξ h)

theorem piece_le_lower {a : I.K} (w) (le : ξ' ≤ ξ) (pos : 0 < a) (near : ξ ≤ ξ' + a.log) (hu : 0 ≤ u) (lt : a * u < u') :
    T.piece D.B w ξ u ≤ T.piece D.B w ξ' u' := by
  obtain ⟨c, c₀, e⟩ := K.exists_log_eq (a := ξ - ξ') (b := a) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have c₁ : 1 ≤ c := (K.log_le_log_iff one_pos c₀).1 (by simpa [e])
  have c₂ : c ≤ a := (K.log_le_log_iff c₀ pos).1 (by linarith)
  have := T.map_piece_le (Marking.maps_dvd D.s D.good 1 1 (inv_pos.2 c₀) (inv_le_one_of_one_le₀ c₁)) ξ (t := w) (t' := w)
    (by simp [← Noise.smul_def]) ((lt_inv_mul_iff₀ c₀).2 ((mul_le_mul_of_nonneg_right c₂ hu).trans_lt lt))
  simpa [← Noise.smul_def, e] using this

variable {D}

theorem h1_eq_reward (h : D.Below w) (ξ u) :
    T.h1 D.B w u = T.reward D.s 1 w (ξ - D.s.logCard) (T.piece D.B w ξ u) - T.height D.B w ξ u - u * T.corank D.B w ξ u := by
  have hw : ∀ p ∈ D.s, 1 * p.log ≤ w := fun p k => by simpa using h p k
  rw [T.h1_eq _ _ ξ, T.gain_eq_reward _ _ zero_le_one hw (T.piece_le_β ..), T.degree_dvd _ zero_le_one hw]
  ring

theorem h1_add_corank_le (h : D.Below m) (hw : m ≤ w) (ξ u) : T.h1 D.B w u + u * T.corank D.B w ξ u ≤ m := by
  linarith [T.h1_eq_reward (h.mono hw) ξ u, T.height_nonneg D.B w ξ u, T.reward_le w (ξ - D.s.logCard) (T.piece D.B w ξ u) h]

end Theory
end FiniteCoverTheory.DivisibilityMarkings
