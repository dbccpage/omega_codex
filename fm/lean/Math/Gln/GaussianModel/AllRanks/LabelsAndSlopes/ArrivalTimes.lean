import Gln.GaussianModel.AllRanks.LabelsAndSlopes.ChartLattices
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.NearUnits
import Gln.GaussianModel.AllRanks.Limit.PlaceSymmetries
import Gln.GaussianModel.AllRanks.GeneratingSeries.PoissonConverse.Lemmas

namespace Grand.Label
open Matrix Set Tube Entry Limit Schwartz 𝔸
open scoped SchwartzMap
variable {n : ℕ} {P : Type} [Places n P] {N : Window} (U : Chart n N) {c : Chain n} {φ : Test (Fin n) ℝ} {a : (Fin n → ℤ) × N.Cell n}

theorem norm_sub_le_size (f : 𝓢(Euc (Fin n), ℝ)) {j k : ℕ} (h : j ≤ k) {u v} {A B : ℝ} (hA : 0 < A) (l : ∀ x, ‖x - u‖ ≤ ‖v - u‖ → A ≤ B * (1 + ‖x‖)) :
    ‖iteratedFDeriv ℝ j f v - iteratedFDeriv ℝ j f u‖ ≤ (B / A) ^ k * size (k + 1) f * ‖v - u‖ := by
  refine (convex_closedBall u ‖v - u‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (f.smooth (j + 1)).differentiable_iteratedFDeriv (mod_cast j.lt_add_one) x) (fun x hx => ?_) (by simp) (mem_closedBall_iff_norm.2 le_rfl)
  have o : 1 ≤ B / A * (1 + ‖x‖) := by rw [div_mul_eq_mul_div, one_le_div hA]; exact l x (mem_closedBall_iff_norm.1 hx)
  have p : 0 < B / A := pos_of_mul_pos_left (one_pos.trans_le o) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_size f (Nat.succ_le_succ h) x) (by positivity))
  rw [norm_fderiv_iteratedFDeriv, ← mul_assoc, pow_succ, ← mul_assoc, ← mul_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ o) (by simp))

theorem seminorm_translate_sub_le (φ : Test (Fin n) ℝ) (v : Euc (Fin n)) (k : ℕ) :
    (Test.translate (vec v 0) φ - φ).seminorm k ≤ (1 + ‖v‖) ^ k * φ.seminorm (k + 1) * ‖v‖ := by
  refine Test.seminorm_le_iff.2 fun y => size_le_iff.2 fun j hj u => ?_
  have e : ⇑((Test.translate (vec v 0) φ - φ).slice y) = (fun u => φ.slice y (u - v)) - ⇑(φ.slice y) :=
    funext fun u => congrArg (fun y' => φ (vec (u - v) y') - φ (vec u y)) (sub_zero y)
  have := norm_sub_le_size (φ.slice y) hj (u := u) (v := u - v) (A := 1 + ‖u‖) (B := 1 + ‖v‖) (by positivity) fun x hx => by
    rw [sub_sub_cancel_left, norm_neg] at hx
    linarith [norm_le_norm_add_norm_sub x u, mul_nonneg (norm_nonneg v) (norm_nonneg x)]
  rw [e, iteratedFDeriv_sub_apply (by exact (((φ.slice y).smooth j).comp (contDiff_id.sub contDiff_const)).contDiffAt) ((φ.slice y).smooth j).contDiffAt,
    iteratedFDeriv_comp_sub, ← le_div_iff₀' (by positivity), mul_div_right_comm, mul_div_right_comm, ← div_pow]
  rw [sub_sub_cancel_left, norm_neg] at this
  exact this.trans (by gcongr; exact φ.size_le_seminorm _ _)

variable (P N) in
theorem exists_entry_bounds (w : ℝ) : ∃ k : ℕ, ∃ C ≥ 0, ∀ R ≥ 1, ∀ u v a, ‖u‖ ≤ R → ‖v‖ ≤ R → SizeLE (fun p : P => entry (chain p) N 1 w (u, a)) (C * R ^ k) ∧
    SizeLE (fun p : P => entry (chain p) N 1 w (u, a) - entry (chain p) N 1 w (v, a)) (C * R ^ k * ‖v - u‖) := by
  let f := Entry.round (Euc (Fin n)) w
  let k := order P
  have lv (x : N.Point n) : (bump f N.mod (N.point x)).level ∣ N.size := level_bump_dvd (by
    refine mem_lattice.2 fun i => algebraMap_mem_multiples.2 ⟨N.mod * (x.2 i).val, ?_⟩
    have := NeZero.ne (N.mod : ℚ)
    rw [show (N.size : ℚ) = N.den * N.mod from mod_cast N.den_mul_mod.symm]; simp only [Int.cast_mul, Int.cast_natCast]; field_simp)
    (Dvd.intro_left _ N.den_mul_mod)
  have s := size_nonneg (k + 1) f
  refine ⟨2 * k + 1, N.size ^ k * (2 * 3 ^ (2 * k + 1) * size (k + 1) f), by positivity, fun R hR u v a hu hv => ?_⟩
  have sn (x : N.Point n) (h : ‖x.1‖ ≤ R) : (bump f N.mod (N.point x)).seminorm (k + 1) ≤ (3 * R) ^ (k + 1) * size (k + 1) f :=
    (Test.seminorm_translate_le ..).trans <| mul_le_mul (pow_le_pow_left₀ (by positivity) (show 1 + ‖x.1‖ ≤ _ by linarith) _)
      (Test.seminorm_cell_le ..) (Test.seminorm_nonneg ..) (by positivity)
  simp only [entry_one, gap_eq]
  constructor
  · rw [← Window.point_zero (N := N)]
    refine (sizeLE_G _).mono <| (Test.gauge_le (Test.level_sub_dvd (lv _) (lv _)) N.size_ne_zero <| (Test.seminorm_mono _ k.le_succ).trans <|
      (Test.seminorm_sub_le ..).trans (add_le_add (sn 0 (by simpa using (norm_nonneg u).trans hu)) (sn (u, a) hu))).trans ?_
    have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (a := 3 * R) (by linarith) (by omega : k + 1 ≤ 2 * k + 1)) s
    rw [mul_pow 3 R (2 * k + 1)] at this
    rw [mul_assoc _ _ (R ^ _)]; gcongr; linarith
  · have e : bump f N.mod (N.point (v, a)) = Test.translate (vec (v - u) 0) (bump f N.mod (N.point (u, a))) := by
      rw [← bump_add]; congr 1; ext i <;> simp [Window.point]
    have b := (seminorm_translate_sub_le (bump f N.mod (N.point (u, a))) (v - u) k).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (b := 3 * R) (by positivity) (by linarith [norm_sub_le v u]) k) (sn (u, a) hu) (Test.seminorm_nonneg ..) (by positivity)) (norm_nonneg _)
    rw [← e] at b
    refine ((sizeLE_G _).mono ((Test.gauge_le (Test.level_sub_dvd (lv _) (lv _)) N.size_ne_zero b).trans ?_)).congr fun p => by simp [f]
    exact (le_mul_of_one_le_left (by positivity) one_le_two).trans_eq (by ring)

variable (P) in
abbrev placesNotOverInfinity : Set P := {p | U.IsSharp (chain p)}

abbrev LipOn (w : P → ℝ) : Prop := Lip (fun p => cols U (chain p)) (placesNotOverInfinity P U) w

abbrev TrivialOn (v : P → ℝ) : Prop := Trivial (fun p => cols U (chain p)) (placesNotOverInfinity P U) v

noncomputable def arr (a : (Fin n → ℤ) × N.Cell n) (c : Chain n) : ℝ := entryTime c N (Datum.point N (U.g c) a)

variable (P) in
theorem exists_trivialLE_arrivalTime : ∃ (k : ℕ) (C : ℝ), ∀ a ∈ U.datum.atoms,
    TrivialLE (fun p => cols U (chain p)) (placesNotOverInfinity P U) (fun p => arr U a (chain p)) (C * (1 + ‖pt a.1‖) ^ k) := by
  obtain ⟨k, C, hC, h⟩ := exists_entry_bounds P N (spacing U / 2)
  obtain ⟨B, hB, le⟩ := exists_norm_pos_le U
  refine ⟨k + 1, C * B ^ k * (n + 1), fun a ha q _ δ hδ => ?_⟩
  have o : 1 ≤ 1 + ‖pt a.1‖ := by simp
  replace le (c) : ‖pos U c (pt a.1)‖ ≤ B * (1 + ‖pt a.1‖) := (le c _).trans (by linarith)
  replace h (c) := h _ (one_le_mul_of_one_le_of_one_le hB o) _ _ a.2 (le c) (le (chain q))
  rw [show C * B ^ k * (n + 1) * (1 + ‖pt a.1‖) ^ (k + 1) = C * (B * (1 + ‖pt a.1‖)) ^ k * ((n + 1) * (1 + ‖pt a.1‖)) by rw [mul_pow]; ring]
  refine ⟨_, by simpa only [entry_one] using G_mem_units _,
    (h (chain q)).1.mono (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (by simp) o)), fun p hp d => ?_⟩
  have r := spacing_pos U
  simp only [arr]
  rw [entryTime_eq_entry hp.z_eq (enter_mem hp) (half_pos r) (fun y m => eq_of_within hp (half_lt_self r) (atoms_enter hp ▸ m) (zero_mem _))
    (atoms_enter hp ▸ point_mem U _ ha), point_eq]
  refine (h (chain p)).2.mono ?_ p
  rw [mul_assoc _ _ δ, mul_right_comm _ _ δ]; gcongr
  refine (norm_pos_sub_le ..).trans ?_
  rw [dist_comm]; gcongr <;> simp

theorem trivialOn_arrivalTime (ha : a ∈ U.datum.atoms) : TrivialOn U fun p : P => arr U a (chain p) := let ⟨_, _, h⟩ := exists_trivialLE_arrivalTime P U; ⟨_, h a ha⟩

variable (P) in
theorem exists_lipschitzBound_apply (φ : Test (Fin n) ℝ) (k : ℕ) : ∃ C, ∀ a,
    LipschitzBound (fun p => cols U (chain p)) (placesNotOverInfinity P U) (fun p => φ (N.point (Datum.point N (U.g (chain p)) a))) (C * ((1 + ‖pt a.1‖) ^ k)⁻¹) := by
  have r := spacing_pos U
  have s := φ.seminorm_nonneg (k + 2)
  obtain ⟨B, hB, e⟩ : ∃ B ≥ 1, 2 ≤ B * spacing U := ⟨max 1 (2 / spacing U), le_max_left _ _, (div_le_iff₀ r).1 (le_max_right _ _)⟩
  refine ⟨B ^ (k + 1) * φ.seminorm (k + 2) * (n + 1), fun a p hp => ?_⟩
  have o : 1 ≤ 1 + ‖pt a.1‖ := by simp
  have far (x) (hx : ‖x - pos U (chain p) (pt a.1)‖ ≤ spacing U / 100 * ‖pt a.1‖) : 1 + ‖pt a.1‖ ≤ B * (1 + ‖x‖) := by
    have : spacing U * ‖pt a.1‖ ≤ 2 * ‖x‖ := by linarith [norm_le_norm_add_norm_sub x (pos U (chain p) (pt a.1)), le_norm_pos hp (pt a.1), norm_nonneg x]
    linarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans hB), mul_le_mul_of_nonneg_right e (norm_nonneg (pt a.1))]
  rw [show B ^ (k + 1) * φ.seminorm (k + 2) * (n + 1) * ((1 + ‖pt a.1‖) ^ k)⁻¹ =
    (B / (1 + ‖pt a.1‖)) ^ (k + 1) * φ.seminorm (k + 2) * ((n + 1) * (1 + ‖pt a.1‖)) by rw [div_pow, pow_succ (1 + _)]; field_simp]
  simp only [point_eq]
  refine ⟨le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (by simp) o)), fun q _ => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ((φ.le_seminorm (k + 1) (N.point (pos U (chain p) (pt a.1), a.2))).trans
      (φ.seminorm_mono (k + 1).le_succ)) (by positivity))
    rw [← mul_assoc, ← mul_pow, div_mul_eq_mul_div]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ ((one_le_div (by positivity)).2 (far (pos U _ _) (by rw [sub_self, norm_zero]; positivity))))
  have := norm_sub_le_size (φ.slice (N.lift a.2)) (k + 1).zero_le (one_pos.trans_le o) fun x hx => far x (hx.trans (norm_pos_sub_le' U (chain q) (chain p) _))
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp, ← map_sub, LinearIsometryEquiv.norm_map] at this
  rw [abs_sub_comm, mul_assoc _ _ (dist _ _), mul_right_comm _ _ (dist _ _), dist_comm]
  refine this.trans ?_
  gcongr; · exact φ.size_le_seminorm _ _
  exact (norm_pos_sub_le ..).trans (by gcongr <;> simp)

theorem exists_summable_atoms : ∃ d : ℕ, Summable fun a : U.datum.atoms => ((1 + ‖pt a.1.1‖) ^ d)⁻¹ := by
  obtain ⟨d, h⟩ := Series.Converse.exists_summable (ι := Fin n)
  have := h.mul_of_nonneg (Summable.of_finite (f := fun _ : N.Cell n => 1)) (fun _ => by positivity) fun _ => zero_le_one
  exact ⟨d, (this.subtype _).congr fun _ => mul_one _⟩

variable {U} in
theorem hasSum_atoms (h : U.IsSharp c) (F : N.Point n → ℝ) {s : ℝ} :
    HasSum (fun a : U.datum.atoms => F (Datum.point N (U.g c) a)) s ↔ HasSum (fun x : c.atoms N (U.enter c) => F x) s := by
  rw [atoms_enter h]
  exact (U.datum.atoms.equivMapOfInjective (Datum.point N (U.g c))
    ((injective_iff_map_eq_zero _).2 fun _ => not_imp_not.1 (point_ne_zero h))).toEquiv.hasSum_iff (f := fun x => F x.1)

theorem lipOn_mass (f : N.Fits φ) : LipOn U fun p : P => (U.ball (chain p)).mass φ := by
  obtain ⟨d, s⟩ := exists_summable_atoms U
  obtain ⟨C, h⟩ := exists_lipschitzBound_apply P U φ d
  have sum {c} (h : U.IsSharp c) := (hasSum_atoms h fun x => φ (N.point x)).2 (mass_eq h f ⟨le_rfl, h.enter_lt⟩ ▸ c.hasSum_mass N h.z_eq (enter_mem h) f)
  exact ⟨_, fun p hp => ⟨(sum hp).norm_le_of_bounded (s.hasSum.mul_left C) fun a => (h a p hp).1,
    fun q hq => ((sum hp).sub (sum hq)).norm_le_of_bounded ((s.hasSum.mul_left C).mul_right _) fun a => (h a p hp).2 q hq⟩⟩

theorem trivialOn_before (f : N.Fits φ) :
    TrivialOn U fun p : P => (chain p).before N.mod (U.enter (chain p)) φ - (U.ball (chain p)).mass φ * U.enter (chain p) := by
  obtain ⟨d, s⟩ := exists_summable_atoms U
  obtain ⟨k, C, h⟩ := exists_trivialLE_arrivalTime P U
  obtain ⟨B, l⟩ := exists_lipschitzBound_apply P U φ (k + d)
  have t (a : U.datum.atoms) := (h a a.2).mul (l a)
  replace s : Summable fun a : U.datum.atoms => 2 * (B * ((1 + ‖pt a.1.1‖) ^ (k + d))⁻¹) * (C * (1 + ‖pt a.1.1‖) ^ k) :=
    (s.mul_left (2 * B * C)).congr fun a => by rw [pow_add]; field_simp
  refine (Trivial.of_hasSum t s fun p hp => ?_).neg.congr fun p _ => neg_sub _ _
  have e := @hasSum_atoms _ _ _ _ hp fun x => φ (N.point x) * entryTime (chain p) N x
  rw [← mass_eq hp f ⟨le_rfl, hp.enter_lt⟩]
  exact e.2 (hasSum_entryTime hp.z_eq (enter_mem hp) f (e.1 (((s.mul_left 2).mul_right _).of_norm_bounded fun a => (t a).abs_le hp).hasSum).summable)

theorem trivialOn_half {k : ℤ} (A : U.Adapted k) (a : ℝ) (f : N.Fits φ) :
    TrivialOn U fun p : P => half (exactCut N k a) φ (chain p) - (U.ball (chain p)).mass φ * U.cutTime k (chain p) :=
  (trivialOn_before U f).congr fun p hp => by rw [hp.half_eq A a f, hp.before_eq f (hp.cutTime_mem k)]; ring

end Grand.Label
