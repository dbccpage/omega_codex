import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.Folner
import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.ThinVectors

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Plane.Band Entropy Equiv MeasureTheory

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} {Ω Ω' I : Type} {a n n₀ : ℕ}

def adds (l : Lens Ω (I → DigitLevel a n)) : AddChar (I → Move a) (Perm Ω) where
  toFun m := l.perm (Equiv.addRight fun i => Vec.of (m i))
  map_zero_eq_one' := by rw [← map_one l.perm]; congr 1; ext; simp
  map_add_eq_mul' _ _ := by rw [← map_mul]; congr 1; ext; simp; ring

theorem adds_apply (l : Lens Ω (I → DigitLevel a n)) (m x) : adds l m x = l.set (fun i => l.get x i + Vec.of (m i)) x := rfl
@[simp] theorem get_adds (l : Lens Ω (I → DigitLevel a n)) (m x i) : l.get (adds l m x) i = l.get x i + Vec.of (m i) := by simp [adds_apply]

variable (Ω I a n) in
structure Pair (n₀ : ℕ) where
  top : Lens Ω (I → DigitLevel a n)
  low : AddChar (I → Move a) (Perm Ω)
  avoids (m) : Avoids top (low m)

namespace Pair
variable (R : Pair Ω I a n n₀)

theorem commute (m m') : Commute (R.low m) (adds R.top m') := (R.avoids m).commute _

def link : AddChar (I → Move a) (Perm Ω) where
  toFun m := adds R.top ((lift n n₀).compLeft I m) * (R.low m)⁻¹
  map_zero_eq_one' := by simp only [map_zero, AddChar.map_zero_eq_one, inv_one, mul_one]
  map_add_eq_mul' _ _ := by
    simp only [← AddChar.map_neg_eq_inv, neg_add, map_add]
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, (R.commute ..).mul_mul_mul_comm]

theorem link_apply (m) : R.link m = adds R.top (fun i => lift n n₀ (m i)) * (R.low m)⁻¹ := rfl

theorem get_link (m x i) : R.top.get (R.link m x) i = R.top.get x i + Vec.of (lift n n₀ (m i)) := by
  rw [link_apply, Perm.mul_apply, get_adds, ← AddChar.map_neg_eq_inv, (R.avoids _).get]

end Pair

section
variable {B : P.Band} {X Y D : B.BandFlag} {b ε : ℝ}

theorem d2_add_add {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] (x y x' y' : GaussianFoundations.Flag α) :
    d2 (x + y) (x' + y') ≤ d2 x x' + d2 y y' := by
  grw [d2_triangle _ (x' + y), d2_add_le, add_comm x', add_comm x', d2_add_le]

theorem d2_mid_le (h : d2 X D ≤ ε) (k : d2 Y D ≤ ε) : d2 (mid X Y) D ≤ ε := by
  have : D = (2⁻¹ : ℝ) • (D + D) := by rw [GaussianFoundations.Flag.smul_add (h := by norm_num), ← GaussianFoundations.Flag.add_smul (h := by norm_num) (h' := by norm_num)]; norm_num
  rw [this, mid, d2_smul (h := by norm_num)]; linarith [d2_add_add X Y D D]

theorem d2_sq_le_dist (h : Size b X) (k : Size b Y) {m : ℝ} (p : 0 < m) : d2 X Y ^ 2 ≤ m * dist X Y + 16 * b ^ 4 / m ^ 2 := by
  obtain ⟨i, u⟩ := h.integral_le; obtain ⟨j, v⟩ := k.integral_le
  rw [← joint_fst X Y] at i u; rw [← joint_snd X Y] at j v
  rw [integral_map (by fun_prop) (by fun_prop)] at u v
  have i : Integrable (fun p : ℝ × ℝ => p.1 ^ 4) (joint X Y) := i.comp_measurable measurable_fst
  have j : Integrable (fun p : ℝ × ℝ => p.2 ^ 4) (joint X Y) := j.comp_measurable measurable_snd
  have w : Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) (joint X Y) := 
    (((joint_fst X Y ▸ X.integrable).comp_measurable measurable_fst).sub ((joint_snd X Y ▸ Y.integrable).comp_measurable measurable_snd)).abs
  rw [d2, Real.sq_sqrt (by positivity), dist_def]
  refine (integral_mono_of_nonneg (g := fun p : ℝ × ℝ => m * |p.1 - p.2| + 8 * (p.1 ^ 4 + p.2 ^ 4) / m ^ 2) (.of_forall fun p => sq_nonneg (p.1 - p.2)) (by fun_prop)
    (.of_forall fun ⟨s, t⟩ => ?_)).trans ?_
  · dsimp only
    rcases le_total |s - t| m with l | l
    · exact le_add_of_le_of_nonneg (by rw [← sq_abs, sq]; gcongr) (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).2 ?_)
      grw [l, sq_abs]; nlinarith [sq_nonneg ((s + t) ^ 2), sq_nonneg (s ^ 2 - t ^ 2)]
  · rw [integral_add (by fun_prop) (by fun_prop), integral_div, integral_const_mul, integral_const_mul, integral_add i j]
    gcongr _ + ?_ / _; linarith

end

variable [Linear Z] (T : Target P)

theorem mem_target {T : Target P} {z} (h : T.B.ψ z ≠ 0) : z ∈ T.H ∧ |Z.pos z| ≤ 1 :=
  (targetProfileOn_ne_zero.1 h).imp_right fun h => abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

theorem chi_ne {T : Target P} {z} (h : z ∈ T.H) : T.χ z ≠ 0 := fun e => (Real.exp_pos (Z.pos z)).ne (by simpa [e, Flow.exp] using T.norm h)

theorem exists_rounds (a : ℕ) : ∃ C : ℕ, ∀ R n : ℕ, 0 < R → ∃ ζ : Z → ℂ, Fine R (500 * n + C * R : ℕ) ζ ∧
    ∀ k ≥ C * R, ∀ z ∈ T.H, |Z.pos z| ≤ R → Rounds a k n (T.χ z) (ζ z) := by
  let χ : T.H.toSubgroup →* ℂ := ⟨⟨(T.χ ·), by simpa using T.real 0⟩, fun x y => T.mul _ x.2⟩
  let σ : ℂ →* Arr a := ⟨⟨monom, monom_one⟩, monom_mul⟩
  obtain ⟨K, one, size, lip⟩ := Linear.lipschitz_on T.H.isOpen (σ.comp χ) (continuous_pi fun k => by
    have := T.continuous; change Continuous fun x : T.H.toSubgroup => monom (T.χ x) k; unfold monom; fun_prop)
  obtain ⟨r, p, ball⟩ := Metric.isOpen_iff.1 T.H.isOpen 1 (one_mem T.H)
  obtain ⟨s, small⟩ := exists_pow_lt_of_lt_one p two_inv_lt_one
  obtain ⟨C, centre⟩ := exists_centres Z
  obtain ⟨A, big⟩ := pow_unbounded_of_one_lt (K * Real.exp (2 * K)) one_lt_two
  refine ⟨A + s + C + dim a + 1, fun R n pos => ?_⟩
  obtain ⟨c, fine, near⟩ := centre R (500 * n + A * R + s)
  refine ⟨_, (fine.comp T.χ).mono le_rfl (by norm_cast; nlinarith), fun k l z m b => ?_⟩
  have near := near z b
  have pos' : (1 : ℝ) ≤ R := mod_cast pos
  have bound {b : ℝ} (h : b ≤ 2 * R) : K * Real.exp (K * b) ≤ 2 ^ (A * R) := by
    grw [pow_mul, ← big, mul_pow, ← Real.exp_nat_mul, ← le_self_pow₀ one pos.ne', h]; apply le_of_eq; ring_nf
  have m' : c z ∈ T.H := by
    have : z⁻¹ * c z ∈ T.H := ball (by
      rw [Metric.mem_ball, ← inv_mul_cancel z, dist_mul_left]
      exact near.trans_lt ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt small))
    simpa using mul_mem m this
  have b' : |Z.pos (c z)| ≤ 2 * R := by
    have := (Z.abs_pos_sub_le _ _).trans (near.trans (pow_le_one₀ (by norm_num) (by norm_num)))
    linarith [abs_sub_abs_le_abs_sub (Z.pos (c z)) (Z.pos z)]
  have b : |Z.pos z| ≤ 2 * R := by linarith
  have inv (x) : σ.comp χ x⁻¹ = monom (T.χ x)⁻¹ := congrArg σ (map_inv χ x)
  have tame {z} (m : z ∈ T.H) (b : |Z.pos z| ≤ 2 * R) : Tame a k (T.χ z) := by
    have up (x : T.H.toSubgroup) (b : |Z.pos x| ≤ 2 * R) : Below k (σ.comp χ x) :=
      ⟨((size x).trans (bound b)).trans (by rw [zpow_natCast]; exact pow_le_pow_right₀ one_le_two (by nlinarith))⟩
    exact ⟨chi_ne m, by nlinarith, up ⟨z, m⟩ b, inv ⟨z, m⟩ ▸ up _ (by simpa)⟩
  refine ⟨tame m b, tame m' b', ⟨?_⟩⟩
  have := lip (2 * R) ⟨z, m⟩⁻¹ ⟨c z, m'⟩⁻¹ (by simpa) (by simpa)
  rw [inv, inv, Subgroup.coe_inv, Subgroup.coe_inv, dist_inv_inv, dist_comm] at this
  grw [this, bound le_rfl, near, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← two_add]; exact two_le_two

variable [Fact (G.sites ⊆ P.sitesᶜ)]

def NearlyFixedByThinTranslations (M : Model G Ω) (l : Lens Ω (I → DigitLevel a n)) (Y : T.B.BandFlag) : Prop :=
  Steady M (adds l) (fun z => {m | Thin (T.χ z) (2 * n) (-150 * n) (amount n m)}) (2 ^ (-64 * n : ℤ)) (2 ^ (-n : ℤ)) Y

structure Ready (M : Model G Ω) (R : Pair Ω I a n n₀) (x c b : ℝ) (Y : T.B.BandFlag) : Prop where
  uses : M.Uses Y
  cheap : T.FunctionalBoundedBy c Y
  size : Size b Y
  tight : Tight T M (adds R.top) x (fun p z => {m | Harmless n n₀ (p.1 ^ (2 * a)) (T.χ z) (amount n m)}) (b * x⁻¹) Y
  rare : ∀ e ∈ Icc n₀ n, Steady M (adds R.top) (fun _ => {0}) (2 * 2 ^ (-64 * e : ℤ)) (b * 2 ^ (-2 * e : ℤ)) Y
  low : Steady M R.low (fun z => {m | Thin (T.χ z) n₀ (-151 * n₀) (amount n₀ m)}) (2 ^ (-64 * n₀ : ℤ)) (b * 2 ^ (-n₀ : ℤ)) Y

namespace Ready
variable {T} {M : Model G Ω} {R : Pair Ω I a n n₀} {x c c' b b' t : ℝ} {Y Y' : T.B.BandFlag}

theorem smul (h : Ready T M R x c b Y) (p : 0 ≤ t) : Ready T M R x (t * c) (t * b) (t • Y) :=
  ⟨h.uses.smul t, h.cheap.smul p, h.size.smul p, mul_assoc t .. ▸ h.tight.smul p, fun e l => mul_assoc t .. ▸ (h.rare e l).smul p,
    mul_assoc t .. ▸ h.low.smul p⟩

theorem gate (h : Ready T M R x c b Y) {γ : Perm Ω} (top : ∀ m, Commute (adds R.top m) γ) (low : ∀ m, Commute (R.low m) γ) :
    Ready T M R x c b (M.gates ⟨fun _ => γ, .const γ⟩ • Y) :=
  ⟨h.uses.gate _, h.cheap.bounded_smul_of_gate_const fun _ _ => rfl, h.size.gate _, h.tight.gate fun _ => top, fun e l => (h.rare e l).gate fun _ => top,
    h.low.gate fun _ => low⟩

variable (sc : T.Scale x)
include sc

theorem mono (h : Ready T M R x c b Y) (l : c ≤ c') (k : b ≤ b') : Ready T M R x c' b' Y :=
  have := sc.two_le
  ⟨h.uses, h.cheap.mono l, h.size.mono k, h.tight.mono (by gcongr), fun e l => (h.rare e l).mono le_rfl (by gcongr), h.low.mono le_rfl (by gcongr)⟩

theorem add (h : Ready T M R x c b Y) (k : Ready T M R x c' b' Y') (l : c ≤ x ∧ b ≤ x ∧ c' ≤ x ∧ b' ≤ x) : Ready T M R x (c + c') (b + b' + 1) (Y + Y') :=
  have le (e : ℤ) : b * 2 ^ e + b' * 2 ^ e ≤ (b + b' + 1) * 2 ^ e := by rw [← add_mul]; gcongr ?_ * _; simp
  ⟨h.uses.add k.uses, h.cheap.add k.cheap, (h.size.add k.size).mono (by simp),
    (Tight.add sc (h.cheap.mono l.1) (h.size.mono l.2.1) (k.cheap.mono l.2.2.1) (k.size.mono l.2.2.2) h.tight k.tight).mono (le_of_eq (by ring)),
    fun e l => ((h.rare e l).add (k.rare e l)).mono le_rfl (le _), (h.low.add k.low).mono le_rfl (le _)⟩

theorem of_steady (u : M.Uses Y) (h : T.FunctionalBoundedBy c Y) (s : Size b Y) (l : c ≤ x ∧ b ≤ x) (top : ∀ V ρ, Steady M (adds R.top) V ρ 0 Y)
    (low : Steady M R.low (fun z => {m | Thin (T.χ z) n₀ (-151 * n₀) (amount n₀ m)}) (2 ^ (-64 * n₀ : ℤ)) (b * 2 ^ (-n₀ : ℤ)) Y) (one : 1 ≤ b) :
    Ready T M R x c b Y :=
  have := sc.two_le
  ⟨u, h, s, (Tight.of_steady sc (h.mono l.1) (s.mono l.2) (top _ _)).mono (le_mul_of_one_le_left (by positivity) one),
    fun _ _ => (top _ _).mono le_rfl (by positivity), low⟩

theorem of_stable_chain {J : Type} {l : Lens Ω Ω'} {m : Lens Ω' (J → DigitLevel a n₀)} (u : (M.restrict l).Uses Y) (h : T.FunctionalBoundedBy c Y) (s : Size b Y)
    (f : NearlyFixedByThinTranslations T (M.restrict l) m Y) (le : c ≤ x ∧ b ≤ x) (one : 1 ≤ b) (top : ∀ q, Avoids l (adds R.top q)) (π : J → I) (t : J → ℕ) (w : ∀ j, t j ≤ n₀)
    (low : ∀ q, R.low q = l.perm (adds m fun j => 2 ^ t j • q (π j))) : Ready T M R x c b Y :=
  of_steady sc u.of_restrict h s le (fun _ _ => .of_uses u top le_rfl) ((f.lens.comap π (fun j q => 2 ^ t j • q) low fun z _ j q h => by
    have := w j; rw [mem_ofPred, amount_pow]; exact (Thin.pow h _).mono).mono le_rfl (le_mul_of_one_le_left (by positivity) one)) one

end Ready
end FiniteCoverTheory.Cost.Marks
