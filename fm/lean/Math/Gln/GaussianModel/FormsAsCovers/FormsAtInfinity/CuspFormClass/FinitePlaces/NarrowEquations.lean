import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.ThickComplexes
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.Tower
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Inverse.PolytopeSlices

namespace FormsAsCovers.Infinity.True.Finite

open Grand Grand.Variety Grand.Limit GaussianFoundations.Laurent QuaternionForms Filter Topology Tests Tests.Sec Tests.Tower
open FormsAsCovers.Graph (Meets IsDivisor)
open Near.Copy (whole isWhole)

variable {K X P : Type} [OpField K] {d : ℕ}

theorem exists_denominator {E ι : Type} [AddCommGroup E] [Module ℚ E] [Fintype ι] {Y : Variety K E d} (x : ι → Cen Y) {N D : Val E → ℝ} {V}
    (le : ∀ ξ ∈ V, ∀ i, (x i).1 • ξ ∈ Y.Γ D) (l : 2 * Rk (Y.Γ N) V < Rk (Y.Γ N) ⊥) : ∃ s ∈ Y.𝒜 N, IsUnit s ∧ ∀ i, x i * s ∈ Y.𝒜 D := by
  classical
  obtain ⟨b, q, m, e, r, z⟩ := exists_greatest (X := Y) (fun k (j : Option ι) => j.elim (-(x k).1) fun j => if j = k then 1 else 0) (·.elim N fun _ => D) none
  have small : ‖q‖ ≤ (2 ^ 1)⁻¹ := le_of_not_ge fun big => l.not_ge <| by
    obtain ⟨c, -, r, e⟩ := exists_half Y N 1
    grw [← e, reach_const_le (r ▸ big), Sec.reach, Rk.map_bot, ← Rk.self_inf _ V, pow_one]
    gcongr 2 * Rk _ ?_
    exact fun ξ ⟨m, n⟩ => z (·.elim ξ fun i => (x i).1 • ξ) (Option.forall.2 ⟨m, le ξ n⟩) (by simp)
  let Z : Submodule (UltraPower K late)ᵐᵒᵖ Y.Lim := {
    carrier := {s | s ∈ Y.𝒜 N ∧ ∀ i, x i * s ∈ Y.𝒜 D}
    zero_mem' := by simp
    add_mem' a b := ⟨add_mem a.1 b.1, fun i => mul_add (x i).1 .. ▸ add_mem (a.2 i) (b.2 i)⟩
    smul_mem' c _ a := ⟨by simpa using Y.mul_mem a.1 (Y.const_mem c.unop), fun i => by simpa [mul_assoc] using Y.mul_mem (a.2 i) (Y.const_mem c.unop)⟩ }
  replace m : b none ∈ Z := ⟨m none, fun i => Set.mem_of_eq_of_mem (by simpa [neg_add_eq_zero] using e i) (m (some i))⟩
  generalize b none = y at m r
  obtain ⟨w, reg⟩ := OpField.regular y
  have idem : y * w * (y * w) = y * w := by rw [← mul_assoc, reg]
  obtain ⟨γ, e⟩ := exists_rank_mul_const (UltraPower K late) (1 - y * w) y
  obtain ⟨s, mem, dvd⟩ := exists_sample (UltraPower K late) (Set.toFinite {y, emb _ Y.Lim γ * y})
  obtain ⟨⟨u, a⟩, v, b⟩ : s ∣ y ∧ s ∣ emb _ Y.Lim γ * y := by simpa using dvd
  have := rank_mul_le_left ((1 - y * w) * s) v
  rw [mul_assoc, ← b, ← mul_assoc, e, rank_one_sub_mul idem (x := s) (y := u * w) (by rw [← mul_assoc, ← a]), rank_one_sub idem, rank_mul_quasi reg,
    min_eq_left (by linarith)] at this
  obtain ⟨c, o, unit⟩ := exists_isUnit_add (UltraPower K late) s
  replace mem : s ∈ Z := Submodule.span_le.2 (Set.pair_subset m ⟨by simpa using Y.mul_mem (Y.const_mem γ) m.1, fun i => by
    simpa only [zero_add, ← mul_assoc, Subring.mem_center_iff.1 (x i).2] using Y.mul_mem (Y.const_mem γ) (m.2 i)⟩) mem
  exact ⟨s, mem.1, by simpa [show c = 0 from norm_le_zero_iff.1 (by linarith)] using unit, mem.2⟩

variable [Algebra ℚ K]

open Finset RamanujanBound in
theorem exists_narrow {T : Tests.Tower K d X} {N A B} (n : N ∈ T.space.Convex) (a : A ∈ T.space.Convex) (b : B ∈ T.space.Convex) (pos : 0 < T.vol N)
    (small : 2 * ((d + 1) * (T.vol ((A + N) ⊔ B) - T.vol B)) < T.vol N) :
    ∃ s ∈ T.sec N, IsUnit s ∧ ∀ U ∈ T.space.Convex, ∀ V, V + B ≤ U + A → ∀ t ∈ T.sec V, t * s ∈ T.sec U := by
  obtain ⟨_, ⟨L, x, l, par, rfl⟩, -⟩ := T.whole.params a
  obtain ⟨⟨Q, n⟩, D, b⟩ := And.intro n b
  have : ∀ᶠ j in late, ∃ s ∈ (T.X j).𝒜 (Q j), IsUnit s ∧ ∀ i, x j i * s ∈ (T.X j).𝒜 (D j) := by
    have lim := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := (d + 1 : ℕ)) (tendsto_Rk (T.sup (T.add l n) b) b le_sup_right) (by simp)) (by simp)
    filter_upwards [lim.eventually_lt (ENNReal.tendsto_ofReal (T.tendsto n)) (by
      rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff pos,
        Nat.cast_succ])] with j lt
    refine exists_denominator (x j) (V := ⨅ i, ((T.X j).Γ (D j)).comap ((T.X j).act (x j i))) (by simp) (lt_of_le_of_lt ?_ (lt.trans_eq (Rk_Γ ..).symm))
    gcongr
    refine (Rk.iInf_le_sum ..).trans ((sum_le_card_nsmul _ _ _ fun i _ => (Rk.map_left ..).ge.trans
      (Rk.mono_left ((map_le_Γ ((par j).mem i) _).trans ((T.X j).Γ_mono (le_sup_left (b := D j)))))).trans (by simp))
  obtain ⟨s, unit, m⟩ : ∃ s : T.Ring, IsUnit s ∧ ∀ᶠ j in late, s j ∈ (T.X j).𝒜 (Q j) ∧ ∀ i, x j i * s j ∈ (T.X j).𝒜 (D j) := by
    obtain ⟨s, m⟩ := (skolem (α := fun j => (T.X j).Limˣ) (P := fun j s => s.1 ∈ (T.X j).𝒜 (Q j) ∧ ∀ i, x j i * s.1 ∈ (T.X j).𝒜 (D j))).1
      (this.mono fun _ ⟨_, m, u, k⟩ => ⟨u.unit, m, k⟩)
    exact ⟨(s ·), Pi.isUnit_iff.2 fun _ => Units.isUnit _, m⟩
  have mem {U Q} {t : T.Ring} (n : T.Near U Q) (m : ∀ᶠ j in late, t j ∈ (T.X j).𝒜 (Q j)) : t ∈ T.sec U :=
    (mem_sec n).2 fun _ R _ => tendsto_const_nhds.congr' (m.mono fun j m => (Rk.eq_zero (map_le_Γ m (R j))).symm)
  refine ⟨s, mem n (m.mono fun _ => And.left), unit, fun U ⟨_, u⟩ V le t k => ?_⟩
  let y i := scalar (T := T) (x · i)
  obtain ⟨c, mc, e⟩ := koszul par l u (c := Koszul.d y fun S => if S = ∅ then t * s else 0) (fun S => sum_mem fun i o => zsmul_mem (by
    dsimp only; split
    · rw [← card_erase_add_one o, ‹S.erase i = ∅›, ← mul_smul_comm]
      exact sec_mono (by simpa using le) (mul_mem_sec k (mem b (m.mono fun _ m => m.2 i)))
    · rw [smul_zero]; exact zero_mem _) _) (Koszul.d_d ..)
  convert mc ∅ using 1; simp
  funext j
  obtain ⟨b, one⟩ := (par j).exists_one (T.polytope l j)
  rw [← one_mul (c ∅ j), ← one_mul ((t * s) j), ← one, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have : y i • c ∅ = y i • (t * s) := by
    have k {C M : Type} [CommRing C] [AddCommGroup M] [Module C M] (y : _ → C) (c : _ → M) : Koszul.d y c {i} = y i • c ∅ := by simp [Koszul.d, Koszul.sign, filter_singleton]
    simpa only [y, k, ↓reduceIte] using congrFun e {i}
  rw [← Subring.mem_center_iff.1 (x j i).2, mul_assoc, mul_assoc]
  exact congrArg _ (congrFun this j).symm

theorem volume_smul [Meets d P] (c : ℝ) (u : P → ℝ) : Tests.volume (c • u) = c ^ (d + 1) * Tests.volume u := by
  rw [Tests.volume, map_smul, smul_pow, map_smul, smul_eq_mul, mul_div_assoc]; rfl

variable [Meets d P] {S : ℕ → Tests.Stage K P} {u : P → ℝ}

theorem exists_small (big) {ε : ℝ} (pos : 0 < ε) : ∃ N ∈ (Stage.tower S big).space.Convex, 0 < Tests.volume N ∧ N ≤ ε • majorant := by
  have ⟨D, Q, n, p⟩ := big
  obtain ⟨M, le⟩ := Divisors.exists_le (n.sup .zero).1
  obtain ⟨η, pη, lt⟩ := exists_pos_mul_lt pos M
  refine ⟨η • (D ⊔ 0), (Stage.tower S big).space.Convex.smul_mem pη.le ⟨_, n.sup .zero⟩, by rw [volume_smul]; positivity, fun p => ?_⟩
  have := majorant_pos p
  grw [Pi.smul_apply, smul_eq_mul, le_of_abs_le (le p), Pi.smul_apply, smul_eq_mul, ← lt]; linarith

theorem hasSmallVanishingSections_stage (big) (m : u ∈ units P) (cz : u ⊔ 0 ∈ (Stage.tower S big).space.Convex) {H F} (cH : H ∈ (Stage.tower S big).space.Convex) (top : majorant ≤ H)
    (div : F ∈ (Stage.tower S big).space.Div) (zero : ∀ p, u p ≤ 0 → F p = 0) : HasSmallVanishingSections (Stage.tower S big) (u ⊔ 0) H F := fun δ p => by
  obtain ⟨B, b, a⟩ := mem_span_cone.1 div
  obtain ⟨N, n, pos, le⟩ := exists_small big p
  replace le : N ≤ δ • H := le.trans (by gcongr)
  obtain ⟨k, lt⟩ := ((((tendsto_volume_sup m (add_mem b n).choose_spec.1 (add_mem a n).choose_spec.1 (by simp +contextual [zero])).const_mul ((d + 1 : ℕ) + 1 : ℝ)).const_mul
    2).eventually_lt_const (u := Tests.volume N) (by simpa)).exists
  obtain ⟨s, i, unit, h⟩ := exists_narrow n a (add_mem (add_mem b n) (nsmul_mem cz k)) pos lt
  exact ⟨k, s, Tower.sec_mono le i, unit, fun V c => h _ (by convert add_mem c (add_mem (PointedCone.smul_mem _ p.le cH) (nsmul_mem cz k)) using 1; abel) V
    (by grw [le]; exact le_of_eq (by abel))⟩

def cylinderLimitSpace (Y : Tests.Space P) : Tests.Space (P × ℝ) :=
  have z p : 0 ≤ majorant (p : P) := (majorant_pos p).le
  ⟨⟨⟨⟨{u | Inverse.IsLimit Y majorant u}, Inverse.IsLimit.add⟩, .of_over z .zero⟩, fun c _ h => (Inverse.IsLimit.smul z h c.2 le_rfl).congr fun _ => by rw [one_mul]; rfl⟩,
    Inverse.IsLimit.sup⟩

omit [Algebra ℚ K] in
theorem eventually_over {v : P × ℝ → ℝ} (g : Near.Line.Gen v) : ∀ᶠ S in Near.Line.stages K P, ∀ big, v ∈ (cylinderLimitSpace (Stage.tower S big).space).Convex := by
  have z p : 0 ≤ majorant (p : P) := (majorant_pos p).le
  induction g with
  | old c => exact (eventually_stage (eventually_tower c)).mono fun _ c big => .of_over z (.old (c big))
  | unit c => exact .of_forall fun _ _ => .of_over z ((Inverse.Over.term (w := .id ℝ) c (zero_mem _)).congr (by simp))
  | add _ _ a b => filter_upwards [a, b] with _ a b big using add_mem (a big) (b big)
  | smul p _ a => exact a.mono fun _ a big => PointedCone.smul_mem _ p (a big)
  | sup _ _ a b => filter_upwards [a, b] with _ a b big using Tests.Space.sup_mem _ (a big) (b big)
  | limit v _ l a =>
    refine (eventually_countable_forall.2 fun n : ℕ => a _ (Nat.one_div_pos_of_nat (n := n))).mono fun _ a big => .limit fun ε p => ?_
    obtain ⟨n, lt⟩ := exists_nat_one_div_lt p
    exact ⟨_, a n big, fun x => (l _ Nat.one_div_pos_of_nat x).trans (mul_le_mul_of_nonneg_right lt.le (majorant_pos x).le)⟩

open Inverse Near.Inverse in
theorem exists_le_divisor_fst_add_majorant {Y : Tests.Space P} (maj : majorant ∈ Y.Convex) {F} (div : F ∈ (cylinderLimitSpace Y).Div) {Ω : Set P} (ne : Ω.Nonempty) (zero : ∀ x, x.1 ∈ Ω → F x = 0) {ε : ℝ}
    (pos : 0 < ε) : ∃ E ∈ Y.Div, (∀ p ∈ Ω, E p = 0) ∧ ∀ x, F x ≤ E x.1 + ε * majorant x := by
  obtain ⟨B, b, a⟩ := mem_span_cone.1 div
  obtain ⟨⟨U, u, x⟩, V, v, y⟩ := And.intro (b (ε / 4) (by positivity)) (a (ε / 4) (by positivity))
  obtain ⟨U, u, low, top⟩ : ∃ U, Over Y (.id ℝ) U ∧ (∀ x, x.1 ∈ Ω → V x ≤ U x) ∧ ∀ x, F x ≤ V x - U x + ε * (majorant x.1 + |x.2|) := by
    have abs : Over Y (.id ℝ) fun x => majorant x.1 + |x.2| :=
      ((Over.term (w := .id ℝ) 1 maj).sup (.term (-1) maj)).congr (by simp [abs_eq_max_neg, max_add_add_left])
    refine ⟨_, u.add (abs.smul (half_pos pos).le 1), fun p m => ?_, fun p => ?_⟩ <;> have x := abs_le.1 (x p) <;> have y := abs_le.1 (y p) <;> dsimp at y ⊢ <;> rw [one_mul]
    exacts [by linarith [zero p m], by linarith]
  obtain ⟨s, terms, max⟩ := v.exists_finset
  have := Divisors.nonempty P
  have weight i (m : i ∈ s) : i.2 ∈ weights U := fun p => by
    obtain ⟨⟨t, a, b⟩, q, o⟩ := And.intro u.exists_finset ne
    refine ⟨i.1 q - ∑ j ∈ t, |j.1 q - j.1 p|, Set.forall_mem_range.2 fun υ => ?_⟩
    obtain ⟨j, n, l⟩ := b q υ
    linarith [(terms i m).2 q υ, low (q, υ) o, (a j n).2 p υ, Finset.single_le_sum (f := fun j : (P → ℝ) × ℝ => |j.1 q - j.1 p|) (by simp) n, le_abs_self (j.1 q - j.1 p)]
  refine ⟨∑ i ∈ s, (i.1 - slice U i.2) ⊔ 0, (sum_mem fun i m => Tests.Space.sup_div (sub_mem (Tests.Space.mem_div (terms i m).1)
    (Tests.Space.mem_div (u.slice_mem (weight i m)))) (zero_mem _)), fun p o => ?_, fun ⟨p, υ⟩ => (top _).trans (add_le_add ?_ le_rfl)⟩ <;> rw [Finset.sum_apply]
  · exact Finset.sum_eq_zero fun i m => max_eq_right (sub_nonpos.2 (le_ciInf fun υ => by linarith [(terms i m).2 p υ, low (p, υ) o]))
  obtain ⟨i, m, l⟩ := max p υ
  refine le_trans (le_max_of_le_left ?_) (Finset.single_le_sum (f := fun i : (P → ℝ) × ℝ => ((i.1 - slice U i.2) ⊔ 0) p) (fun _ _ => le_max_right ..) m)
  have : slice U i.2 p ≤ _ := ciInf_le (weight i m p) υ
  dsimp; linarith

open Near.Line in
theorem hasSmallVanishingSections_line (big) (m : u ∈ units P) (ne : ∃ p, u p ≤ 0) (cz : u ⊔ 0 ∈ (Stage.tower S big).space.Convex) (maj : majorant ∈ (Stage.tower S big).space.Convex) {H F}
    (cH : H ∈ (tower S big).space.Convex) (top : majorant ≤ H) (div : F ∈ (cylinderLimitSpace (Stage.tower S big).space).Div) (zero : ∀ x, u x.1 ≤ 0 → F x = 0) :
    HasSmallVanishingSections (tower S big) ((u ⊔ 0) ∘ Prod.fst) H F := fun δ p => by
  obtain ⟨E, div, zero, below⟩ := exists_le_divisor_fst_add_majorant maj div (Ω := {p | u p ≤ 0}) ne zero (half_pos p)
  obtain ⟨B, b, a⟩ := mem_span_cone.1 div
  obtain ⟨N, n, pos, le⟩ := exists_small big (half_pos p)
  obtain ⟨k, lt⟩ := ((((tendsto_volume_sup m (add_mem b n).choose_spec.1 (add_mem a n).choose_spec.1 fun p l => by simp [zero p l]).const_mul ((d + 1 + 1 : ℕ) + 1 : ℝ)).const_mul
    2).eventually_lt_const (u := Tests.volume N) (by simpa)).exists
  have up {D} (c : D ∈ (Stage.tower S big).space.Convex) := add_mem ((hom S big).convex c) (PointedCone.smul_mem _ (half_pos p).le (pt_mem S big))
  have vol {D} c := vol_pt S big (D := D) c (half_pos p).le
  have b' := add_mem (add_mem b n) (nsmul_mem cz k)
  obtain ⟨s, i, unit, h⟩ := exists_narrow (up n) ((hom S big).convex a) (up b') (by rw [vol n]; positivity) (by
    rw [← add_assoc ((B + E) ∘ Prod.fst), ← sup_add, vol n, vol b']
    erw [vol (Tests.Space.sup_mem _ (add_mem a n) b')]
    linear_combination δ / 2 * lt)
  have small (x : P × ℝ) : N x.1 + δ / 2 * pt x + δ / 2 * majorant x ≤ δ * H x := by
    grw [← top x, le x.1, show pt x ≤ |x.2| from max_le (le_abs_self _) (abs_nonneg _), show majorant x = majorant x.1 + |x.2| from rfl]
    dsimp; linarith
  refine ⟨k, s, Tower.sec_mono (fun x => (le_add_of_nonneg_right (mul_pos (half_pos p) (majorant_pos x)).le).trans (small x)) i, unit, fun V c => h _ ?_ V fun x => ?_⟩
  · convert add_mem c (add_mem (PointedCone.smul_mem _ p.le cH) (nsmul_mem ((hom S big).convex cz) k)) using 1; abel
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]; linarith [small x, below x]

end FormsAsCovers.Infinity.True.Finite
