import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.Pigeonhole
import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.Convergence
import Gln.GaussianModel.FormsAsCovers.Boundary.FormalLimit.Main
import Gln.GaussianModel.FormsAsCovers.Bounds.BandSheaves.MeanRank

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit FormsAsCovers.Boundary.Tower Filter Topology
open RamanujanBound.Descent (cone ext_cone)
open Big (on)
open scoped NNReal ENNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {y z a Y k : Form 𝒜} {g : G}

section
variable {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)}

theorem avoids_of_dvd {E : 𝔸.Large R} (h : Avoids z E) (d : a ∣ z) : Avoids a E :=
  avoids_iff.2 (Avoids.isZero ((avoidsClass z).ext₃ (ext_cone _) h (h.twist _)) (nil_of_dvd (nil_of_pow (n := 2) (nil_of_kills (sq a ▸ Mods.kills_cone ..))) d))

theorem mass_res_mono (f : IsFlat σ a.g) (k : IsFlat σ z.g) (d : a ∣ z) (X) : σ.mass (res a X) ≤ σ.mass (res z X) := by
  obtain ⟨b, rfl⟩ := d
  obtain ⟨e, h⟩ := exists_times_mul a b X.obj
  obtain ⟨g, eq⟩ : ∃ g, mulBy a X ≫ g = mulBy (a * b) X := ⟨ObjectProperty.homMk _, ObjectProperty.hom_ext _ (h.trans (Category.assoc ..)).symm⟩
  have := Bound.Layers.mrank_comp_le_left σ (mulBy a X) g
  rw [eq,
    Bound.Layers.mrank_eq σ (tri_res ..), Bound.Layers.mrank_eq σ (tri_res ..), f.mass, k.mass] at this
  linarith

end

section
variable {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {U : Ultrafilter I} {c : I → ℝ≥0}

theorem not_eventually_false [∀ i, Algebra ℚ (R i)] (h : ∀ᶠ _ in big R U c, False) : False := by
  obtain ⟨O, z⟩ := HasZeroObject.zero (C := Fam R)
  let F : ModuleCat.{0} ℚ ⥤ Fam R := (Functor.const _).obj O
  have : F.Additive := ⟨fun {_ _ _ _} => z.eq_of_src ..⟩
  obtain ⟨_, _, _, _, _, _, _, p, -⟩ := exists_lims (R := fun _ => R) (U := U) (c := fun _ => c) (fun _ => F) Empty.elim
    (fun f => ⟨0, by simp, fun _ => tendsto_const_nhds.congr fun i => (mul_eq_zero_of_right _
      (nonpos_iff_eq_zero.1 ((imageLength_le_src _).trans_eq (elength_zero ((ev R i).map_isZero z))))).symm⟩) (p := fun _ _ => False) fun _ => h
  exact (p true).choose_spec.snd

theorem norm_limit_le {E : ∀ i, 𝔸.Mod (R i)} {N : ∀ L : Lim R U c, 𝔸.Large L.S} (h : Tends (fun i => (E i).obj) N) {b : ℝ} (p : 0 ≤ b) (le : ∀ i, c i * ‖E i‖ ≤ b) :
    ∀ᶠ L in big R U c, ∀ f, ‖(⟨N L, f⟩ : 𝔸.Mod L.S)‖ ≤ (r + 1) * b := h.hl.mono fun L t f => norm_le_rows _ fun n l => by
  have sum (s : Finset ℤ) (i) : ∑ j ∈ s, c i * (E i).obj.hl (n • 𝔸.h) j ≤ .ofReal b := by
    grw [← le i, ← row_le_norm l, ENNReal.ofReal_mul (c i).coe_nonneg, row, ENNReal.ofReal_toReal (esum_cohomologyLength_lt_top (E i).2 _).ne, ← tsum_le_finiteSupportSum,
      ← ENNReal.sum_le_tsum s, ENNReal.ofReal_coe_nnreal, Finset.mul_sum]
  refine ENNReal.toReal_le_of_le_ofReal p ?_
  rw [finiteSupportSum, ite_eq_left (Large.exists_degrees f _)]
  exact ENNReal.summable.tsum_le_of_sum_le fun s => le_of_tendsto' (tendsto_finsetSum _ fun j _ =>
    t _ j (.ofReal b) (by simp) (.of_forall (by simpa using sum {j}))) (sum s)

end

variable [NeZero r] [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀)

def Level (y : Form 𝒜) : Prop := y.g ∈ K.nef ∧ -y.g ∈ K.nef

omit [NeZero r] in
variable {K} in
theorem Level.mul (h : Level K y) (k : Level K z) : Level K (y * z) := ⟨add_mem h.1 k.1, by simpa using add_mem k.2 h.2⟩

omit [NeZero r] in
variable {K} in
theorem Level.pow (h : Level K y) (n : ℕ) : Level K (y ^ n) := ⟨by simpa using nsmul_mem h.1 n, by simpa using nsmul_mem h.2 n⟩

def Stable (𝔸 : Axes 𝒜 r) (v : Form 𝒜) : Prop := ∀ (R : Type) [Ring R] [BigLength R] (σ : Stability (𝔸.Mod R)), IsMild σ → Respects σ v ∅

omit [NeZero r] in
theorem stable_form (h : g ∈ K.nef) (p : 0 ≤ K.ord g) : Stable 𝔸 (K.form g) := fun R _ _ σ m => by
  obtain ⟨n, pos, small⟩ := K.toAmple.exists_small g
  have e := K.form_smul (g := (n : ℝ)⁻¹ • g) (by rw [map_smul]; exact smul_nonneg (by positivity) p) n
  rw [smul_inv_smul₀ (by positivity)] at e
  rw [e]
  exact ⟨fun c a => (K.toAmple.avoids_cuts m (K := K.form _) (K.nef.smul_mem (by positivity) h) small c (avoids_of_dvd a (dvd_pow_self _ pos.ne'))).imp (·.pow n) (·.pow n), nofun⟩

theorem test_twist {T : Sheaves P} {u c χ} (t : T.IsTest (fun _ => True) c χ) (a : u ∈ T.Nef) (b : -u ∈ T.Nef) (M) : χ (T.twist u M) = χ M := by
  have d := Sheaves.mem_div a
  let f (j k : ℕ) := T.act ((1 - T.shift u) ^ j) χ (T.twist (k • u) M)
  have step (j k) : f (j + 1) k = f j k - f j (k + 1) := by
    simp only [f]
    rw [pow_succ', map_mul, succ_nsmul', T.twist_add d (nsmul_mem d k), Module.End.mul_apply, map_sub, map_one]
    exact congrArg (_ - ·) (Sheaves.act_shift d)
  have down (j) (z : ∀ k, f (j + 1) k = 0) : f 1 0 = 0 := by
    induction j with
    | zero => exact z 0
    | succ j ih =>
      have lin (k : ℕ) : f (j + 1) k = f (j + 1) 0 ∧ k * f (j + 1) 0 = f j 0 - f j k := by
        induction k with
        | zero => simp
        | succ k h => push_cast; constructor <;> linarith [z k, step (j + 1) k, step j k, h.1, h.2]
      obtain ⟨c, t⟩ := Sheaves.thick_top.exists_act t ((1 - T.shift u) ^ j)
      refine ih fun k => (lin k).1.trans (eq_zero_of_bounded (b := |f j 0| + c * (T.cost 1 * T.mass M)) fun k => ?_)
      exact (lin k).2 ▸ (abs_sub ..).trans (add_le_add_right ((t.le trivial).trans (mul_le_mul_of_nonneg_left (T.mass_twist le_rfl
        (by simpa only [one_smul] using add_mem T.nef (nsmul_mem a k)) (by simpa only [one_smul, smul_neg, sub_eq_add_neg] using add_mem T.nef (nsmul_mem b k)) rfl) t.nonneg)) _)
  simpa [f, T.twist_zero] using (sub_eq_zero.1 ((step 0 0).symm.trans (down (2 * T.C) fun k =>
    Sheaves.thick_top.act_triv (Ideal.pow_mem_of_pow_mem _ (Sheaves.pow_mem_triv _) (Nat.le_succ _)) t.1 trivial))).symm

include reg in
theorem exists_scale (g : G) : ∃ s : Scale r, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ σ : Stability (𝔸.Mod R),
    Standard s σ ∧ IsMild σ ∧ (∀ {b}, g - b ∈ K.nef → Slight σ 1 b) ∧ ∀ {y}, Level K y → IsFlat σ y.g := by
  have := fineAxes K.toAmple reg
  obtain ⟨v, ex⟩ := eventually_standard 𝔸 {g, -𝔸.h}
  obtain ⟨s, ε, large⟩ : ∃ s : Scale r, s.ε = 1 / 10 ∧ v ≤ s.v := ⟨⟨1 / 10, by simp, le_rfl, 0, v⟩, rfl, le_rfl⟩
  refine ⟨s, fun R _ _ _ => (ex s large R).imp fun σ ⟨st, turn⟩ => ?_⟩
  have := two_le_pi
  have m : IsMild σ := (turn _ (by simp)).below.mono
  refine ⟨st, m, fun {b} n _ _ _ a => ((lowers_of_raises (g := b - g) (ε := 0) (fun _ _ x => (K.toAmple.below m (by simpa) x).mono)
    ((turn g (by simp)).above a)).of_iso (twAdd _ (by simp))).mono, fun {y} f => ⟨K.toAmple.below m f.1,
    fun a => (lowers_of_raises (ε := 0) (fun _ _ b => (K.toAmple.below m f.2 b).mono) a).mono, fun θ X => ?_⟩⟩
  have e (X) := (σ.proj_additive θ).iso (Cox.outIso X)
  rw [← e, ← e X, ← Cox.twist_isoClass, ← K.deg_ord y.g]
  exact test_twist (T := K.sheaves reg R) (u := K.ord y.g) (χ := fun M => σ.proj θ (Cox.IsomorphismClass.out M))
    ⟨fun _ _ _ t _ _ _ => σ.proj_additive θ t, zero_le_one.trans s.one_le_C, fun _ => ((σ.abs_proj_le ..).trans (σ.norm_Z_le _)).trans (st.mass_le _)⟩
    ⟨_, f.1, rfl⟩ ⟨_, f.2, map_neg ..⟩ _

variable (t : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], 𝔸.Mod R → ℝ)

variable (y Y k) in
structure IsGood (N : ℝ) : Prop where
  add : AddsOn t Y
  nonneg : 0 ≤ N
  le {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {X : 𝔸.Mod R} : Nil Y X.obj → |t R X| ≤ N * ‖X‖
  converges : Converges t Y
  dvd : y ∣ Y ^ 2 * k

omit [Module ℝ G] in
variable {t} in
theorem IsGood.kills {N n} (h : IsGood y Y k t N) {R : Type} [Ring R] [BigLength R] {X : 𝔸.Large R} (a : Avoids k X) (z : Kills (y ^ n) (𝟙 X)) :
    Kills (Y ^ (2 * n)) (𝟙 X) := (a.pow n).eq_zero (kills_mul.1 (z.of_dvd (by simpa only [pow_mul, mul_pow] using pow_dvd_pow_of_dvd h.dvd n)))

variable (y) in
def Ignored (b v z : ℕ → Form 𝒜) : Prop := ∃ δ > 0, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (T : 𝔸.Large R) f, ‖(⟨on y T, f⟩ : 𝔸.Mod R)‖ ≤ δ →
  (∀ m, Kills (b m * b m) (𝟙 T)) → (∀ m, Avoids (v m) T) → (∀ m, Avoids (z m) T) → t R ⟨on y T, f⟩ = 0

variable (y) in
def Nearly (z : Form 𝒜) (ε : ℝ) (Q : ∀ {R : Type} [Ring R] [BigLength R], 𝔸.Large R → Prop) : Prop := ∃ C ≥ 0, ∀ n : ℕ, ∃ C' ≥ 0,
  ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (X : 𝔸.Mod R), Kills (y ^ n) (𝟙 X.obj) → Q X.obj → |t R X| ≤ ε * ‖X‖ + C * ‖res y X‖ + C' * ‖res z X‖

variable {K t}
include reg

theorem Ignored.nearly {b v z : ℕ → Form 𝒜} {N ε : ℝ} (h : Ignored y t b v z) (good : IsGood y Y k t N) (fy : Level K y) (fz : ∀ m, Level K (z m))
    (nb : ∀ m, g - (b m).g ∈ K.nef) (nv : ∀ m, Stable 𝔸 (v m) ∧ k ∣ v m) (mono : ∀ j m, j ≤ m → v j ∣ v m ∧ z j ∣ z m) (pos : 0 < ε) :
    ∃ m, Nearly y t (z m) ε fun X => (∀ j ≤ m, Kills (b j) (𝟙 X)) ∧ Avoids (v m) X := by
  obtain ⟨s, ex⟩ := exists_scale K reg g
  have := s.one_le_C
  obtain ⟨e, pe, rfl⟩ : ∃ e > 0, 3 * e * s.C = ε := ⟨ε / (3 * s.C), by positivity, by field⟩
  choose σ st mild slight flat using ex
  suffices ∃ m, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], BoundedOnLadders (σ R) y (z m) (v m) (b '' .Iic m) e (t R) m by
    refine this.imp fun m on => ?_
    obtain ⟨κ, p, l, small⟩ : ∃ κ > 0, κ ≤ π / 4 ∧ 2 * m ^ 3 * κ ≤ e :=
      have ⟨κ, p, l⟩ := exists_pos_mul_lt pe (2 * m ^ 3); ⟨min κ (π / 4), by positivity, min_le_right .., by grw [min_le_left, l]⟩
    have := sin_pos_of_pos_of_lt_pi p (by linarith)
    refine ⟨8 * π / (κ * sin κ) * m ^ 3 * s.C, by positivity, fun n => ⟨8 * π / (κ * sin κ) * (m * (n * (10 * 9 ^ n))) * s.C, by positivity, fun R _ _ _ X k q => ?_⟩⟩
    grw [abs_le_of_ladders (Z := b '' .Iic m) (flat R fy) (flat R (fz m))
      ⟨((nv m).1 R _ (mild R)).1, Set.forall_mem_image.2 fun j _ _ _ _ => slight R (nb j) (avoids_one _)⟩ (good.add R)
      (fun a z => nil_of_pow (nil_of_kills (good.kills (avoids_of_dvd a (nv m).2) z))) (on R) pe.le p l ⟨q.2, Set.forall_mem_image.2 q.1⟩ k
      fun _ _ _ a => ((flat R (fy.pow n)).above a).mono, (st R).mass_le, (st R).mass_le, (st R).mass_le]
    nlinarith [mul_nonneg (zero_le_one.trans s.one_le_C) (FinPart.norm_nonneg X)]
  unfold BoundedOnLadders
  by_contra! bad
  choose R _ _ _ θ mem A between within bad using bad
  obtain ⟨δ, pδ, h⟩ := h
  obtain ⟨β, pβ, rfl⟩ : ∃ β > 0, (r + 1) * (β * s.C) = δ := ⟨δ / ((r + 1) * s.C), by positivity, by field⟩
  have pN := good.nonneg
  have dead (m) := good.kills (n := 1) (avoids_of_dvd (within m 0).1 (nv m).2) (by rw [pow_one]; exact (A m).kills)
  have le (m) : |t _ ((A m).Q 0)| ≤ N * (s.C * (σ _).mass ((A m).Q 0)) := by grw [good.le (nil_of_pow (nil_of_kills (dead m))), (st _).norm_le]
  let pen (m) := ∑ k ∈ .range m, (σ _).mass (cone ((A m).e k)) + (σ _).mass (res (z m) ((A m).Q 0))
  have pp (m) : 0 ≤ pen m := add_nonneg (Finset.sum_nonneg (by simp)) (by simp)
  replace bad (m) : e * _ + m * pen m < _ := bad m
  have mass (m) : 0 < (σ _).mass ((A m).Q 0) := ((σ _).mass_nonneg _).lt_of_ne' fun z =>
    (mul_nonneg m.cast_nonneg (pp m)).not_gt (by simpa [z] using (bad m).trans_le (le m))
  obtain ⟨c, ec⟩ : ∃ c : ℕ → ℝ≥0, ∀ m, c m * (σ _).mass ((A m).Q 0) = β := ⟨fun m => ⟨_, (div_pos pβ (mass m)).le⟩, fun m => div_mul_cancel₀ _ (mass m).ne'⟩
  have fades {E : ∀ m, 𝔸.Mod (R m)} (l : ∀ᶠ m in atTop, (σ _).mass (E m) ≤ pen m) : HasZeroLimit (hyperfilter ℕ) c fun m => (E m).obj := by
    refine .of_norm ((squeeze_zero' (.of_forall fun m => mul_nonneg (c m).coe_nonneg (FinPart.norm_nonneg _)) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (s.C * (N * (s.C * β))))).mono_left Nat.hyperfilter_le_atTop)
    filter_upwards [l, eventually_gt_atTop 0] with m l p
    grw [(st _).norm_le, l, le_div_iff₀ (by positivity), ← ec m]
    have : m * pen m ≤ N * (s.C * (σ _).mass ((A m).Q 0)) := by linarith [bad m, le m, mul_pos pe (mass m)]
    linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ c m * s.C by positivity)]
  obtain ⟨T, tends, kills, avoids⟩ := exists_formal A fun k => fades <| (eventually_gt_atTop k).mono fun m l =>
    le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun k => (σ _).mass (cone ((A m).e k))) (by simp) (Finset.mem_range.2 l)) (by simp)
  have size (m) : c m * ‖(A m).Q 0‖ ≤ β * s.C := by grw [(st _).norm_le, mul_left_comm, ec, mul_comm]
  apply not_eventually_false (R := R) (U := hyperfilter ℕ) (c := c)
  filter_upwards [good.converges tends size (fun m => banded (w := 2) (st _) ⟨(between m).1.mono (by push_cast; linarith [(mem m).1, pi_pos]),
      (between m).2.mono (by push_cast; linarith [(mem m).2, pi_pos])⟩) dead,
    norm_limit_le tends (by positivity) size,
    eventually_big fun j => kills (b j) fun k => Nat.hyperfilter_le_atTop ((eventually_ge_atTop j).mono fun m l => (within m k).2 _ ⟨j, l, rfl⟩),
    eventually_big fun j => avoids (v j) <| .of_zero <| Nat.hyperfilter_le_atTop <| (eventually_ge_atTop j).mono fun m l =>
      avoids_iff.1 (avoids_of_dvd (within m 0).1 (mono j m l).1),
    eventually_big fun j => avoids (z j) <| fades (E := fun m => res (z j) ((A m).Q 0)) <| (eventually_ge_atTop j).mono fun m l =>
      le_add_of_nonneg_of_le (Finset.sum_nonneg (by simp)) (mass_res_mono (flat _ (fz j)) (flat _ (fz m)) (mono j m l).2 _)] with L ⟨_, f, near⟩ small x y z
  refine (mul_pos pe pβ).not_ge ((ge_of_tendsto' near.abs fun m => ?_).trans_eq (abs_eq_zero.2 (h _ _ f (small f) x y z)))
  grw [abs_mul, NNReal.abs_eq, ← bad m, ← pp m, ← ec m]; linarith

end FormsAsCovers.Boundary.Flat
