import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeGrowth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.StandardConditionCuts

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Finset Diagonal PartialClassEmbedding Infinity.True.Inverse.Down
open LatticeTranslates (Row)
open FormsAsCovers.Language.Thick (coh len_coh)
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R V : Type} [Ring R] [AddCommGroup V] [Module R V] [Module ℝ G] [BigLength R] {ρ : B →+* Module.End R V} {b : ℕ} {N M : G → Submodule R V}
  {η δ : ℝ≥0} {c : G} {E : 𝔸.Mod R} {f : E.obj ⟶ (𝔸.of R).obj (amb 𝒜 ρ)}
local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

theorem keeps_add (k : Keeps 𝒜 ρ N) (c) : Keeps 𝒜 ρ (N <| · + c) := fun _ _ _ m => k (by simpa)

theorem exists_twisted (h : Rounds b M δ E f) (c : G) : ∃ (F : 𝔸.Mod R) (g : F.obj ⟶ _), (∀ a, F.obj.hl a = E.obj.hl (a + c)) ∧
    ∀ ⦃N η⦄ a, Row N η f (a + c) → Row (ρ := ρ) (N <| · + c) η g a := by
  obtain ⟨K, v, s, k⟩ := h.1.exists_gives f
  let ι : (amb 𝒜 ρ).twist c ⟶ amb 𝒜 ρ := GrMod.homMk (fun _ => 𝟙 _) fun a b x m => by
    change (amb 𝒜 ρ).act (a + c) (b + c) x ≫ _ = _
    rw [GrMod.mk'_act m, GrMod.mk'_act (by simpa)]; rfl
  obtain ⟨g, o⟩ := (shows_of (𝔸 := 𝔸) (K := (twistComplex 𝒜 R c).obj K) fun _ => saturated_twist.2 (s _)).exists_gives h.1 (v := (GrMod.twistF 𝒜 _ c).map v ≫ ι)
    (GrMod.hom_ext fun a => congr($(k.zero).app (a + c)))
  have hl a := funext fun j => (o.hl a j).trans (k.hl (a + c) j).symm
  refine ⟨⟨_, Grand.GradedComplexes.isFin_of_homologyLength_lt_top fun _ _ => hl _ ▸ esum_cohomologyLength_lt_top E.2 _⟩, g, hl, fun N η a ⟨neg, inj, pos, le, ge⟩ => ⟨hl _ ▸ neg, ?_, hl _ ▸ pos, ?_, ?_⟩⟩
  · rw [k.hl, k.hrank] at inj; rwa [o.hl, o.hrank]
  · rw [k.le] at le; rwa [o.le]
  · rw [k.ge] at ge; rwa [o.ge]

theorem exists_ray (h : Rounds 0 M δ E f) (𝔹 : Axes 𝒜 r) [s : Same 𝔸 𝔹] (rows : ∀ n ≤ b, Row N η f (n • 𝔹.h + c)) :
    ∃ (F : 𝔹.Mod R) (g : _), Rounds (ρ := ρ) b (N <| · + c) η F g := by
  obtain ⟨F, g, hl, k⟩ := exists_twisted h c
  have first {n : ℕ} (l : n ≤ 0) := @k N η (n • 𝔸.h) (by simpa [Nat.le_zero.1 l] using rows 0 b.zero_le)
  have start : Rounds (ρ := ρ) 0 (N <| · + c) η F g :=
    ⟨h.1, fun a => hl a ▸ h.high _, fun _ l => (first l).neg, fun _ l => (first l).pos, fun _ l => (first l).inj, fun _ l => (first l).le, fun _ l => (first l).ge⟩
  let φ : Grand.AxesMap 𝔹 𝔸 := ⟨.id G, .id B, fun _ _ => id, 𝔹.central, s.1⟩
  have := LatticeTranslates.exists_push (b := b) φ start fun n l => k (n • 𝔹.h) (rows n l)
  exact this.imp fun _ => .imp fun _ => And.left

theorem map_le_gen {U a x} (m : x ∈ 𝒜 (a - c)) : Submodule.map (ρ x) U ≤ gen 𝒜 ρ U c a := le_iSup₂_of_le x m le_rfl

theorem saturated_le (h : Rounds (r + 1) N η E f) (k : Keeps 𝒜 ρ N) (U : Submodule R V) :
    𝔤 U (N 0) ≤ ∑ i, 𝔤 (U.map (ρ (𝔸.x i))) (N 𝔸.h) + (2 ^ (r + 1) + 1) * (2 ^ (r + 1) * (3 * r + 5) * η) := by
  obtain ⟨_, _, o, _⟩ := h.restrict (𝔸' := space r) _ _ 𝔸.toSpace.mem 𝔸.toSpace.deg_h fun _ s _ => 𝔸.toSpace.saturated_res_iff.2 (s _)
  have keeps := k.toSpace 𝔸
  have x (i a) := keeps.map_le (a := a) (b := a + 1) (x := .X i) (by simpa using! (space r).mem i)
  let M (a : ℤ) := if a = 0 then ⨅ i, (N (𝔸.toSpace.deg (a + 1))).comap (ρ (𝔸.toSpace.ring (.X i))) else N (𝔸.toSpace.deg a)
  have le : N ∘ 𝔸.toSpace.deg ≤ M := fun a => by unfold M; split; exacts [le_iInf fun i => Submodule.map_le_iff_le_comap.1 (x i a), le_rfl]
  have more : Keeps (spaceDeg r) (ρ.comp 𝔸.toSpace.ring) M := .of_vars fun i a => (le _).trans' <| by
    unfold M; split; exacts [Submodule.map_le_iff_le_comap.2 (iInf_le _ i), x i a]
  have := keeps.gap_le more o.1 (b := 1) (QuaternionForms.Gauge.eq_zero _ le_rfl) (fun a p l => o.koszulIrregularity_le_of_rounds keeps p (by lia)) zero_le_one
  simp only [M, Nat.cast_zero, ite_true, zero_add, pow_one, Function.comp_apply, map_zero, show 𝔸.toSpace.deg 1 = 𝔸.h from 𝔸.toSpace.deg_h,
    show ∀ i, 𝔸.toSpace.ring (.X i) = 𝔸.x i from 𝔸.toSpace.ring_x] at this
  exact (QuaternionForms.Gauge.triangle ..).trans (add_le_add ((QuaternionForms.Gauge.iInf_le_sum ..).trans (by simp only [QuaternionForms.Gauge.map_left, le_rfl])) this)

variable (r) in
theorem exists_below (n : ℕ) : ∃ C : ℕ, ∀ (i : Transport.Frame.Case r) {V : Type} [AddCommGroup V] [Module i.c.R V] {ρ : i.B →+* Module.End i.c.R V} {N M η}
    {E : i.𝔸.Mod i.c.R} {f}, Rounds (ρ := ρ) (n + r) N η E f → Keeps i.𝒜 ρ N → Keeps i.𝒜 ρ M → Grand.ParametrisedFamilies.gauge _ (M (n • i.𝔸.h)) (N (n • i.𝔸.h)) ≤ η →
      ∀ k ≤ n, Grand.ParametrisedFamilies.gauge _ (M (k • i.𝔸.h)) (N (k • i.𝔸.h)) ≤ ↑(C * η) := by
  induction n with
  | zero => exact ⟨1, fun _ _ _ _ _ _ _ _ _ _ _ _ _ l => by simpa using l⟩
  | succ n ih =>
  obtain ⟨C, ih⟩ := ih
  obtain ⟨x, e⟩ : ∃ x, x = r + (2 ^ (r + 1) + 1) * (2 ^ (r + 1) * (3 * r + 5)) := ⟨_, rfl⟩
  refine ⟨C * (x + 1) + 1, fun i V _ _ ρ N M η E f h a b top k l => ?_⟩
  obtain rfl | l := l.eq_or_lt
  · exact top.trans (by simp [add_mul])
  refine (ih i (η := (x + 1) * η) (h.mono (by omega) (le_mul_of_one_le_left' le_add_self)) a b ?_ k (by omega)).trans (by push_cast; rw [← mul_assoc]; gcongr; exact le_self_add)
  have same : i.𝔸.NoZero (.range i.𝔸.x) := fun j => ⟨1, by simpa using Ideal.subset_span (Set.mem_range_self j)⟩
  have : Same i.𝔸 i.𝔸 := ⟨same, same⟩
  obtain ⟨_, _, ray⟩ := exists_ray (b := r + 1) (c := n • i.𝔸.h) (N := N) (η := η) (h.mono (Nat.zero_le _) le_rfl) i.𝔸 fun j _ => add_smul j n i.𝔸.h ▸ LatticeTranslates.row_of_rounds h (by omega)
  have := saturated_le ray (keeps_add a _) (M (n • i.𝔸.h))
  rw [zero_add, ← succ_nsmul'] at this
  grw [this, sum_le_sum (g := fun _ => (η : ℝ≥0∞)) fun j _ => (QuaternionForms.Gauge.mono_left _ (b.map_le (by simpa [add_smul] using i.𝔸.mem j))).trans top]
  simp [e]; exact le_of_eq (by ring)

def Ahead (A : Rich 𝔸) (K : ℕ) (c : G) : Prop := c ∈ A.nef ∧ K • 𝔸.h - c ∈ A.nef

theorem Ahead.nef {A : Rich 𝔸} {K} {x y : ℝ} (h : Ahead A K c) (p : 0 ≤ x) (q : 0 ≤ x + y * K) : x • 𝔸.h + y • c ∈ A.nef := by
  obtain l | l := le_total 0 y
  · exact add_mem (A.nef.smul_mem p A.mem) (A.nef.smul_mem l h.1)
  convert add_mem (A.nef.smul_mem q A.mem) (A.nef.smul_mem (neg_nonneg.2 l) h.2) using 1; module

variable (ρ N η f) in
structure IsInner (top a : G) : Prop where
  row : Row N η f a
  saturated (U : Submodule R V) : 𝔤 U (N a) ≤ (r + 1) * 𝔤 (gen 𝒜 ρ U a top) (N top) + η
  growth ⦃θ : ℝ⦄ : 0 < θ → 2 * r * θ ≤ 1 → 𝔤 (N a) ⊥ ≤ .ofReal (1 + 2 * r * θ) * 𝔤 (N (a - θ • 𝔸.h)) ⊥ + η

theorem IsInner.le {top a} (h : IsInner ρ N η f top a) (k : Keeps 𝒜 ρ M) : 𝔤 (M a) (N a) ≤ (r + 1) * 𝔤 (M top) (N top) + η := by
  grw [h.saturated, show gen 𝒜 ρ (M a) a top ≤ M top from gen_le fun _ m => k m]

variable (r) [NeZero r]

theorem exists_image : ∃ q : ℕ, ∀ K : ℕ, ∃ C : ℕ, K ≤ C ∧ ∀ (i : Transport.Frame.Case r) {V : Type} [AddCommGroup V] [Module i.c.R V] {ρ : i.B →+* Module.End i.c.R V}
    {N η} {E : i.𝔸.Mod i.c.R} {f}, Rounds (ρ := ρ) C N η E f → ∃ M, Keeps i.𝒜 ρ M ∧
      (∀ a U, Grand.ParametrisedFamilies.gauge _ (rng f a) (.map (up i.𝔸 ρ a) U) = Grand.ParametrisedFamilies.gauge _ (M a) U ∧ Grand.ParametrisedFamilies.gauge _ (.map (up i.𝔸 ρ a) U) (rng f a) = Grand.ParametrisedFamilies.gauge _ U (M a)) ∧
      ∀ a, a - q • i.𝔸.h ∈ i.A.nef → K • i.𝔸.h - a ∈ i.A.nef → Row M (C * η) f a := by
  obtain ⟨q, -, D, D1, range⟩ := Robustness.Ranks.exists_range r 1
  refine ⟨q, fun K => ?_⟩
  obtain ⟨C, l₁, l₂⟩ := ((Filter.eventually_ge_atTop (K + q + ((r + 2) ^ (r + 1) * K + (r + 1)))).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (cost r K * (D * (D * (r + 1)))))).exists
  refine ⟨C, by omega, fun i V _ _ ρ N η E f h => ?_⟩
  obtain ⟨L, v, -, o⟩ := h.1.exists_gives f
  obtain ⟨ψ, e⟩ := o.exists_map
  obtain ⟨τ, k⟩ := range i .polar
  refine ⟨_, .range ψ, fun a U => by simp only [o.le, o.ge, e, and_self], fun a lo hi => ?_⟩
  have nef : a ∈ i.A.nef := by simpa using add_mem lo (nsmul_mem i.A.mem q)
  have clean := LatticeTranslates.clean i.A (h.mono (by omega) le_rfl) nef hi
  refine ⟨clean.1, clean.2, fun j p => ?_, by simp [o.le, e], by simp [o.ge, e]⟩
  have small := k.hi_le (X := E) (η := (r + 1) * η) fun n m => by
    have := ENNReal.toReal_mono (by finiteness) (h.tsum_le (n := n) (by grind) (J := .Ioi 0) (by simp))
    rw [ENNReal.tsum_toReal_eq fun _ => cohomologyLength_ne_top₂ E.2 _ _] at this
    rw [← (Robustness.Ranks.hasSum_side ..).tsum_eq, ← _root_.tsum_subtype]
    simpa [len_coh, ENNReal.toReal_add] using this
  have := cost_twist_constant_pos r K
  rw [← ENNReal.toReal_le_toReal (cohomologyLength_ne_top₂ E.2 _ _) (by finiteness), ← len_coh]
  refine le_trans (b := Robustness.Ranks.side (.Ioi 0) E a) (by simpa [p] using le_hasSum (Robustness.Ranks.hasSum_side (.Ioi 0) E a) j fun _ _ => Set.indicator_nonneg (fun _ _ => len_nonneg _) _) ?_
  grw [Robustness.Ranks.side_ext (τ.cuts (1 / 10) E).1, Robustness.Ranks.side_eq_zero (J := .Ioi 0) fun _ => k.no_pos (τ.cuts (1 / 10) E).below.mono lo, zero_add, Robustness.Ranks.side_le_row,
    row_le (K := K) i.A.mem (by rw [Nat.cast_smul_eq_nsmul]; exact ⟨add_mem (nsmul_mem i.A.mem K) nef, hi⟩), k.le_mass, small]
  simp only [ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_natCast]; grw [← l₂]; linarith

theorem eventually_inner : ∀ᶠ o : ℕ in Filter.atTop, ∀ K : ℕ, ∃ C : ℕ, o + K < C ∧ ∀ (i : Transport.Frame.Case r) {V : Type} [AddCommGroup V] [Module i.c.R V]
    {ρ : i.B →+* Module.End i.c.R V} {N η} {E : i.𝔸.Mod i.c.R} {f c}, Rounds (ρ := ρ) C N η E f → Keeps i.𝒜 ρ N → Ahead i.A K c →
      IsInner ρ N (C * η) f ((o + K + 1) • i.𝔸.h) (o • i.𝔸.h + c) := by
  obtain ⟨q, image⟩ := exists_image r
  filter_upwards [Filter.eventually_ge_atTop (q + r + 2)] with o late K
  obtain ⟨D, wide, image⟩ := image (o + (r + 2) * (K + 2))
  obtain ⟨n, e⟩ : ∃ n, o = 2 + n := Nat.exists_eq_add_of_le (by omega)
  obtain ⟨z, step⟩ : ∃ z, z = 2 ^ (r + 1) * (3 * r + 5) * D := ⟨_, rfl⟩
  let x := (r + 2) ^ (K + 2) * (z + 1); let y := (r + 1) + (2 ^ (r + 1) + 1) * z
  have far : o + K < D := by nlinarith
  refine ⟨D + (y + x), by omega, fun i V _ _ ρ N η E f c h keeps ahead => ?_⟩
  replace h := h.mono (Nat.le_add_right ..) le_rfl
  obtain ⟨M, k, eq, rows⟩ := image i h
  have row (u v : ℝ) {a} (e : a = o • i.𝔸.h + u • i.𝔸.h + v • c) (x : u ∈ Set.Icc (-(r + 2 : ℝ)) ((r + 2) * (K + 2)))
      (y : u + v * K ∈ Set.Icc (-(r + 2 : ℝ)) ((r + 2) * (K + 2))) : Row M (D * η) f a := by
    rify at late
    exact rows a (by convert ahead.nef (x := o + u - q) (y := v) (by linarith [x.1]) (by linarith [y.1]) using 1; rw [e]; module)
      (by convert ahead.nef (x := (r + 2) * (K + 2) - u) (y := -v) (by linarith [x.2]) (by linarith [y.2]) using 1; rw [e]; module)
  have r0 := r.cast_nonneg (α := ℝ); have K0 := K.cast_nonneg (α := ℝ)
  have lower : Grand.ParametrisedFamilies.gauge _ (M (o • i.𝔸.h + c)) (gen i.𝒜 ρ (N (n • i.𝔸.h)) (n • i.𝔸.h) (o • i.𝔸.h + c)) ≤ x * η := by
    obtain ⟨t, t0, one⟩ : ∃ t > (0 : ℝ), t * (K + 2) = 1 := ⟨_, by positivity, inv_mul_cancel₀ (by positivity)⟩
    have ample : IsAmple i.A ((2 * t) • i.𝔸.h + t • c) := ⟨2 * t, by positivity, by simpa using i.A.nef.smul_mem t0.le ahead.1⟩
    let 𝔹 := ample.axes; have deg : 𝔹.h = _ := ample.axes_h
    suffices ∀ p ≤ K + 2, Grand.ParametrisedFamilies.gauge _ (M (p • 𝔹.h + n • i.𝔸.h)) (gen i.𝒜 ρ (N (n • i.𝔸.h)) (n • i.𝔸.h) (p • 𝔹.h + n • i.𝔸.h)) ≤ (r + 2) ^ p * (z + 1) * η by
      rw [show o • i.𝔸.h + c = (K + 2) • 𝔹.h + n • i.𝔸.h by rw [deg, e]; match_scalars <;> linarith]; simpa [x] using this _ le_rfl
    intro p le
    induction p with
    | zero =>
      rw [zero_smul, zero_add]
      exact (QuaternionForms.Gauge.anti_right _ fun v m => by simpa using mem_gen (𝒜 := i.𝒜) (ρ := ρ) (a := n • i.𝔸.h) (c := n • i.𝔸.h) (x := 1) (by simpa using SetLike.one_mem_graded i.𝒜) m).trans
        (((eq ..).1.ge.trans (h.le (by omega))).trans (by simp [add_mul]))
    | succ p ih =>
    obtain ⟨_, _, ray⟩ := exists_ray (b := r + 1) (c := p • 𝔹.h + n • i.𝔸.h - r • 𝔹.h) (h.mono D.zero_le le_rfl) 𝔹 fun j l => by
      have j0 := j.cast_nonneg (α := ℝ); have p0 := p.cast_nonneg (α := ℝ); rify at l le
      have all (s : ℝ) (a : 0 ≤ s) (b : s ≤ 1) : (j + p - r) * s - 2 ∈ Set.Icc (-(r + 2 : ℝ)) ((r + 2) * (K + 2)) := by clear * - a b j0 p0 l le r0 K0; constructor <;> nlinarith
      exact row ((j + p - r) * (2 * t) - 2) ((j + p - r) * t) (by rw [deg, e]; module) (all (2 * t) (by positivity) (by nlinarith)) (by convert all _ (by positivity) one.le using 1; ring)
    have := (ray.isNearlyRegularLattice_of_rounds (keeps_add k _)).spans (keeps_add k _) le_rfl r.lt_add_one
    rw [add_sub_cancel, show (r + 1) • 𝔹.h + (p • 𝔹.h + n • i.𝔸.h - r • 𝔹.h) = (p + 1) • 𝔹.h + n • i.𝔸.h by module] at this
    replace this := this.trans (show _ ≤ ((r + 2) ^ p * (z + 1) * η : ℝ≥0∞) by
      grw [← one_le_pow₀ (show (1 : ℝ≥0∞) ≤ r + 2 from le_add_left one_le_two), ← le_self_add (a := (z : ℝ≥0∞))]; simp [step, mul_assoc])
    refine (QuaternionForms.Gauge.triangle ..).trans ((add_le_add this ((QuaternionForms.Gauge.iSup_le_sum ..).trans
      (sum_le_sum (g := fun _ => ((r + 2) ^ p * (z + 1) * η : ℝ≥0∞)) fun j _ => ?_))).trans_eq (by simp; ring))
    exact (QuaternionForms.Gauge.anti_right _ (keeps_gen.map_le (a := p • 𝔹.h + n • i.𝔸.h) (by convert 𝔹.mem j using 2; module))).trans ((QuaternionForms.Gauge.map_le ..).trans (ih (by omega)))
  have upper (U) : Grand.ParametrisedFamilies.gauge _ U (M (o • i.𝔸.h + c)) ≤
      (r + 1) * Grand.ParametrisedFamilies.gauge _ (gen i.𝒜 ρ U (o • i.𝔸.h + c) ((o + K + 1) • i.𝔸.h)) (N ((o + K + 1) • i.𝔸.h)) + y * η := by
    have ample : IsAmple i.A ((K + 1) • i.𝔸.h - c) := ⟨1, one_pos, by convert ahead.2 using 1; module⟩
    let 𝔹 := ample.axes; have deg : 𝔹.h = _ := ample.axes_h
    have top : 𝔹.h + (o • i.𝔸.h + c) = (o + K + 1) • i.𝔸.h := by rw [deg]; module
    obtain ⟨_, _, ray⟩ := exists_ray (b := r + 1) (c := o • i.𝔸.h + c) (h.mono D.zero_le le_rfl) 𝔹 fun j l => by
      have j0 := j.cast_nonneg (α := ℝ); rify at l
      exact row (j * (K + 1)) (1 - j) (by rw [deg]; module) ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    have := saturated_le ray (keeps_add k _) U
    rw [zero_add, top] at this
    grw [this, sum_le_sum fun j _ => (QuaternionForms.Gauge.mono_left _ (map_le_gen (𝒜 := i.𝒜) (eq_sub_of_add_eq top ▸ 𝔹.mem j))).trans
      ((QuaternionForms.Gauge.triangle ..).trans (add_le_add le_rfl ((eq ..).2.ge.trans (h.ge far))))]
    simp [y, step]; exact le_of_eq (by ring)
  have spans a b : gen i.𝒜 ρ (N a) a b ≤ N b := gen_le fun _ m => keeps m
  have inside := (QuaternionForms.Gauge.anti_right _ (spans ..)).trans lower
  have self := upper (N (o • i.𝔸.h + c))
  rw [QuaternionForms.Gauge.eq_zero _ (spans ..), mul_zero, zero_add] at self
  have last := row 0 1 (a := o • i.𝔸.h + c) (by simp) ⟨by linarith, by positivity⟩ ⟨by linarith, by nlinarith⟩
  have sum : (y * η + x * η : ℝ≥0∞) ≤ ↑((D + (y + x) : ℕ) * η) := by simp [add_mul]
  refine ⟨⟨last.neg, last.inj, fun j p => (last.pos j p).trans (by simp [add_mul]), (eq ..).1.trans_le (inside.trans (le_add_self.trans sum)),
    (eq ..).2.trans_le (self.trans (le_self_add.trans sum))⟩, fun U => ?_, fun θ p small => ?_⟩
  · grw [QuaternionForms.Gauge.triangle _ _ (M (o • i.𝔸.h + c)), upper, inside, add_assoc, sum]
  have r1 : (1 : ℝ) ≤ r := mod_cast NeZero.one_le
  have := gen_growth (ρ := ρ) (Z := N (n • i.𝔸.h)) (c := n • i.𝔸.h) (a := o • i.𝔸.h + c - θ • i.𝔸.h) i.A p small
    (by convert ahead.nef (x := 1 - θ) (y := 1) (by nlinarith) (by nlinarith) using 1; rw [e]; module)
  grw [sub_add_cancel, spans _ (_ - _)] at this
  grw [← sum, ← this, ← self, ← lower, ← QuaternionForms.Gauge.triangle, add_comm (Grand.ParametrisedFamilies.gauge _ _ _), ← QuaternionForms.Gauge.triangle]

end FormsAsCovers.Summit.Far.Subquotient₃
