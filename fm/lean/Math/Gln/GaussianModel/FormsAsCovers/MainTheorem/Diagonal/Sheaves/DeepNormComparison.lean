import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticePairs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.TwistLipschitz

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks ZeroObject
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness (Sub)
open Robustness.Inner (shift)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {r N : ℕ} {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Stage r}

def Test.Related {l : Stage r} (T : Test l.𝔸) (N : ℕ) (m : ℝ) (η ζ : ℝ≥0) (x : ℝ)
    (G : ∀ (V : ModuleCat.{0} l.c.R) (ρ : l.B →+* Module.End l.c.R V), Sub l.𝒜 ρ → Prop := ⊤) : Prop :=
  ∃ (V : ModuleCat.{0} l.c.R) (ρ : l.B →+* Module.End l.c.R V) (Φ W : Sub l.𝒜 ρ) (a : Bool → ℝ), Φ.IsFinite ∧ a true - a false = x ∧ ∀ k, ∃ (Γ Z : Sub l.𝒜 ρ) (f : _) (b : _),
    T.Pair N Γ Z m (a k + b) b η ∧
    (Robustness.IsMap ρ ρ f ∧ G V ρ Γ) ∧ (∀ D, (Φ.row D).map f ≤ Γ.row D ∧ (W.row D).map f ≤ Z.row D) ∧ ∀ n ∈ Icc 1 N, letI D := n • l.h
      𝔤 (Φ.row D) (W.row D) + 𝔤 (Γ.row D) (Z.row D) ≤ 2 * 𝔤 ((Φ.row D).map f) (Z.row D) + ζ

variable (𝒰) in
def DeepNorm (T : ∀ i, Test (L i).𝔸) (A : ℝ) : Prop := ∀ ⦃Q⦄, Robustness.Ranks.IsDeep (L := L) 𝒰 Q → ∀ ε > 0, ∀ᶠ i in 𝒰, |value (T i).t (Q i)| ≤ A * size (L i).h (Q i) + ε

theorem DeepNorm.back {T : ∀ i, Test (L i).𝔸} {A} (h : DeepNorm 𝒰 T A) (unit : ∀ i, (L i).κ.unit = ∅) (pos : 0 < A) : IsDeepTest 𝒰 fun i Q => (T i).back Q / (A * cost r r) := by
  have c := cost_twist_constant_pos r r
  refine ⟨.of_forall fun i _ _ _ t _ _ _ => by dsimp only; rw [Test.back_add t, add_div], fun Q deep ε z => ?_⟩
  refine (h (Q := fun i => (Shear.tw _ _ (-(r • (L i).h))).obj (Q i)) (fun ε z => ?_) (ε * (A * cost r r)) (by positivity)).mono fun i k => ?_
  · filter_upwards [deep _ (div_pos z c), eventually_mem_nhdsWithin] with θ k (p : 0 < θ)
    refine k.mono fun i ⟨k, small⟩ => ⟨⟨squeeze_zero (fun _ => thin_nonneg ..) (fun _ => thin_tw (L i).ample.nef dom_back ..) (by simpa using k.1.const_mul (cost r r)),
      fun y m => ObjectProperty.hom_ext _ (Grand.GradedComplexes.kills_id.1 (FormsAsCovers.Tests.Mods.kills_twist_obj.2 (Grand.GradedComplexes.kills_id.2 (congrArg (·.hom) (k.2 y m))))), by simp [unit i]⟩, ?_⟩
    grw [Kind.gauge, thin_tw (L i).ample.nef dom_back, size_tw (L i).ample.nef dom_back, mul_left_comm, ← mul_add]; exact (le_div_iff₀' c).1 small
  · grw [abs_div, abs_of_pos (mul_pos pos c), div_le_iff₀ (by positivity), Test.back, k, size_tw (L i).ample.nef dom_back]; linarith

theorem isFit_iff (unit : ∀ i, (L i).κ.unit = ∅) {M M' : ∀ i, (L i).Mod} (f : ∀ i, M i ⟶ M' i) {ε} (h : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, isoError ((f i).app (n • (L i).h)) ≤ ε) :
    IsFit 𝒰 N M ↔ IsFit 𝒰 N M' := by
  constructor <;> refine fun ⟨m, k⟩ => ⟨m + ε, (k.and h).mono fun i k n o => ⟨?_, by simp [Kind.Inverts, unit]⟩⟩ <;>
    linarith [(k.1 n o).1, k.2 n o, Far.Line.isoError_eq_sub ((f i).app (n • (L i).h)), rank_le_src ((f i).app (n • (L i).h)), rank_le_tgt ((f i).app (n • (L i).h))]

variable (r) [NeZero r]

set_option maxHeartbeats 400000 in
theorem exists_related : ∃ (N : ℕ) (C : ℝ≥0), 0 < N ∧ ∀ {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Stage r} {T : ∀ i, Test (L i).𝔸} {A m : ℝ} {η ζ : ℝ≥0} {x : ι → ℝ}, (∀ i, (T i).Suits (L i)) →
    (∀ᶠ i in 𝒰, (L i).κ.Small (L i).A ((N : ℝ)⁻¹ • (L i).h)) → DeepNorm 𝒰 T A → A ∈ Set.Ioc 0 1 → 0 < η → (∀ᶠ i in 𝒰, (T i).Related N m η ζ (x i)) →
      ∀ᶠ i in 𝒰, |x i| ≤ C * (η + A * ζ) := by
  obtain ⟨K, ranks, one⟩ := ((Robustness.Ranks.exists_rank r).and (eventually_ge_atTop 1)).exists
  obtain ⟨⟨N, C, big, round⟩, c⟩ := And.intro (exists_deep r K) (cost_twist_constant_pos r r)
  refine ⟨N + K + r, (2 * (C + cost r r * (K * K * (4 * C + 1) + 1))).toNNReal, by omega, fun {ι 𝒰 L T A m η ζ x} suits small norm ⟨pA, lA⟩ pos related => ?_⟩
  have unit (i) := (suits i).unit
  obtain ⟨σ, rank, rows⟩ := ranks 𝒰 (small.mono fun _ s => Far.Line.small_of_le s one (by lia)) (norm.back unit pA)
  have data : ∀ᶠ i in 𝒰, ∃ (M : (L i).Mod) (a : Bool → ℝ), a true - a false = x i ∧ ∀ k, ∃ (Q : (L i).Cx) (M₀ M₁ M₂ : (L i).Mod) (f : M ⟶ M₀) (u : M₁ ⟶ M₀) (v : M₁ ⟶ M₂) (w : coh 0 Q ⟶ M₂),
      (L i).κ.Has (L i).h Q ∧ (∀ θ > (0 : ℝ), 2 * r * θ ≤ 1 → (L i).κ.gauge (L i).h θ Q ≤ C * m * θ) ∧ |(T i).back Q - a k| ≤ C * η ∧ ∀ n ∈ Icc 1 K, letI D := n • (L i).h
        isoError (f.app D) ≤ ζ ∧ isoError (u.app D) ≤ C * η ∧ isoError (v.app D) ≤ C * η ∧ isoError (w.app D) ≤ C * η ∧ irreg Q D ≤ C * η := by
    filter_upwards [small, related] with i small ⟨V, ρ, Φ, W, a, fin, e, h⟩
    refine ⟨(shift Φ (r • (L i).h)).sp (shift W (r • (L i).h)), a, e, fun k => ?_⟩
    obtain ⟨Γ, Z, f, b, p, ⟨comm, -⟩, into, size⟩ := h k
    obtain ⟨Q, has, thin, ⟨_, _, u, v, w, near⟩, test⟩ := round (suits i) (Far.Line.small_of_le small big (by lia)) (p.mono (by lia))
    have x : (shift Φ (r • (L i).h)).IsFinite := fun _ => fin _
    have y : (shift Γ (r • (L i).h)).IsFinite := fun _ => p.finite _
    obtain ⟨g, eq⟩ := x.exists_hom (C := shift W (r • (L i).h)) (C' := shift Z (r • (L i).h)) y comm (fun _ => (into _).1) fun _ => (into _).2
    refine ⟨Q, _, _, _, g, u, v, w, has, thin, by simpa using test, fun n o => ⟨?_, near n o⟩⟩
    have top (D) := ne_top_of_le_ne_top (p.finite.ne_top (Z.row D)) ((𝔤).mono_left (into D).1)
    have k := ENNReal.toReal_le_add (size (n + r) (by grind)) (ENNReal.mul_ne_top (by simp) (top _)) (by simp)
    rw [ENNReal.toReal_add (a := 𝔤 _ _) (b := 𝔤 _ _) (fin.ne_top _) (p.finite.ne_top _), ENNReal.toReal_mul, add_smul] at k
    rw [Far.Line.isoError_eq_sub, eq, x.len_sp_obj_eq_toReal, y.len_sp_obj_eq_toReal]; exact sub_le_iff_le_add'.2 k
  obtain ⟨s, mem : ∀ᶠ i in 𝒰, i ∈ s, data⟩ := data.exists_mem
  have _ (i) : Nonempty (L i).Mod := ⟨0⟩; have _ (i) : Nonempty (L i).Cx := ⟨0⟩
  choose! M a diff Q M₀ M₁ M₂ data using data
  choose! f u v w has thin test near using data
  have key (k) : ∀ᶠ i in 𝒰, |A * cost r r * σ M - a i k| ≤ (C + cost r r * (K * K * (4 * C + 1) + 1)) * (η + A * ζ) := by
    have deep : Robustness.Ranks.IsDeep 𝒰 (Q · k) := fun ε z => by
      have t (c : ℝ) := tendsto_nhdsWithin_of_tendsto_nhds (s := .Ioi 0) ((continuous_const_mul c).tendsto' 0 0 (mul_zero _))
      filter_upwards [eventually_mem_nhdsWithin, (t (2 * r)).eventually_le_const one_pos, (t (C * m)).eventually_le_const z] with θ x y z
      exact mem.mono fun i o => ⟨has i o k, (thin i o k θ x y).trans z⟩
    have move {M M' : ∀ i, (L i).Mod} (f : ∀ i, M i ⟶ M' i) {ε} (h : ∀ i ∈ s, ∀ n ∈ Icc 1 K, isoError ((f i).app (n • (L i).h)) ≤ ε) (fit : IsFit 𝒰 K M ∨ IsFit 𝒰 K M') :
        IsFit 𝒰 K M ∧ IsFit 𝒰 K M' ∧ |σ M - σ M'| ≤ K * (K * ε) :=
      have e := isFit_iff unit f (mem.mono h); have x := fit.elim id e.2
      ⟨x, e.1 x, rank.near f x (e.1 x) (mem.mono fun i o => (sum_le_sum (h i o)).trans (by simp))⟩
    obtain ⟨-, fit, e₁⟩ := move (w · k) (near · · k · · |>.2.2.2.1) (.inl (deep.isFit K).1)
    obtain ⟨fit, -, e₂⟩ := move (v · k) (near · · k · · |>.2.2.1) (.inr fit)
    obtain ⟨-, fit, e₃⟩ := move (u · k) (near · · k · · |>.2.1) (.inl fit)
    obtain ⟨-, -, e₄⟩ := move (f · k) (near · · k · · |>.1) (.inr fit)
    filter_upwards [mem, rows deep (NNReal.coe_pos.2 pos)] with i o e
    grw [sum_le_sum (near i o k · · |>.2.2.2.2), sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at e
    have close : |σ M - (T i).back (Q i k) / (A * cost r r)| ≤ (4 * (K * K * C) + 1) * η + K * K * ζ := by simp only [abs_le] at e e₁ e₂ e₃ e₄ ⊢; constructor <;> linarith
    rw [sub_div' (by positivity), abs_div, abs_of_pos (mul_pos pA c), div_le_iff₀' (by positivity), mul_comm (σ M), mul_add] at close
    grw [abs_sub_le _ ((T i).back (Q i k)), close, test i o k]; nth_grw 1 [lA]
    linarith [show 0 ≤ cost r r * (K * K * η) + (C + cost r r * (K * K * (4 * C) + 1)) * (A * ζ) by positivity]
  filter_upwards [mem, key true, key false] with i o p q
  rw [← diff i o, Real.coe_toNNReal _ (by positivity)]; rw [abs_le] at p q ⊢; constructor <;> linarith

omit [NeZero r] in
variable {r} in
theorem Test.Pair.related {l : Stage r} {T : Test l.𝔸} {V : Type} [AddCommGroup V] [Module l.c.R V] {ρ : l.B →+* Module.End l.c.R V} {Γ Z : Sub l.𝒜 ρ} {m a a' η} {ζ : ℝ≥0}
    (p : T.Pair N Γ Z m a a' η) (h : ∀ n ∈ Icc 1 N, 𝔤 (Γ.row (n • l.h)) (Z.row (n • l.h)) ≤ ζ) : T.Related N m η ζ (a - a') := by
  refine ⟨.of _ V, ρ, Γ, Z, (cond · (a - a') 0), p.finite, sub_zero _, Bool.forall_bool.2 ⟨⟨Γ, Γ, .id, a, ?_, ⟨fun _ _ => rfl, trivial⟩, fun D => by simpa using p.le D,
    fun n k => by simpa only [Submodule.map_id, (𝔤).self, add_zero, mul_zero, zero_add] using h n k⟩,
    Γ, Z, .id, a', by simpa, ⟨fun _ _ => rfl, trivial⟩, by simp, fun _ _ => by rw [Submodule.map_id, two_mul]; exact le_self_add⟩⟩
  exact { p with le := le_rfl, kill y k D := (p.kill y k D).trans (p.le _), top := by simpa using p.top, bot := ⟨Γ, le_rfl, by simp, p.top⟩ }

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
