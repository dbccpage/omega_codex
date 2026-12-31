import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.StripReduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.ShiftedTests

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Main Fibres Joint
open Short (IsApt Sequence cone_congr dominates_smul)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)

variable {G : Given} {C : Choices G} {P P₀ α ι I J : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ r N : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X}
  {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} {β : Scales.Band P} {k : List (Scales.LinePolynomialData d β)} {W : Global.Walls R.along.toProduct k} {B D₀ V Z D b U : P → ℝ}
  {γ t : ℝ} {H : (convex P).Convex}

set_option maxHeartbeats 800000 in
theorem Chosen.eventually_isApt (h : Chosen R W B D₀ V r γ t H Z D b) (first : IsFirst R.along.toProduct (U + (4 : ℝ) • β.U) H) (cU : IsConvex U) (mem : β.Z ∈ R.map.base.cone) (mz : β.z ∈ R.map.base.cone)
    (size : B + Global.tips R.along.toProduct - R.size ∈ R.map.base.cone) (one : 1 ≤ γ) {Ω : J → P → ℝ} (mB : B ∈ R.map.base.cone)
    (dom : ∀ j, D₀ + B - (Ω j)⁺ ∈ R.map.base.cone ∧ IsConvex (D₀ + B + (Ω j)⁺)) {c : ℝ}
    (c0 : 0 < c) (le : ∀ j, c • V⁺ ≤ (Ω j)⁺) (pos : 0 < N) : ∀ᶠ x : ℝ in 𝓝[>] 0, IsApt R.toFooted H.1 Z ((γ * x * c) • V⁺) ∅ N β fun j => (γ * x) • (Ω j)⁺ := by
  obtain ⟨⟨A, a, a0, strip, less, above⟩, ⟨mD, e, ⟨e0, -⟩, rfl⟩, _, slow⟩ := And.intro h.above (And.intro h.extra first.slow)
  have times {u} {t : ℝ} (m : u ∈ R.map.base.cone) (z : 0 ≤ t) := R.map.base.cone.smul_mem z m
  have cv {u v} (m : u ∈ R.map.base.cone) (e : u = v) : IsConvex v := R.map.base.convex (e ▸ m)
  have γ0 := one_pos.trans_le one; have N1 : (1 : ℝ) ≤ N := mod_cast pos; have whole := R.mem_cone.2 ⟨R.comes_size, R.size_nonneg⟩
  have long : b - B ∈ R.map.base.cone := cone_congr (add_mem h.long mz)
  have mT := cone_congr (v := Global.tips R.along.toProduct) (Short.ends_mem R) (funext fun _ => Finset.sum_apply ..)
  have rest : Z - (β.Z + R.size + e • D₀ + A) ∈ R.map.base.cone := cone_congr (add_mem (add_mem above long)
    (add_mem size (times mT (sub_nonneg.2 one))))
  have low := add_mem rest (add_mem mem whole)
  filter_upwards [eventually_mem_nhdsWithin, Hall.Angles.Ordinary.small_mul (γ * c) a0 |>.filter_mono nhdsWithin_le_nhds,
    Hall.Angles.Ordinary.small_mul (N * γ) (lt_min e0 one_pos) |>.filter_mono nhdsWithin_le_nhds] with x (x0 : 0 < x) thin narrow
  have part {y : ℝ} (l : y ≤ min e 1) : Z - y • (D₀ + B) ∈ R.map.base.cone := cone_congr (add_mem (add_mem (add_mem (add_mem above long) (add_mem mem (times mT γ0.le))) less)
    (add_mem (times mD (sub_nonneg.2 ((div_le_one e0).2 (le_min_iff.1 l).1))) (times mB (sub_nonneg.2 (le_min_iff.1 l).2)))) (by match_scalars <;> field_simp <;> ring)
  have under (j) : Z - (γ * x) • (Ω j)⁺ ∈ R.map.base.cone := cone_congr (add_mem (part (y := γ * x) (by grw [← narrow.le, ← N1, one_mul])) (times (dom j).1 (mul_pos γ0 x0).le))
  refine ⟨H.2, first.large, ⟨((slow.above.add (Global.convex_middle R.along.toProduct Divisors.majorant_mem)).add ((cU.add (β.convex.1.const_mul zero_le_three)).const_mul zero_le_two)).congr fun _ => by dsimp; ring,
    cv (add_mem (add_mem rest whole) (add_mem mD less)) (by module)⟩, cone_congr (add_mem low (add_mem mD less)),
    ⟨1, one_pos, sub_nonneg.1 (R.mem_cone.1 (cone_congr (add_mem (add_mem rest mem) (add_mem mD less)))).2⟩, ⟨smul_nonneg (by positivity) (posPart_nonneg _), ?_⟩, fun _ => False.elim,
    fun j => ⟨⟨(mul_smul ..).trans_le (smul_le_smul_of_nonneg_left (le j) (by positivity)), sub_nonneg.1 (R.mem_cone.1 (under j)).2⟩, under j,
      (dominates_smul ⟨(dom j).2, cv (dom j).1 rfl⟩ (mul_pos γ0 x0).le).mono (cv (times (part narrow.le) (inv_nonneg.2 N.cast_nonneg)) (by match_scalars <;> field_simp))⟩⟩
  simpa only [smul_smul, div_mul_cancel₀ _ a0.ne'] using (dominates_smul (t := γ * x * c / a) strip (by positivity)).mono
    (cv (v := Z - _) (add_mem (add_mem low mD) (times less (sub_nonneg.2 ((div_le_one a0).2 thin.le)))) (by module))

variable {R : Diagonal.True.Footed C.𝓖 X turn} {K M a : ℝ} {g : J → P → ℝ} {h : IsApt R H.1 Z V ∅ N β g} {E : Sequence X H.1 Z V ∅ K} {l : Filter I} {φ : I → ℕ} {lim : Tendsto φ l atTop}

abbrev ApproximateTestSequence.scales (T : ApproximateTestSequence h E lim k M a) := scalesAt h E lim T.T T.plain

theorem ApproximateTestSequence.exists_suited (T : ApproximateTestSequence h E lim k M a) (deep : a / M ∈ Set.Ioc 0 1) {ε} (pos : 0 < ε) : ∃ U ∈ 𝓝 1, Slow.Suited R.map.wide (R.cell U) T.scales N ε 2 (a / M) ∧
    ∀ K > 0, ∀ n ≤ K, Slow.Suited R.map.wide (R.cell U) (T.scales.forwardShiftedScales n) N ε 2 (a / M) K := by
  have killers (i j) : 0 ≤ (T.scales.g i j).1 ∧ (T.scales.g i j).1 ≤ T.scales.E i ∧ (T.scales.E i).1 - T.scales.g i j ∈ R.map.base.cone :=
    ⟨smul_nonneg (by positivity) (h.thin.1.trans (h.base j).1.1), smul_le_smul_of_nonneg_left (h.base j).1.2 (by positivity),
      Set.mem_of_eq_of_mem (smul_sub ..).symm (R.map.base.cone.smul_mem (by positivity) (h.base j).2.1)⟩
  have small : T.scales.IsSmall N := .of_forall fun i j => ⟨(killers i j).1, (killers i j).2.1, (killers i j).2.2,
    smul_comm (4 ^ E.n (φ i) : ℝ) (N : ℝ)⁻¹ Z ▸ dominates_smul (h.base j).2.2 (by positivity)⟩
  exact (T.steady id tendsto_id ε pos).imp fun _ => .imp_right fun steady => ⟨⟨⟨_, R.flow_over_base.spans⟩, small, killers, steady, one_le_two, deep⟩,
    fun K p n le => ⟨⟨_, R.flow_over_base.spans⟩, small, killers, steady.isSteady_forwardShiftedScales p le, one_le_two, deep⟩⟩

end FormsAsCovers.Summit.Far.Long
