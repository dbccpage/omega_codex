import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.BandPoles
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.Tube
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.PatchDivisor

noncomputable section

namespace FormsAsCovers.Infinity.Pole
open Grand Grand.Limit Real Set Filter Topology NumberField
open FormsAsCovers.Graph hiding seen
open FormsAsCovers.Tests.Flat (IsUnits Label std seen mem_div_iff)
open FormsAsCovers.Tests.Global (space)
open FormsAsCovers.Tube (view)
open Deep (Sits Finds)
open scoped ContDiff

variable {n : ℕ} {P : Type}

def InLevel (c : Chain n) (N : ℕ) (δ : ℝ) : Prop := (c.z = 0 ∧ ∃ g, dist g std ≤ δ ∧ Tube.Stays (seen c g) ∧ Tube.Accurate (seen c g) N) ∨
  ∃ b, Patch.InPatch c δ b ∧ Patch.HasCells b N fun i => 𝔸.finite (Tube.diag (Pi.single i 1))

def cutOff (F W : P → ℝ) (p : P) : ℝ := max (min (F p - W p) (3 * W p)) 0

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {ψ : ℝ → ℝ}

theorem IsOrder.isUnder [RankOne n] {c : Chain n} {M W X} (h : IsOrder c ψ M W) (f : c.IsFixed) (le : ∀ σ, ψ σ ≤ if |σ| ≤ 1 / 5 then 1 else 0)
    (strict : X ≤ W - M * (c.z + c.mirror.z)) : IsUnder c X := by
  refine ⟨fun {σ} near ne => ?_, fun q pos => ?_⟩
  · have z := isFinite_of_graph f ne
    refine le_trans (by simpa [z.1, z.2] using strict) (hasSum_le (fun s => ?_) (h.1 z) (hasSum_ite_eq σ (graph c σ)))
    refine (mul_le_mul_of_nonneg_left (le s) (graph_nonneg ..)).trans ?_
    obtain rfl | e := eq_or_ne s σ
    · simp only [near, ite_true, mul_one, le_rfl]
    rw [ite_eq_right e, mul_boole]
    exact (ite_eq_right_iff.2 fun l => by_contra fun a => e (GraphBandOrders.graph_apart f a ne (by linarith [abs_sub s σ]))).le
  have := mul_le_mul_of_nonneg_left (le (spot c)) (depth_nonneg c)
  replace h := le_of_abs_le (h.2 q)
  split_ifs at this with near
  swap; · linarith
  have z := q.2.choose_spec.z_pos
  refine ⟨by linarith, (div_le_iff₀ z).1 ?_⟩
  calc _ ≤ exp (spot c) := (le_mul_of_one_le_right (div_nonneg c.mirror.z_nonneg z.le) (le_add_of_nonneg_right (sq_nonneg _))).trans (le_exp_log _)
    _ ≤ _ := by grw [le_of_abs_le near, exp_bound_div_one_sub_of_interval] <;> norm_num

variable [PairPlaces n P] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)

omit [IsGauss (Fld n)] in
def HasTube (S : Set P) (ε : ℝ) (W e m : P → ℝ) : Prop := ∀ D ∈ (space S).Div, 0 ≤ D → D ≤ (fun p : S => W p) ⊔ 0 →
  ∃ (g : S → Label n) (ξ η : S → ℝ) (a b : Fin (frank n) → S → ℝ), Near.IsTube (space S) (fun p => pole p.1) (W ·) D (e ·) (m ·) g ξ η a b ∧
    ∀ p : S, 0 < e p → ∃ A B E, Sits (view (pair p.1).chain 1) ε (g p) A B E

include hi two

variable (P) in
theorem exists_hasTube {η : ℝ} (pη : 0 < η) : ∃ L, ∀ᶠ ε in 𝓝[>] 0, ∀ {N δ C d} {F : P → ℝ}, Finds N (fun p => view (pair p).chain 1) ε δ C d F →
    ∀ {W R : P → ℝ}, IsDivisor W → IsDivisor R → ∃ m : P → ℝ,
      (∀ {p g A B E}, IsGood η (pair p) → Sits (view (pair p).chain 1) ε g A B E → E - R p ≤ max (F p) 0 → W p ≤ cutOff F W p + m p) ∧
      ∀ S, (∀ p ∈ S, IsGood η (pair p) ∧ 0 ≤ R p + L * pole p ∧ IsUnder (pair p).det (4 * W p + R p + L * pole p)) → HasTube S ε W (cutOff F W) m := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  have U : IsUnits fun p : P => view (pair p).chain 1 := ⟨(Patch.hasUnits_views P).1.1, (Patch.hasUnits_views P).1.2⟩
  obtain ⟨K, t, l, _, dual, on⟩ := exists_onTube hi two pη
  obtain ⟨G, L, dG, duration⟩ := exists_duration hi two P pη
  refine ⟨L, ?_⟩
  filter_upwards [on, duration, Deep.eventually_isTube U dual] with ε on duration tube N δ C d F finds W R dW dR
  have dF : IsDivisor F := finds.dominated
  have dz := (convex_pole (P := P)).isDivisor
  refine ⟨fun p => max (2 * W p + R p + L * pole p - G p) 0, fun good s le => ?_, fun S h D dD pD le => ?_⟩
  · have := (duration good s).2
    clear * - this le; grind [cutOff]
  have div {u : P → ℝ} (h : IsDivisor u) : (fun p : S => u p) ∈ (space S).Div := mem_div_iff.2 ⟨u, h, fun _ => rfl⟩
  have := tube (S := space S) Subtype.val_injective (fun _ => .rfl) 1 one_pos (W ·) D dD _ (div (u := cutOff F W) (by unfold cutOff; fun_prop))
    _ (div (((((dW.const_mul 2).add dR).add (dz.const_mul L)).sub dG).max .zero)) pD (fun _ => le_max_right ..) (fun _ => le_max_right ..) le
    ⟨3, by simp, fun p => by simp only [Pi.inf_apply, Pi.sup_apply, Pi.zero_apply]; clear * -; grind [cutOff]⟩ fun ⟨p, m⟩ pos => ?_
  · simpa only [Tube.view_z] using this
  obtain ⟨good, pR, under⟩ := h p m
  obtain ⟨lt, pW⟩ : W p < F p ∧ 0 < W p := by simpa [cutOff] using pos
  suffices ∃ g A B E, Sits (view (pair p).chain 1) ε g A B E ∧ F p ≤ E from have ⟨_, _, _, E, s, le⟩ := this
    (on good s).2 under (by clear * - le lt pW; grind [cutOff]) pW.le fun pos => by linarith [(duration good s).1, (lt_max_iff.1 pos).resolve_right (lt_irrefl _)]
  obtain z | z := (view (pair p).chain 1).z_nonneg.eq_or_lt'
  · obtain ⟨g, d, s, -, le⟩ := finds.sharp z (pW.trans lt)
    exact ⟨_, _, _, _, .sharp z d s, le.trans (sub_le_self _ (Chain.fibreWeight_nonneg ..))⟩
  refine (finds.blurred z ?_ (pW.trans lt)).elim fun b ⟨h, _, le⟩ => ⟨_, _, _, _, .blurred h, by rwa [mul_neg]⟩
  simp only [Tube.view_z, Patch.view_one_mirror_z] at z ⊢
  obtain z' | z' := le_or_gt (pair p).chain.mirror.z 0
  · linarith
  simpa only [legs_det] using (under.pole (isQuaternion_det hi two z z').1 (by linarith)).2

variable (P) in
theorem exists_tube {η : ℝ} (pη : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ N ≠ 0,
    ∃ δ > 0, ∃ d ≠ 0, ∃ (C : ℝ) (F : P → ℝ), Finds N (fun p => view (pair p).chain 1) ε δ C d F ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → (∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) → ψ ≤ 1 → ∃ (B W m : P → ℝ) (M : ℝ),
      B.FactorsThrough (fun p => (pair p).det) ∧ (∀ p, IsOrder (pair p).det ψ M (B p)) ∧
      (∀ p, 4 * W p = B p - M * (pole p + (pair p).chain.mirror.z) - (pair p).chain.zp N - (pair p).chain.zp d) ∧
      (∀ p, IsGood η (pair p) → InLevel (view (pair p).chain 1) N δ → W p ≤ cutOff F W p + m p) ∧
      ∀ S : Set P, (∀ p ∈ S, IsGood η (pair p)) → Near.IsBand (space S) (fun p => pole p.1) (W ·) ∧ HasTube S ε W (cutOff F W) m := by
  obtain ⟨L, tube⟩ := exists_hasTube P hi two pη
  have U : IsUnits fun p : P => (pair p).chain := ⟨(PairPlaces.chains P).2, (PairPlaces.chains P).3⟩
  filter_upwards [tube, self_mem_nhdsWithin] with ε tube pε N nN
  have : NeZero N := ⟨nN⟩
  obtain ⟨δ, pδ, d, nd, C, F, finds⟩ := Deep.exists_finds N (c := fun p : P => view (pair p).chain 1) (U.smul _) pε
  have : NeZero d := ⟨nd⟩
  refine ⟨min δ ε, lt_min pδ pε, d, nd, C, F, ⟨finds.1, finds.2, finds.3, fun z l => finds.4 z (le_min_iff.1 l).1, fun h => finds.5 (h.mono (min_le_left ..))⟩,
    fun ψ smooth near one => ?_⟩
  obtain ⟨M, pM, band⟩ := ((eventually_ge_atTop 0).and (exists_convex_equation_isOrder (n := base n) two (PairPlaces.dets P) smooth.neg
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun σ m => abs_le.1 (near σ m)).neg)).exists
  obtain ⟨H, convex, -, same, order⟩ := band 0
  replace order (p) : IsOrder (pair p).det ψ M (-H p) := by simpa using (order p).mul (-1)
  have cz : IsConvex fun p : P => (pair p).chain.mirror.z := (((IsConvex.of_unit (neg_mem (U.unit _))).max .zero).const_mul (inv_pos.2 (log_pos one_lt_two)).le).congr
    fun p => by rw [Chain.z, Chain.anomaly, Chain.mirror_G, div_eq_inv_mul]; rfl
  obtain ⟨W, cW, eW⟩ : ∃ W : P → ℝ, IsConvex (-W) ∧
      ∀ p, 4 * W p = -H p - (M + |C| + |L|) * (pole p + (pair p).chain.mirror.z) - (pair p).chain.zp N - (pair p).chain.zp d :=
    ⟨fun p => (-H p - (M + |C| + |L|) * (pole p + (pair p).chain.mirror.z) - (pair p).chain.zp N - (pair p).chain.zp d) / 4,
      ((((convex.add ((convex_pole.add cz).const_mul (show 0 ≤ M + |C| + |L| by positivity))).add (U.isConvex_zp₂ N)).add (U.isConvex_zp₂ d)).const_mul
        (show (0 : ℝ) ≤ 4⁻¹ by simp)).congr fun p => by dsimp; ring, fun p => by ring⟩
  obtain ⟨m, cover, tube⟩ := tube finds (W := W) (cW.isDivisor.neg.congr (by simp))
    (((convex_pole.isDivisor.const_mul (|C| + |L| - L)).add (U.isConvex_zp₂ N).isDivisor).add (U.isConvex_zp₂ d).isDivisor)
  refine ⟨fun p => -H p, W, m, _, fun _ _ e => congrArg Neg.neg (same e), fun p => (order p).mono (by linarith [abs_nonneg C, abs_nonneg L]), eW, ?_,
    fun S sub => ⟨⟨⟨_, convex_pole, rfl⟩, fun _ => Chain.z_nonneg _, _, cW, rfl⟩, tube S fun p m => ⟨sub p m, ?_⟩⟩⟩
  · rintro p good (⟨z, g, l, s, acc⟩ | ⟨b, h, cells⟩)
    · refine cover good (.sharp z (le_min_iff.1 l).2 s) (le_of_eq_of_le ?_ (finds.le_sharp z (le_min_iff.1 l).1 s acc))
      simp [pole, Tube.view_z.symm.trans z, sub_sub]
    refine cover good (.blurred (h.mono (min_le_right ..))) (le_max_of_le_left (le_trans ?_ (finds.le_of_blurredBall (h.mono (min_le_left ..)) cells)))
    simp only [Tube.view_z, pole]; linarith [(pair p).chain.fibreWeight_nonneg N, (pair p).chain.fibreWeight_nonneg d,
      mul_le_mul_of_nonneg_right (add_le_add (le_abs_self C) (le_abs_self L)) (pair p).chain.z_nonneg]
  have pos : 0 ≤ |C| + |L| := by positivity
  refine ⟨by linarith [(pair p).chain.fibreWeight_nonneg N, (pair p).chain.fibreWeight_nonneg d, mul_nonneg pos (pair p).chain.z_nonneg], (order p).isUnder (pair p).det_fixed (fun σ => ?_) ?_⟩
  · split_ifs with l; exacts [one σ, (not_not.1 (mt (near σ) l)).le]
  simp only [legs_det]; linarith [eW p, mul_nonneg pos (pair p).chain.mirror.z_nonneg]

end FormsAsCovers.Infinity.Pole
