import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.CharacterApproximation.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.FourierTail

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG E.Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F}
open Metric
open MumfordTateTateForms (tc zc rc rq pt)
open MvPowerSeries (coeff)
local notation "𝔱" => (2 * Real.pi * Complex.I : ℂ)
theorem Eye.four {b : Base} {dg : Degree A} {W : BoundedHeightWordSystem dg b (cF K)} {m : LevelwiseModuleStructure W.L} {σ et r} (E : Eye m σ et r) {ι : ExponentialSizeIndexSets b} {G G' B B' : ComplexMatrixFamily ι ι} (g : Tame et G)
    (g' : Tame et G') (t : Tame et B) (t' : Tame et B') (k : ∀ j, G j * B j = B j * G j) (o : Off et r (fun j => B j * G' j : ComplexMatrixFamily ι ι) fun j => G j * B' j) {x x' p}
    (e : E.act G x' = E.act G' x) (f : E.act B p = p) (f' : E.act B' p = p) : dist x' p = dist x p := by
  have a : E.act B x' = E.act B' x := (E.act_iso _ g).1.1.injective (by
    rw [← (E.act_mul _ _ g t).2, funext k, (E.act_mul _ _ t g).2, e, ← (E.act_mul _ _ t g').2, ← (E.act_off _ _ (E.act_mul _ _ t g').1 o).2, (E.act_mul _ _ g t').2])
  rw [← (E.act_iso _ t).1.dist_eq, a, f, ← (E.act_iso _ t').1.dist_eq x, f']
theorem kron_span {b : Base} {ι ν : ExponentialSizeIndexSets b} (σ : K →+* ℂ) {𝒱 : RenamingMatrixPairSets (fun _ => K) CoverAuxTypeFamily ι ι} {j T} (h : (1, T) ∈ 𝒱 j) (N : Matrix (ν.ι j) (ν.ι j) ℂ) :
    T.map σ ⊗ₖ N ∈ Submodule.span ℂ {s | ∃ θ, ((1 : CoverAuxTypeFamily j), θ) ∈ 𝒱.tn (ν := ν) (ν' := ν) 1 1 j ∧ s = θ.map σ} := by
  have : T.map σ ⊗ₖ N = ∑ q : ν.ι j × ν.ι j, N q.1 q.2 • (T ⊗ₖ single q.1 q.2 (1 : K)).map σ := by
    ext y x; simp [Matrix.sum_apply, sum_prod_type, single_apply, apply_ite σ, ite_and, mul_comm]
  refine this ▸ Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨rfl, fun y x => ?_⟩, rfl⟩)
  have : (Matrix.of fun a' a => (T ⊗ₖ single q.1 q.2 (1 : K)) (a', y) (a, x)) = single q.1 q.2 (1 : K) y x • T := by ext; simp [mul_comm]
  exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simpa using h))
variable {m : SignedMove}
theorem both_sh (j) (μ : Fin (g + g) → ℤ) : both v K (shE m fun _ => μ) j = c.pm K (m.sh Φ.E (Int.castRingHom _ ∘ μ)) ⊗ₖ tq v j (m.sh Φ.E (Int.castRingHom _ ∘ μ)) := by
  rw [← sh_map, ← sh_map]
  exact congrArg₂ (fun a b => c.pm K a ⊗ₖ tq v j b) (Aff.ext rfl (Matrix.map_zero _ (map_zero _)).symm) (Aff.ext rfl (Matrix.map_zero _ (map_zero _)).symm)
theorem sh_into (ok : m.IsAdmissibleMove δ) {M : ℕ → ℕ} {x : c.S.X (FrameProductIndex v)} (h : ∀ μ : ℕ → Fin (g + g) → ℤ, (∀ j i, |μ j i| ≤ M j * c.τ j) → c.S.op (both v K (shE m μ)) x = x) :
    ∃ 𝒱 : RenamingMatrixPairSets (fun _ => K) CoverAuxTypeFamily (FrameProductIndex v) (FrameProductIndex v), c.S.Into 𝒱 x x ∧ ∀ᶠ j in c.UU, ∀ w : Fin (g + g) → ℤ, (∀ i, |w i| ≤ M j) → (1, both v K (shE m fun _ => Φ.E⁻¹ *ᵥ w) j) ∈ 𝒱 j := by
  obtain ⟨u, hu⟩ := Wb.ev_choice (show ∀ᶠ j in c.UU, ∃ u : Multiplicative (Fin (g + g) → ℤ) →* (Matrix ((FrameProductIndex v).ι j) ((FrameProductIndex v).ι j) K)ˣ,
      ∀ μ, (u (.ofAdd μ)).1 = both v K (shE m fun _ => μ) j from (mv_in ok).mono fun j i => ⟨MonoidHom.toHomUnits
    { toFun := fun μ => both v K (shE m fun _ => μ.toAdd) j
      map_one' := by
        rw [both_sh, toAdd_one, Function.comp_def, Function.comp_def]; simp only [Pi.zero_apply, map_zero]
        exact (congrArg₂ (fun a b => c.pm K a ⊗ₖ tq v j b) sh_zero sh_zero).trans (by simp only [pm_one, affineActionMatrix_one, one_kronecker_one])
      map_mul' := fun μ μ' => by
        have e : ∀ (S : Type) [CommRing S], Int.castRingHom S ∘ (μ * μ').toAdd = Int.castRingHom S ∘ μ'.toAdd + Int.castRingHom S ∘ μ.toAdd := fun S _ => by
          ext; simp [add_comm]
        rw [both_sh, both_sh, both_sh, e, e, sh_add ok i, sh_add ok i, permutationMatrix_mul_of_isUnit (sh_unit ok i) (sh_unit ok i), affineActionMatrix_mul, mul_kronecker_mul] }, fun _ => rfl⟩)
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => ∑ k, (Φ.E⁻¹ i k).natAbs
  refine ⟨_, into_self_of_fixed_by_units (S := c.S) (x := x) (n := M * c.τ) (n' := fun j => C * M j) (fun j => MonoidHom.prod 1 (u j)) (squeeze_zero' (.of_forall fun j => by positivity)
    (c.τ_pos.mono fun j p => ?_) ((show Tendsto (fun j => (c.τ j : ℝ)) c.UU atTop from tendsto_natCast_atTop_atTop.comp c.τ_top).const_div_atTop C)) fun a l => ?_,
    hu.mono fun j e w l => ⟨Φ.E⁻¹ *ᵥ w, fun i => ?_, Prod.ext rfl (e _).symm⟩⟩
  · beta_reduce; rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 p), Pi.mul_apply]; norm_cast; nlinarith
  · refine (congrArg _ (c.g.K.S.rename_one₂ _ (.of_forall fun _ => rfl) x)).trans (Eq.trans ?_ (h a fun j i => by exact_mod_cast l j i))
    exact congrFun (c.g.K.S.op_nr _ _ (PeriodBoundConeSystems.IsQuasiIsomorphism₂.unit (.of_forall fun j => (u j (.ofAdd (a j))).isUnit)) (.of_eq (hu.mono fun j e => e _))).symm x
  · rw [mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (l k) (abs_nonneg _))).trans ?_)
    rw [← Finset.sum_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using (Nat.cast_le (α := ℤ)).2 (hC i)) (Nat.cast_nonneg _)
abbrev FlatFrameLevelType (c : Cx A Φ K l k δ Ax) (j : ℕ) := c.Gx.ι j × c.FlatFrameBlockIndex j → SS (g + g) n
def numeratorProduct (c : Cx A Φ K l k δ Ax) (z : Φ.T) (a : Option (Fin c.gens.κ) → ℕ) (p : ParameterSpace n g) : ℂ := ∏ s, (form Φ (c.gens.A s) p.2 (Φ.sec z p.1) * shp Φ z p.2 ^ c.gens.e) ^ a s
def quo (c : Cx A Φ K l k δ Ax) (z : Φ.T) {j : ℕ} (ε : ℂ) (x : c.FlatFrameBlockIndex j) (W : ℕ) (a : Fin c.gens.κ → ℕ) (p : ParameterSpace n g) : ℂ :=
  card (c.FlatFrameBlockIndex j) * (ε * BlockFunction x (Φ.sec z p.1)) ^ W * ∏ s, c.gens.fn s p.2 (Φ.sec z p.1) ^ a s
section
variable {z : Φ.T} {j : ℕ} {h : ℝ} {x : c.FlatFrameBlockIndex j} {p : ParameterSpace n g} (G : c.Gd z h x p)
include G
theorem numeratorProduct_bounded (a) : IsAnalyticBetweenExp ((∑ s, a s : ℕ) * (h + c.gens.e * h)) (numeratorProduct c z a) p := IsAnalyticBetweenExp.prod _ a fun s => (G.form s).mul (G.shp.pow _)
theorem quo_bi {ε : ℂ} (e : ‖ε‖ = 1) (W : ℕ) (a) : IsAnalyticBetweenExp (Real.log (card (c.FlatFrameBlockIndex j)) + W * (0 + h) + (∑ s, a s : ℕ) * h) (quo c z ε x W a) p :=
  (IsAnalyticBetweenExp.mul (f := fun _ => (card (c.FlatFrameBlockIndex j) : ℂ)) ⟨analyticAt_const, Nat.cast_ne_zero.2 card_ne_zero, by
    rw [Complex.norm_natCast, abs_of_nonneg (Real.log_natCast_nonneg _)]⟩ (((IsAnalyticBetweenExp.one e).mul G.Y).pow W)).mul (IsAnalyticBetweenExp.prod _ a G.fn)
theorem numeratorProduct_mul_quotient_eventuallyEq (ε W a) : (fun p => numeratorProduct c z (·.elim (∑ s, a s) 0) p * quo c z ε x W a p) =ᶠ[𝓝 p] fun p => quo c z ε x W 0 p * numeratorProduct c z (·.elim 0 a) p :=
  ((G.form none).1.continuousAt.eventually_ne (G.form none).2.1).mono fun p o => by
    have : ∀ s, form Φ (c.gens.A (some s)) p.2 (Φ.sec z p.1) = c.gens.fn s p.2 (Φ.sec z p.1) * form Φ (c.gens.A none) p.2 (Φ.sec z p.1) := fun s => by
      rw [c.gens.fn_eq, div_mul_cancel₀ _ o]
    simp only [numeratorProduct, quo, Fintype.prod_option, Option.elim, Pi.zero_apply, pow_zero, Finset.prod_const_one, this, mul_assoc _ _ (_ ^ c.gens.e), mul_pow (c.gens.fn _ _ _),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
end
theorem series_numeratorProduct_mul_quotient {z : Φ.T} {j : ℕ} {h : ℝ} {x : c.FlatFrameBlockIndex j} (G : c.Gd z h x (0, px x)) {ε : ℂ} (e : ‖ε‖ = 1) (W a) :
    bi (px x) (numeratorProduct c z (·.elim (∑ s, a s) 0)) * bi (px x) (quo c z ε x W a) = bi (px x) (quo c z ε x W 0) * bi (px x) (numeratorProduct c z (·.elim 0 a)) := by
  rw [← bi_mul (numeratorProduct_bounded G _).1 (quo_bi G e _ _).1, ← bi_mul (quo_bi G e _ _).1 (numeratorProduct_bounded G _).1, bi_congr (numeratorProduct_mul_quotient_eventuallyEq G ε W a)]
variable {z : Φ.T} {o : BoxSides c.b (Fin n)} {β : ∀ j, FlatFrameLevelType c j →+* Matrix ((FrameJetIndex v o).ι j) ((FrameJetIndex v o).ι j) ℂ} {μ D M : ℕ → ℕ} {et r : ℕ → ℝ}
variable (m β z μ D et) in
structure Lw : Prop where
  hz : z ∈ c.Z
  fl : ∀ᶠ j in c.UU, ∃ F : Flt v m o j, F.β = β j
  om : Ord o μ
  le : Le' (c := c) 3 (μ ·) et
  bd : Bud c.b et
  wt : ∀ᶠ j in c.UU, c.wt (Rc.pw v 1) j ≤ μ j
  D : ∀ᶠ j in c.UU, D j ≤ μ j
variable (L : Lw m z β μ D et)
include L
theorem Lw.tame {G : ∀ j, FlatFrameLevelType c j} (hG : ∀ h ≥ 0, ∃ h' : ℝ, ∀ᶠ j in c.UU, ∀ b, c.Gd z h b.2 (0, px b.2) → ∃ H, G j b = bi (px b.2) H ∧
    ∀ p, c.Gd z h b.2 p → IsAnalyticBetweenExp (h' * (μ j * c.τ j ^ 2)) H p) : Tame (ι := FrameJetIndex v o) (κ := FrameJetIndex v o) et fun j => β j (G j) := ⟨ExponentialSizeIndexSets.Sim.refl _, 2, fun ε e => by
  obtain ⟨h, r, h0, r0, r1, g⟩ := exists_good_off_small_set L.hz e
  obtain ⟨h', k⟩ := hG h h0
  filter_upwards [L.fl, g, k, analytic_size_le_cost (v := v) (o := o) L.le L.bd L.wt h' r, L.om] with j ⟨F, f⟩ ⟨B, hB, g⟩ k t om
  have u := fun b (y : b.2 ∉ B) => k b (g _ y _ (mem_closedBall_self r0.le))
  rw [← f]
  exact ⟨(F.up hB r0 r1 om.2.2 fun b y => (u b y).imp fun H a => ⟨a.1, fun p l => ⟨(a.2 p (g _ y p l)).1, (a.2 p (g _ y p l)).le⟩⟩).mono le_rfl t,
    (F.lo hB r0 r1 om.2.2 fun b y => (u b y).imp fun H a => ⟨a.1, fun p l => a.2 p (g _ y p l)⟩).mono le_rfl t⟩⟩
theorem Lw.num : ∀ᶠ j in c.UU, (1 : ℝ) ≤ μ j ∧ (μ j : ℝ) ≤ μ j * c.τ j ^ 2 ∧ (c.τ j * D j : ℕ) ≤ (μ j * c.τ j ^ 2 : ℝ) ∧ (c.τ j : ℝ) ≤ μ j * c.τ j ^ 2 := by
  filter_upwards [L.om, L.D, c.τ_pos] with j a b p
  norm_cast
  have q := Nat.le_self_pow two_ne_zero (c.τ j)
  exact ⟨a.1, Nat.le_mul_of_pos_right _ (pow_pos p _), (mul_comm _ _).trans_le (Nat.mul_le_mul b q), q.trans (Nat.le_mul_of_pos_left _ a.1)⟩
theorem Lw.tameN {a : ℕ → Option (Fin c.gens.κ) → ℕ} (l : ∀ j, ∑ s, a j s ≤ c.gens.κ * D j) :
    Tame (ι := FrameJetIndex v o) (κ := FrameJetIndex v o) et fun j => β j fun b => bi (px b.2) (numeratorProduct c z (a j)) := L.tame fun h h0 => ⟨c.gens.κ * (h + c.gens.e * h), by
  filter_upwards [L.num, L.D] with j u d b _
  refine ⟨_, rfl, fun p G => (numeratorProduct_bounded G _).mono ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast (l j).trans (Nat.mul_le_mul_left _ d)) (mul_le_mul_of_nonneg_left u.2.1 (Nat.cast_nonneg _))) (by positivity)⟩
theorem Lw.tame_of_quotient_series {a : ℕ → Fin c.gens.κ → ℕ} (l : ∀ j, ∑ s, a j s ≤ c.gens.κ * D j) {G : ∀ j, FlatFrameLevelType c j} (hG : ∀ᶠ j in c.UU, ∃ ε : _ → ℂ, ∀ b, ‖ε b‖ = 1 ∧
    (Φ.Ψ Φ.o (px b.2) (Φ.sec z 0) 0 ≠ 0 → G j b = bi (px b.2) (quo c z (ε b) b.2 (c.τ j * D j) (a j)))) :
    Tame (ι := FrameJetIndex v o) (κ := FrameJetIndex v o) et fun j => β j (G j) := L.tame fun h h0 => ⟨(3 * c.lam * (g + g) : ℕ) * 2 + h + c.gens.κ * h, by
  filter_upwards [L.num, L.D, hG, c.ν_eq, c.eventually_logScale_le₂] with j u d ⟨ε, e⟩ w t b G₀
  refine ⟨_, (e b).2 G₀.psi.2.1, fun p G => (quo_bi G (e b).1 _ _).mono ?_⟩
  have a₁ : Real.log (card (c.FlatFrameBlockIndex j)) ≤ (3 * c.lam * (g + g) : ℕ) * c.lg j := by
    rw [Rc.lg, ← Real.log_pow, ← Nat.cast_pow]
    refine Real.log_le_log (Nat.cast_pos.2 card_pos) (Nat.cast_le.2 ?_)
    rw [card_fun, ZMod.card, Fintype.card_fin, pow_mul]; exact Nat.pow_le_pow_left w.2.1 _
  have a₂ := mul_le_mul_of_nonneg_left (t.trans (mul_le_mul_of_nonneg_left u.2.2.2 zero_le_two)) (Nat.cast_nonneg (α := ℝ) (3 * c.lam * (g + g)))
  have a₃ := mul_le_mul_of_nonneg_right u.2.2.1 h0
  have a₄ := mul_le_mul_of_nonneg_right (le_trans (show ((∑ s, a j s : ℕ) : ℝ) ≤ c.gens.κ * μ j by exact_mod_cast (l j).trans (Nat.mul_le_mul_left _ d))
    (mul_le_mul_of_nonneg_left u.2.1 (Nat.cast_nonneg _))) h0
  linarith⟩
theorem Lw.off {a : ℕ → Option (Fin c.gens.κ) → ℕ} (l : ∀ j, ∑ s, a j s ≤ c.gens.κ * D j) (hr : ∀ᶠ j in c.UU, et j ≤ r j ∧ r j ≤ M j) :
    ∃ w : ℕ → (Fin (g + g) → ℤ) → Fn n, (∀ j y, AnalyticAt ℂ (w j y) 0) ∧ Off (ι := FrameJetIndex v o) (κ := FrameJetIndex v o) et r (fun j => β j fun b => bi (px b.2) (numeratorProduct c z (a j))) fun j => β j fun b =>
      bi (px b.2) fun p => ∑ y ∈ piFinset fun _ => Finset.Icc (-M j : ℤ) (M j), w j y p.1 * Complex.exp (𝔱 * (zc y ⬝ᵥ p.2)) := by
  haveI := Fact.mk c.std.1
  obtain ⟨C, r₀, p₀, hP⟩ := thetaGrowth_band_holds K₀ n g _ Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 c.Z c.gens z z.2
  choose w aw bw using fun j => hP (Finsupp.equivFunOnFinite.symm (a j))
  refine ⟨w, fun j y => aw j y _ (mem_ball_self p₀), 2, fun ε e => ?_⟩
  obtain ⟨h, r₁, h0, r0, r1, G⟩ := exists_good_off_small_set L.hz e
  obtain ⟨ρ, r0, r₂, r₃⟩ : ∃ r, 0 < r ∧ r ≤ r₁ ∧ r < r₀ := ⟨min r₁ (r₀ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (half_lt_self p₀)⟩
  filter_upwards [L.fl, G, analytic_size_le_cost (v := v) (o := o) L.le L.bd L.wt ((1 + 115 * (g + g : ℕ)) * (C * (c.gens.κ + 1) + 1)) ρ, L.om, L.num, L.D, L.le, hr,
    c.τ_top.eventually_ge_atTop (2 * (C * (c.gens.κ + 1) + 1))] with j ⟨F, f⟩ ⟨B, hB, G⟩ t om u d s hr τ
  obtain ⟨b, eb⟩ : ∃ b : ℝ, b = C * ((Finsupp.equivFunOnFinite.symm (a j)).degree + 1) + 1 := ⟨_, rfl⟩
  have b₁ : 1 ≤ b := eb ▸ le_add_of_nonneg_left (by positivity)
  have b₂ : b ≤ (C * (c.gens.κ + 1) + 1) * μ j := by
    have : ((Finsupp.equivFunOnFinite.symm (a j)).degree : ℝ) ≤ c.gens.κ * μ j := by
      rw [Finsupp.degree_eq_sum]; exact_mod_cast (l j).trans (Nat.mul_le_mul_left _ d)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add this u.1) (Nat.cast_nonneg (α := ℝ) C), u.1]
  have b₃ : 2 * b ≤ M j := by
    have := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).2 (τ.trans (Nat.le_self_pow three_ne_zero _))) (Nat.cast_nonneg (α := ℝ) (μ j))
    push_cast at this; beta_reduce at s; linarith [hr.1, hr.2]
  have an : ∀ y : c.FlatFrameBlockIndex j, ∀ p ∈ closedBall ((0 : Fin n → ℂ), px y) ρ, p.1 ∈ ball 0 r₀ ∧ AnalyticAt ℂ (fun p : ParameterSpace n g =>
      ∑ y ∈ piFinset fun _ => Finset.Icc (-M j : ℤ) (M j), w j y p.1 * Complex.exp (𝔱 * (zc y ⬝ᵥ p.2))) p := fun y p l =>
    have i := mem_ball.2 (((le_max_left _ _).trans l).trans_lt r₃)
    ⟨i, Finset.analyticAt_fun_sum _ fun y _ => ((aw j y _ i).comp (f := Prod.fst) analyticAt_fst).fun_mul (analyticAt_exp_mul_dotProduct _ p)⟩
  have G := fun y i p l => (numeratorProduct_bounded (G y i p (closedBall_subset_closedBall r₂ l)) (a j)).1
  rw [← map_sub, ← f]
  refine (F.up (a := b - 1 - M j ^ 2 / (2 * b) + 115 * (g + g : ℕ) * b) hB r0 (r₂.trans r1) om.2.2 fun y i => ⟨_, (bi_sub (G _ i _ (mem_closedBall_self r0.le))
    (an _ _ (mem_closedBall_self r0.le)).2).symm, fun p l => ⟨(G _ i p l).fun_sub (an _ p l).2, MumfordTateTateForms.LU.four_tail (fun y => w j y p.1) b₁ (fun y => ?_) p.2 ?_
      ((bw j _ (an _ p l).1).2 p.2) (M j)⟩⟩).mono le_rfl ?_
  · rw [eb, add_sub_cancel_right]; exact (bw j _ (an _ p l).1).1 y
  · have : dist p.2 (px y.2) ≤ ρ := (le_max_right _ _).trans l
    linarith [norm_le_norm_add_norm_sub' p.2 (px y.2), dist_eq_norm p.2 (px y.2), show ‖px y.2‖ ≤ 1 from (MumfordTateTateForms.LU.norm_pt _).1]
  have a₁ : (M j : ℝ) ≤ M j ^ 2 / (2 * b) := by rw [le_div_iff₀ (by linarith), sq]; exact mul_le_mul_of_nonneg_left b₃ (Nat.cast_nonneg _)
  have a₂ := mul_le_mul_of_nonneg_left (b₂.trans (mul_le_mul_of_nonneg_left u.2.1 (by positivity))) (show (0 : ℝ) ≤ 1 + 115 * (g + g : ℕ) by positivity)
  linarith [hr.2]
theorem Lw.fix {a : ℕ → Option (Fin c.gens.κ) → ℕ} (l : ∀ j, ∑ s, a j s ≤ c.gens.κ * D j) (hr : ∀ᶠ j in c.UU, et j ≤ r j ∧ r j ≤ M j) (E : ScalePairCondition (c := c) et r)
    (ok : m.IsAdmissibleMove δ) {x : c.S.X (FrameProductIndex v)} (h : ∀ μ : ℕ → Fin (g + g) → ℤ, (∀ j i, |μ j i| ≤ M j * c.τ j) → c.S.op (both v K (shE m μ)) x = x) :
    E.act (ι := FrameJetIndex v o) (κ := FrameJetIndex v o) (fun j => β j fun b => bi (px b.2) (numeratorProduct c z (a j))) (E.red (c.S.cp 1 x)) = E.red (c.S.cp 1 x) := by
  obtain ⟨w, aw, f⟩ := L.off l hr
  obtain ⟨𝒱, i, u⟩ := sh_into ok h
  obtain ⟨t, e⟩ := E.act_off _ _ (L.tameN l) f
  refine (congrFun e.symm _).trans ((congrArg _ (E.rename_one₂ _).symm).trans (E.alg _ _ _ 1 _ ((mapsIntoStatement_holds _ _ _ c.S).tn 𝒱 x x 1 1 i) le_rfl t ?_))
  filter_upwards [L.fl, u] with j ⟨F, f⟩ u
  have : (fun b => bi (px b.2) fun p => ∑ y ∈ piFinset fun _ => Finset.Icc (-M j : ℤ) (M j), w j y p.1 * Complex.exp (𝔱 * (zc y ⬝ᵥ p.2)) : FlatFrameLevelType c j) =
      ∑ y ∈ piFinset fun _ => Finset.Icc (-M j : ℤ) (M j), (fun _ => .C (tc (w j y))) * fun b => bi (px b.2) fun p => Complex.exp (𝔱 * (zc y ⬝ᵥ p.2)) := funext fun b => by
    have a : ∀ y, AnalyticAt ℂ (fun p : ParameterSpace n g => w j y p.1) (0, px b.2) := fun y => (aw j y).comp (f := Prod.fst) analyticAt_fst
    rw [bi_sum _ fun y _ => (a y).fun_mul (analyticAt_exp_mul_dotProduct _ _), Finset.sum_apply]
    exact Finset.sum_congr rfl fun y _ => by rw [bi_mul (a y) (analyticAt_exp_mul_dotProduct _ _), bi_fst (aw j y)]; rfl
  rw [this, ← f, map_sum]
  refine Submodule.sum_mem _ fun y k => ?_
  rw [map_mul, F.cst, F.chr fun _ => y, ← mul_kronecker_mul, one_mul, ← both_map_algebraMap]
  exact kron_span (ν := c.Gx.mul o.ix) _ (u y fun i => abs_le.2 (Finset.mem_Icc.1 (mem_piFinset.1 k i))) _
theorem Lw.four {a : ℕ → Fin c.gens.κ → ℕ} (ha : ∀ j s, a j s ≤ D j) {G : Bool → ∀ j, FlatFrameLevelType c j} (hG : ∀ᶠ j in c.UU, ∃ ε : _ → ℂ, ∀ u b, ‖ε b‖ = 1 ∧
    (Φ.Ψ Φ.o (px b.2) (Φ.sec z 0) 0 ≠ 0 → G u j b = bi (px b.2) (quo c z (ε b) b.2 (c.τ j * D j) (cond u a 0 j)))) (hr : ∀ᶠ j in c.UU, et j ≤ r j ∧ r j ≤ M j)
    (E : ScalePairCondition (c := c) et r) (ok : m.IsAdmissibleMove δ) {x : c.S.X (FrameProductIndex v)} (h : ∀ μ : ℕ → Fin (g + g) → ℤ, (∀ j i, |μ j i| ≤ M j * c.τ j) → c.S.op (both v K (shE m μ)) x = x)
    {y y' : E.Y (FrameJetIndex v o)} (e : (∀ u, Tame (ι := FrameJetIndex v o) (κ := FrameJetIndex v o) et fun j => β j (G u j)) →
      E.act (κ := FrameJetIndex v o) (fun j => β j (G false j)) y' = E.act (fun j => β j (G true j)) y) : dist y' (E.red (c.S.cp 1 x)) = dist y (E.red (c.S.cp 1 x)) := by
  have sa : ∀ j, ∑ s, a j s ≤ c.gens.κ * D j := fun j => (Finset.sum_le_card_nsmul _ _ _ fun s _ => ha j s).trans_eq (by simp)
  have tG := fun u => L.tame_of_quotient_series (a := cond u a 0) (G := G u) (fun j => by cases u; exacts [by simp, sa j]) (hG.mono fun j ⟨ε, k⟩ => ⟨ε, k u⟩)
  have n₀ : ∀ j, ∑ s : Option (Fin c.gens.κ), s.elim (∑ s, a j s) 0 ≤ c.gens.κ * D j := fun j => by simpa using sa j
  have n₁ : ∀ j, ∑ s : Option (Fin c.gens.κ), s.elim 0 (a j) ≤ c.gens.κ * D j := fun j => by simpa using sa j
  refine E.four (tG false) (tG true) (L.tameN n₀) (L.tameN n₁) (fun j => ((Commute.all _ _).map (β j)).eq) ⟨0, fun ε p => ?_⟩
    (e tG) (L.fix n₀ hr E ok h) (L.fix n₁ hr E ok h)
  obtain ⟨η, ρ, -, r0, -, w⟩ := exists_good_off_small_set L.hz p
  filter_upwards [L.fl, hG, w] with j ⟨F, f⟩ ⟨ε', k⟩ ⟨B, hB, w⟩
  rw [← (β j).map_mul, ← (β j).map_mul, ← (β j).map_sub, ← f]
  refine F.off hB (fun b y => ?_) _ _
  have w := w _ y _ (mem_closedBall_self r0.le)
  rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, (k true b).2 w.psi.2.1, (k false b).2 w.psi.2.1, sub_eq_zero]
  exact series_numeratorProduct_mul_quotient w (k true b).1 _ (a j)
omit L
theorem lower (J : c.Jets) (H : c.Flats) (i : c.WindowInRange v) {e s} (t : Thin v e s) (hM : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam)) (ok : m.IsAdmissibleMove δ)
    (l₀ : Le' (c := c) 0 (c.wt (Rc.pw v 1) ·) (D ·)) (l₄ : Le' (c := c) 4 (D ·) (s ·)) (rp : ∀ a, (∀ j i, a j i ≤ D j) → ∃ θ, Rep e (moveMonomialMatrix v m (c.τ * D) a) θ)
    {f} (hf : f ∈ Hat v e m D) {w : c.S.X (P v)}
    (h : ∀ μ : ℕ → Fin (g + g) → ℤ, (∀ j i, |μ j i| ≤ M j * c.τ j) → c.S.op (both v K (shE m μ)) (ind c.S w) = ind c.S w)
    (α : At (c := c) s M) {y} (a₁ : Fam e y) (a₂ : Fam e (f y)) : dist (α.see (f y)) (α.pl w) = dist (α.see y) (α.pl w) := by
  obtain ⟨a, ha, ef⟩ := hf
  have r₀ := rp 0 fun _ _ => Nat.zero_le _
  have e₁ : mv e (moveMonomialMatrix v m (c.τ * D) 0) (f y) = mv e (moveMonomialMatrix v m (c.τ * D) a) y :=
    (congrArg _ (congrFun ef y)).trans (@Function.invFun_eq _ _ ⟨0⟩ _ _ (((moduleSystemLawsStatement_holds _ _ _ c.S).op_iso _ (epsilon_spec r₀).2.1).2 _))
  obtain ⟨-, om, -, -, rd⟩ := J.at' v i e s M t hM α
  have s0 : Φ.sec α.z 0 = α.z := (c.std.2.1.chart.2 _ α.z.2).2.1
  have : ∀ᶠ j in c.UU, ∃ q : (FlatFrameLevelType c j →+* Matrix ((FrameJetIndex v α.o).ι j) ((FrameJetIndex v α.o).ι j) ℂ) × (Bool → FlatFrameLevelType c j), ∃ (F : Flt v m α.o j) (ε : _ → ℂ), F.β = q.1 ∧ ∀ u,
      q.1 (q.2 u) * Cx.rd v α.z α.o j = Cx.rd v α.z α.o j * (onM α.Ψ (moveMonomialMatrix v m (c.τ * D) (cond u a 0)) j).map (algebraMap K ℂ) ∧
      ∀ b, ‖ε b‖ = 1 ∧ (Φ.Ψ Φ.o (px b.2) (Φ.sec α.z 0) 0 ≠ 0 → q.2 u b = bi (px b.2) (quo c α.z (ε b) b.2 (c.τ j * D j) (cond u a 0 j))) :=
    (H v i m ok _ α.mem α.o 0 _ D α.ok.2.1 l₀).mono fun j ⟨F, ε, e, h⟩ => by
      choose G h using fun u : Bool => h (cond u a 0) fun s => by cases u; exacts [Nat.zero_le _, ha j s]
      exact ⟨(F.β, G), F, ε, rfl, fun u => ⟨(h u).1.symm, fun b => ⟨e b, fun k => (h u).2 b (s0 ▸ k)⟩⟩⟩
  obtain ⟨q, hq⟩ := HeightLimitLattices.ev_choice (fun j => ((algebraMap ℂ _).comp (MvPowerSeries.constantCoeff.comp (MvPowerSeries.constantCoeff.comp
    (Pi.evalRingHom _ (Classical.arbitrary _)))), 0)) this
  have Dm : ∀ᶠ j in c.UU, D j ≤ α.m j := by
    filter_upwards [l₄, α.ok.2.2.1, c.τ_pos] with j a b p
    norm_cast at a b
    exact ((Nat.le_mul_of_pos_right _ (pow_pos p _)).trans a).trans ((Nat.le_mul_of_pos_right _ (pow_pos p _)).trans b)
  have L : Lw m α.z (fun j => (q j).1) α.m D α.et := ⟨α.mem, hq.mono fun j ⟨F, _, f, _⟩ => ⟨F, f⟩, om, α.ok.2.2.2.1, α.ok.2.2.2.2.2.2.1, by
    filter_upwards [l₀, Dm] with j a b
    rw [pow_zero, mul_one] at a; exact (Nat.cast_le.1 a).trans b, Dm⟩
  refine L.four (G := fun u j => (q j).2 u) ha (hq.mono fun j ⟨_, ε, _, k⟩ => ⟨ε, fun u => (k u).2⟩)
    (α.ok.2.2.2.2.2.1.mono fun j b => ⟨α.ok.2.2.2.2.2.2.2 j, by simpa using b⟩) α.E ok h fun tG => ?_
  have sG := fun u r => rd (moveMonomialMatrix v m (c.τ * D) (cond u a 0)) _ r (tG u) (hq.mono fun j ⟨_, _, _, k⟩ => ⟨1, one_ne_zero, (k u).1.trans (by
    rw [OneMemClass.coe_one, one_smul])⟩)
  exact (sG false r₀ _ a₂).2.symm.trans ((congrArg _ e₁).trans (sG true (rp a ha) _ a₁).2)

end TranscendenceDegreeOne.E
