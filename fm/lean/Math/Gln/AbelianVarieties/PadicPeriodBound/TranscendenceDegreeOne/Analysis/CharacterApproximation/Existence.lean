import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.CharacterApproximation.Defs
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.CharacterApproximation.ErrorBound
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.FlatFrames.AnalyticBounds
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.RationalPointNorm
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ThetaGrowth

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
theorem chr_bi {κ : Type} [Fintype κ] {s : ℕ} {f : κ → (Fin n → ℂ) × (Fin s → ℂ) → ℂ} {P : MvPolynomial κ (Fn n)} {x e} (aP : ∀ a, AnalyticAt ℂ (P.coeff a) 0)
    (af : ∀ k, AnalyticAt ℂ (f k) (0, x)) (ae : AnalyticAt ℂ e (0, x)) : bi x e - ∑ a ∈ P.support, .C (tc (P.coeff a)) * ∏ k, bi x (f k) ^ a k =
      bi x fun p => e p - ∑ a ∈ P.support, P.coeff a p.1 * ∏ k, f k p ^ a k := by
  have a₁ : ∀ a, AnalyticAt ℂ (fun p : (Fin n → ℂ) × (Fin s → ℂ) => P.coeff a p.1) (0, x) := fun a => (aP a).comp (f := Prod.fst) analyticAt_fst
  have a₂ : ∀ a : κ →₀ ℕ, AnalyticAt ℂ (fun p => ∏ k, f k p ^ a k) (0, x) := fun a => Finset.analyticAt_fun_prod _ fun k _ => (af k).fun_pow _
  rw [bi_sub ae (Finset.analyticAt_fun_sum _ fun a _ => (a₁ a).fun_mul (a₂ a)), bi_sum _ fun a _ => (a₁ a).fun_mul (a₂ a)]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => by rw [bi_mul (a₁ a) (a₂ a), bi_fst (aP a), bi_prod af])
theorem analyticAt_exp_mul_dotProduct {s : ℕ} (w : Fin s → ℂ) (p) : AnalyticAt ℂ (fun p : (Fin n → ℂ) × (Fin s → ℂ) => Complex.exp (𝔱 * (w ⬝ᵥ p.2))) p :=
  (analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt _).comp analyticAt_snd))).cexp
section
variable {m : SignedMove} {o : BoxSides c.b (Fin n)} {j : ℕ} (F : Flt v m o j) {z : Φ.T}
theorem reading_mul_characterJet {T G} (h : rd v z o j * T = F.β G * rd v z o j) (a : Fin n → ℕ) :
    rd v z o j * (T * (uJ (FrameProductIndex v) o (fun _ => a) j).map (algebraMap K ℂ)) = F.β (G * cH _ (∏ i, (1 + .X i) ^ a i)) * rd v z o j := by
  have : (uJ (FrameProductIndex v) o (fun _ => a) j).map (algebraMap K ℂ) = F.β (cH _ (∏ i, (1 + .X i) ^ a i)) := Eq.trans (by
    ext
    simp only [uJ, jm, Matrix.map_apply, kroneckerMap_apply, map_mul, one_apply, apply_ite (algebraMap K ℂ), map_one, map_zero, ← MvPowerSeries.coeff_map, map_prod,
      map_pow, map_add, MvPowerSeries.map_X, MvPowerSeries.map_monomial]) (F.cst _).symm
  rw [← mul_assoc, h, this, map_mul, mul_assoc, mul_assoc]
  exact congrArg _ ((congrArg _ (F.cst _)).trans ((commute_kronecker_jetMatrix (fun a σ a' σ' => ⟨.C (c.pm ℂ (θ j σ) a.1 a'.1) *
    (sr z σ ((c.fr j).b (c.eG j σ')) * tq v j (tens (Ωs z) (.C 𝔱⁻¹)) a.2 a'.2), fun y w => by
      rw [jm, mul_assoc, MvPowerSeries.coeff_C_mul]; rfl⟩) _).trans (congrArg (· * _) (F.cst _).symm)))
variable {E : Finset (c.FlatFrameBlockIndex j)} {h r ε : ℝ}
theorem chr_rk (k : (E.card : ℝ) ≤ ε * card (c.FlatFrameBlockIndex j)) : (F.β (1 - fun b => if b.2 ∈ E then 0 else 1)).rank ≤ ε * card ((FrameJetIndex v o).ι j) := by
  have := (Nat.cast_le (α := ℝ)).2 (F.rk E)
  rw [show (1 - fun b : c.Gx.ι j × c.FlatFrameBlockIndex j => if b.2 ∈ E then (0 : SS (g + g) n) else 1) = fun b => if b.2 ∈ E then 1 else 0 from funext fun b => by
    by_cases y : b.2 ∈ E <;> simp [y]]
  push_cast at this
  exact le_of_mul_le_mul_right (this.trans ((mul_le_mul_of_nonneg_right k (Nat.cast_nonneg _)).trans_eq (by ring))) (Nat.cast_pos.2 card_pos)
theorem chr_up (G : ∀ x ∉ E, ∀ p ∈ closedBall (0, px x) r, c.Gd z h x p) (r0 : 0 < r) (r1 : r ≤ 1) {r₀ a : ℝ} (r₃ : r < r₀) {M μ : ℕ} (om : ∀ i, o.e j i ≤ M) {t}
    {P : MvPolynomial (Fin c.gens.κ) (Fn n)} (aP : ∀ μ, AnalyticOnNhd ℂ (P.coeff μ) (ball 0 r₀))
    (bP : ∀ ξ ∈ ball (0 : Fin n → ℂ) r₀, ∀ x : Fl g, ‖x‖ ≤ 2 → Φ.Ψ Φ.o x (Φ.sec z ξ) 0 ≠ 0 → ‖Φ.Ψ Φ.o x (Φ.sec z ξ) 0 ^ μ *
      (P.eval₂ (Pi.evalRingHom _ ξ) (fun k => c.gens.fn k x (Φ.sec z ξ)) - Complex.exp (2 * Real.pi * Complex.I * μ * x t))‖ ≤ Real.exp a) :
    MumfordTateTateForms.N.Up 0 (a + μ * h + cost v o M r j) (F.β ((fun b => if b.2 ∈ E then 0 else 1) * ((fun b => bi (px b.2) fun p => Complex.exp (𝔱 * (zc (Pi.single t (μ : ℤ)) ⬝ᵥ p.2))) -
      (polQ (o.e j) P).eval₂ ((cH _).comp MvPowerSeries.C) (Sum.elim (fun k b => bi (px b.2) fun p => c.gens.fn k p.2 (Φ.sec z p.1)) fun i => cH _ (1 + .X i))))) := by
  rw [map_mul, map_sub, eval_truncatedPoly_eq F.β fun _ _ a => (F.cst _).trans (a ▸ (F.cst _).symm), ← map_sub, ← map_mul]
  refine F.up₀ r0 r1 om fun b => ?_
  by_cases y : b.2 ∈ E
  · exact .inl (by simp [y])
  refine .inr ⟨_, Eq.trans (by simp [y, cH]) (chr_bi (fun a => aP a _ (mem_ball_self (r0.trans r₃))) (fun k => ((G _ y _ (mem_closedBall_self r0.le)).fn k).1)
    (analyticAt_exp_mul_dotProduct (zc (Pi.single t (μ : ℤ))) _)), fun p l => ?_⟩
  have i := mem_ball.2 (((le_max_left _ _).trans l).trans_lt r₃)
  have g := G _ y p l
  refine ⟨(analyticAt_exp_mul_dotProduct _ p).fun_sub (Finset.analyticAt_fun_sum _ fun a _ => ((aP a _ i).comp (f := Prod.fst) analyticAt_fst).fun_mul
    (Finset.analyticAt_fun_prod _ fun k _ => (g.fn k).1.fun_pow _)), ?_⟩
  have := bP _ i p.2 (by
    have : dist p.2 (px b.2) ≤ r := (le_max_right _ _).trans l
    linarith [norm_le_norm_add_norm_sub' p.2 (px b.2), dist_eq_norm p.2 (px b.2), show ‖px b.2‖ ≤ 1 from (MumfordTateTateForms.LU.norm_pt _).1]) g.psi.2.1
  rw [norm_mul, norm_pow, norm_sub_rev, MvPolynomial.eval₂_eq'] at this
  have := err_le this (norm_nonneg _) (Real.exp_pos _) g.psi.ge
  rw [Real.log_exp, mul_neg, sub_neg_eq_add] at this
  convert this using 4
  · simp [zc, dotProduct, Pi.single_apply, mul_assoc]
  · rfl
theorem chr_id {B κ : Type} [Fintype κ] {s : ℕ} {E : B → Prop} {_ : DecidablePred E} {D : ℕ} {q : (κ → ℕ) → B → SS s n} {w : B → SS s n} {f : κ → B → SS s n}
    (u : ∀ b, ¬E b → IsUnit (w b) ∧ (∀ k, IsUnit (f k b)) ∧ ∀ a, (∀ k, a k ≤ D) → q a b = w b * ∏ k, f k b ^ a k) {π : B → SS s n} (e : π = fun b => if E b then 0 else 1)
    {G : (κ ⊕ Fin n → ℕ) → B → SS s n} (eG : G = fun a => q (a ∘ .inl) * cH _ (∏ i, (1 + .X i) ^ a (.inr i))) {φ : κ ⊕ Fin n → B → SS s n}
    (eφ : φ = Sum.elim f fun i => cH _ (1 + .X i)) : π * π = π ∧ G 0 ∣ π ∧ (∀ k, φ k ∣ π) ∧ ∀ a, (∀ k, a k ≤ D) → π * G a = π * G 0 * ∏ k, φ k ^ a k := by
  subst e eG eφ
  have q₀ : ∀ b, ¬E b → q 0 b = w b := fun b y => by simpa using (u b y).2.2 0 fun _ => Nat.zero_le _
  refine ⟨funext fun b => by by_cases y : E b <;> simp [y], ind_dvd fun b y => by simpa [q₀ b y] using (u b y).1, fun k => ind_dvd fun b y => ?_, fun a l => funext fun b => ?_⟩
  · cases k with
    | inl k => exact (u b y).2.1 k
    | inr k => exact (MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp)).map MvPowerSeries.C
  · by_cases y : E b
    · simp [y]
    · simp [y, q₀ b y, (u b y).2.2 (a ∘ .inl) fun k => l (.inl k), mul_assoc]
end
theorem Scl.Dτ {s D} (x : Scl v s D) : ∀ᶠ j in c.UU, c.τ j ^ 4 ≤ D j := x.num.mono fun j a => by
  exact_mod_cast (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (c.b.ge j))).trans a.2.2.2.2.2.2.2
theorem Scl.isNegligibleSize {s D} (x : Scl v s D) (C : ℕ) : Lil c.b (fun j => (n * x.t.m j + C * (D j / c.τ j ^ 2 + 1) : ℕ)) (D · + 1) :=
  squeeze_zero' (.of_forall fun j => by positivity) ((x.num.and x.Dτ).mono fun j ⟨⟨a, _, _, _, p, _⟩, b⟩ => by
    have u : ∀ i, D j / c.τ j ^ (i + 1) * c.τ j ≤ D j := fun i => (Nat.mul_le_mul_left _ (Nat.le_self_pow i.succ_ne_zero _)).trans (Nat.div_mul_le_self _ _)
    have b := (Nat.le_self_pow four_ne_zero _).trans b
    beta_reduce
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 p), a]
    norm_cast
    nlinarith [Nat.mul_le_mul_left n (u 5), Nat.mul_le_mul_left C (u 1), Nat.mul_le_mul_left C b])
    ((show Tendsto (fun j => (c.τ j : ℝ)) c.UU atTop from tendsto_natCast_atTop_atTop.comp c.τ_top).const_div_atTop (n + 2 * C : ℕ))
theorem chr (J : c.Jets) (L : c.Flats) : c.Chr := fun v i z hz d s D x m μ t o hμ => by
  haveI := Fact.mk c.std.1
  obtain ⟨C, r₀, p₀, hP⟩ := charactersPolynomialInGenerators_holds K₀ n g l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 c.Z c.gens z z.2
  choose P dP aP bP using fun j => hP t (μ j) (D j / c.τ j ^ 2 + 1)
  obtain ⟨n₁, n₂, n₃, n₄, -⟩ := x.nums
  have s0 : Φ.sec z 0 = z := (c.std.2.1.chart.2 z z.2).2.1
  let o' := x.t.o n
  let B := fun j => c.Gx.ι j × c.FlatFrameBlockIndex j
  let f := fun k (p : (Fin n → ℂ) × Fl g) => c.gens.fn k p.2 (Φ.sec z p.1)
  let w := fun j (ε : ℂ) (y : c.FlatFrameBlockIndex j) (p : (Fin n → ℂ) × Fl g) => card (c.FlatFrameBlockIndex j) * (ε * BlockFunction y (Φ.sec z p.1)) ^ (c.τ j * D j)
  have : ∀ᶠ j in c.UU, ∃ q : ((B j → SS (g + g) n) →+* Matrix ((FrameJetIndex v o').ι j) ((FrameJetIndex v o').ι j) ℂ) × ((Fin c.gens.κ → ℕ) → B j → SS (g + g) n),
      ∃ (F : Flt v m o' j) (ε : B j → ℂ), F.β = q.1 ∧ (∀ b, ‖ε b‖ = 1) ∧ ∀ a, (∀ k, a k ≤ D j) →
        rd v z o' j * (onM (d.mo o') (moveMonomialMatrix v m (c.τ * D) fun _ => a) j).map (algebraMap K ℂ) = F.β (q.2 a) * rd v z o' j ∧
        ∀ b, Φ.Ψ Φ.o (px b.2) z 0 ≠ 0 → q.2 a b = bi (px b.2) fun p => w j (ε b) b.2 p * ∏ k, f k p ^ a k :=
    (L v i m o z hz o' 0 _ D (J.jet d o').1 (x.num.mono fun j a => by
      rw [pow_zero, mul_one]; beta_reduce; exact_mod_cast (Nat.le_mul_of_pos_right _ (pow_pos a.2.2.2.2.1 _)).trans a.2.2.2.2.2.2.1)).mono fun j ⟨F, ε, e, h⟩ => by
      choose! G h using fun (a : Fin c.gens.κ → ℕ) (l : ∀ k, a k ≤ D j) => h (fun _ => a) l
      exact ⟨(F.β, G), F, ε, rfl, e, h⟩
  obtain ⟨q, hq⟩ := HeightLimitLattices.ev_choice (fun j => ((algebraMap ℂ _).comp (MvPowerSeries.constantCoeff.comp (MvPowerSeries.constantCoeff.comp
    (Pi.evalRingHom _ (Classical.arbitrary _)))), 0)) this
  have τ : Tendsto (fun j => (c.τ j : ℝ)) c.UU atTop := tendsto_natCast_atTop_atTop.comp c.τ_top
  exact ⟨{
    C := fun j => B j → SS (g + g) n, β := fun j => (q j).1, γ := fun j => (cH _).comp MvPowerSeries.C
    G := fun j a => (q j).2 (a ∘ .inl) * cH _ (∏ i, (1 + .X i) ^ a (.inr i))
    φ := fun j => Sum.elim (fun k b => bi (px b.2) (f k)) fun i => cH _ (1 + .X i)
    χ := fun j b => bi (px b.2) fun p => Complex.exp (𝔱 * (zc (Pi.single t (μ j : ℤ)) ⬝ᵥ p.2))
    Q := fun j => polQ (o'.e j) (P j), n := fun j => n * x.t.m j + C * (D j / c.τ j ^ 2 + 1)
    isNegligibleSize := x.isNegligibleSize C
    eq := by
      filter_upwards [hq, x.Dτ, c.τ_pos, (J.tame v i z hz _ _ _ n₁ n₂ (n₃ 1 (by omega)) x.ok.1).2.2.2.2] with j ⟨F, ε, e, _, h⟩ b p u
      rw [← e]
      refine ⟨(pow_pos p _).trans_le b, u, fun y => (F.cst _).trans ?_, F.chr fun j => Pi.single t (μ j), fun k => (degreeOf_truncatedPoly_le (fun _ => le_rfl) _ k).trans
        (Nat.add_le_add_left (dP j) _), fun a l => ?_⟩
      · rw [show jm _ _ = _ from jetHom_C _ _, kronecker_smul, kronecker_smul, one_kronecker_one, one_kronecker_one]
      rw [Matrix.map_mul]
      exact reading_mul_characterJet F (h (a ∘ .inl) fun k => l _).1 _
    near := ⟨3, fun ε e => by
      obtain ⟨η, r₁, η0, r0, r1, h⟩ := exists_good_off_small_set hz e
      obtain ⟨r, r0, r₂, r₃⟩ : ∃ r, 0 < r ∧ r ≤ r₁ ∧ r < r₀ := ⟨min r₁ (r₀ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (half_lt_self p₀)⟩
      filter_upwards [hq, h, x.num, x.le (i := 1) hμ, τ.eventually_ge_atTop (C + η), analytic_size_le_cost (v := v) (o := o') n₂ x.ok.1 (x.num.mono fun j a =>
        a.1 ▸ (Nat.le_div_iff_mul_le (pow_pos a.2.2.2.2.1 _)).2 a.2.2.2.2.2.2.1) 0 r] with j ⟨F, ε', e', e₁, h⟩ ⟨E, k, G⟩ ⟨_, _, u, _, p, _⟩ b₁ t₁ t₂
      rw [← e']
      obtain ⟨i₁, i₂, i₃, i₄⟩ := chr_id (E := fun b : B j => b.2 ∈ E) (D := D j) (q := (q j).2) (w := fun b => bi (px b.2) (w j (ε' b) b.2)) (f := fun k b => bi (px b.2) (f k))
        (fun b y => by
          have G₀ := G _ y _ (mem_closedBall_self (r0.le.trans r₂))
          have aw : AnalyticAt ℂ (w j (ε' b) b.2) (0, px b.2) := analyticAt_const.fun_mul ((analyticAt_const.fun_mul G₀.Y.1).fun_pow _)
          refine ⟨bi_unit aw (mul_ne_zero (Nat.cast_ne_zero.2 card_ne_zero) (pow_ne_zero _ (mul_ne_zero (norm_pos_iff.1 (one_pos.trans_eq (e₁ b).symm)) G₀.Y.2.1))),
            fun k => bi_unit (G₀.fn k).1 (G₀.fn k).2.1, fun a l => ?_⟩
          rw [(h a l).2 b (s0 ▸ G₀.psi.2.1), bi_mul aw (Finset.analyticAt_fun_prod _ fun k _ => (G₀.fn k).1.fun_pow _), bi_prod fun k => (G₀.fn k).1]) rfl rfl rfl
      refine ⟨_, i₁, i₂, i₃, i₄, chr_rk F k, (chr_up F (fun y a p l => G y a p (closedBall_subset_closedBall r₂ l)) r0 (r₂.trans r1) r₃ (M := x.t.m j)
        (fun _ => le_rfl) (aP j) (bP j)).mono (mul_nonneg e.le (Nat.cast_nonneg _)) ?_⟩
      have h₁ : x.r j ≤ (D j / c.τ j ^ 2 + 1 : ℕ) := by
        rw [u, div_le_iff₀ (by positivity)]; exact_mod_cast (Nat.lt_mul_div_succ _ (pow_pos p 2)).le.trans_eq (mul_comm _ _)
      have h₂ := mul_le_mul_of_nonneg_left t₁ (Nat.cast_nonneg (α := ℝ) (μ j))
      linarith⟩ }⟩

end TranscendenceDegreeOne.E
