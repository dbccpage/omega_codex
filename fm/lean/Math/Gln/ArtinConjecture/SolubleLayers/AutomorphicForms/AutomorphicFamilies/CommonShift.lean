import Gln.ArtinConjecture.GaloisFields.Parts.Part07
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ContourShift.MeasureShift
noncomputable section
namespace ArtinSoluble.X.Fr
open Complex NumberField Filter Topology ArtinGalois.AW ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz ArtinGalois.FieldTowers
open DworkFamily.St (Fld)
open ArtinGalois.PW (worldOfWeightMass base)
open scoped Classical
namespace CommonShift

theorem th_eq (c : Consts) : th c.R = 20 * c.y := by unfold Consts.y Consts.ϑ th; ring
theorem th_le {c : Consts} {r} (h : r ≤ c.R) : 20 * c.y ≤ 1 / ((r : ℝ) ^ 2 + 1) := by rw [← th_eq, th]; gcongr

section
variable {B : Base} {W : TowerWithFamilies B} {c : Consts}

theorem pairSeries_eventuallyEq_div {π π' g} (h : IsEntireRankinSelbergExtension W π π' g) (o : 1 ≤ B.rank π) (a : B.rank π ≤ c.R) (b : B.rank π' ≤ c.R) {z : ℂ} (hz : -(2 * c.y) ≤ z.re) :
    ArtinGalois.PW.DDc B W.S π π' =ᶠ[𝓝 z] fun z => g z / if π = π' then z + 1 else 1 := by
  have l : -1 ≤ -2 / ((max (B.rank π) (B.rank π') : ℝ) ^ 2 + 1) := by
    have : (1 : ℝ) ≤ (max (B.rank π) (B.rank π') : ℝ) := by simp [o]
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have u : -2 / ((max (B.rank π) (B.rank π') : ℝ) ^ 2 + 1) < z.re := by
    rw [div_eq_mul_one_div, ← Nat.cast_max]; linarith [th_le (max_le a b), (y_le c).1]
  unfold ArtinGalois.PW.DDc
  generalize -2 / ((max (B.rank π) (B.rank π') : ℝ) ^ 2 + 1) = x at l u ⊢
  have op (x : ℝ) : IsOpen {z : ℂ | x < z.re} := isOpen_lt continuous_const continuous_re
  have an : AnalyticOnNhd ℂ (fun z => g z / if π = π' then z + 1 else 1) {z | x < z.re} := fun z (k : x < _) =>
    (h.1.analyticAt z).div (by split_ifs <;> fun_prop) (ne_zero_of_re_pos (by split_ifs <;> simp; linarith))
  have e (z : ℂ) (k : 0 < z.re) : (g z / if π = π' then z + 1 else 1) = (if π = π' then z / (z + 1) else 1) *
      Places.D (Places.sh (Places.off W.S (B.dat π)) z) (Places.st (Places.off W.S (B.dat π'))) := by
    rw [h.2 z k]; unfold TowerWithFamilies.dat; split_ifs <;> ring
  filter_upwards [(op x).mem_nhds u] with z k
  rw [dif_pos ⟨_, an, e⟩]
  generalize_proofs ex
  exact ex.choose_spec.1.eqOn_of_preconnected_of_eventuallyEq an (convex_halfSpace_re_gt x).isPreconnected (z₀ := ⟨|x| + 1, 0⟩)
    ((le_abs_self x).trans_lt (lt_add_one _)) (eventually_of_mem ((op 0).mem_nhds (by change 0 < |x| + 1; positivity))
      fun z k => (ex.choose_spec.2 z k).trans (e z k).symm) k

theorem test_of {i f r} (st : ∀ π, B.rank (B.star π) = B.rank π) (h : ∀ m (π ρ : Fin m → B.Form), ∑ a, B.rank (π a) ≤ c.R → ∑ a, B.rank (ρ a) ≤ 2 * c.R →
    ∃ g, IsMean W (th c.R) i f π ρ g ∧ ∀ z, Reg (th c.R) 0 z → ‖g z‖ ≤ r) : Test W c i (fun cf => W.placewiseMean i f (W.J cf)) r := by
  intro m π rk s hs
  obtain ⟨g, h, b⟩ := h m π (fun a => B.star (π a)) rk (by simp only [st]; omega)
  have n : ∀ᶠ z in 𝓝 (s, -s), Reg (th c.R) 0 z := by
    refine .and (eventually_all.2 fun a => ?_) (eventually_all.2 fun a => ?_) <;> refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_ <;>
      simp [th_eq, abs_of_pos (hs a).1] <;> linarith [hs a]
  have d : DifferentiableAt ℂ (fun s : Fin m → ℂ => (s, -s)) s := by fun_prop
  have e : (fun s : Fin m → ℂ => W.placewiseMean i f (W.J (.ofFn fun a => (π a, s a)))) =ᶠ[𝓝 s] fun s => g (s, -s) :=
    (d.continuousAt.eventually n).mono fun s k => by simp [h.2 _ k, TowerWithFamilies.J, List.sum_ofFn, TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp]
  exact ⟨((h.1.differentiableAt (n.mono fun _ h => ⟨0, le_rfl, h⟩)).comp s d).congr_of_eventuallyEq e, (congrArg _ e.self_of_nhds).trans_le (b _ n.self_of_nhds)⟩

theorem good_as {V : TowerWithFamilies B} {c' m C} (A : W.A4 c') (ex : ∀ e π, ∃ g, IsAs V e π g) (bd : AsaiGrowthBound V c.R C) (e) {π : Q W c m → B.Form}
    (a : ∀ q, W.Pool c q.i (π q)) {F} (h : Good F) (re : ∀ q : Q W c m, |(F q q.s).re| = q.x) : Good fun q s => AsC V e (π q) (F q s) / F q s := by
  obtain ⟨K, bd⟩ := bd 1 one_pos
  have r (q : Q W c m) := abs_le.1 ((re q).trans_le q.hi)
  have y := y_le c
  have two (z : ℂ) : (z * 2).re = z.re * 2 := by simp
  refine .div ⟨fun q => .comp (g := AsC V e (π q)) _ ?_ (h.1 q), ?_⟩ h fun q => (re q).ge
  · rw [AsC, dif_pos (ex _ _)]
    exact ((ex _ _).choose_spec.1 _ (show _ / _ < (F q q.s).re by rw [neg_div]; linarith [th_le (a q).1, r q])).differentiableAt
  have k (q) := bd e _ (a q).1 (F q q.s * 2) (by rw [two, neg_div]; linarith [th_le (le_refl c.R), r q]) (by rw [two]; linarith [r q])
  simp only [mul_div_cancel_right₀ _ (two_ne_zero' ℂ)] at k
  have z := h.2.mul (.const 2)
  refine .le (((Poly.const K).mul (z.add (.const 1)).norm).mul (((poly_cond A a).mul ((Poly.const 1).add z.norm)).rpow'
    (fun q => one_le_mul_of_one_le_of_one_le (A.rank _).2 (by simp)) (|C| * 1 + 1) fun q => ?_)) k
  gcongr
  exacts [le_abs_self C, max_le (by rw [two]; linarith [r q]) zero_le_one]
end

variable {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L] {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS}
  {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {c c' : Consts} (H : Hyp) (bf : BaseField k)
include H bf

theorem holomorphic_poly_bounded_world {D} : IsHolomorphicPolyBounded (worldOfWeightMass T Tw n gc D) c := by
  obtain ⟨C, h⟩ := H.1.l1 k k' L K hS T gc bf c.R
  obtain ⟨K, h⟩ := h Tw n 1 le_rfl
  refine ⟨2 * K, C * 1, fun π π' a b z hz => ?_⟩
  obtain ⟨g, hg, bd⟩ := h π π' a b
  have y := y_le c
  rw [abs_le] at hz
  have e : (worldOfWeightMass T Tw n gc D).DD π π' =ᶠ[𝓝 z] _ := pairSeries_eventuallyEq_div hg π.out.1.pos a b hz.1
  have l : 1 / 2 ≤ ‖if π = π' then z + 1 else 1‖ := le_trans (by split_ifs <;> norm_num; linarith) (re_le_norm _)
  refine ⟨e.differentiableAt_iff.2 ((hg.1 z).div (by split_ifs <;> fun_prop) (norm_pos_iff.1 (one_half_pos.trans_le l))), ?_⟩
  grw [e.self_of_nhds, norm_div, ← l]
  linarith [bd z (by linarith) (by linarith)]

theorem polyBounded_omega {D} (A : (worldOfWeightMass T Tw n gc D).A4 c') (le : c.R ≤ c'.R) (N : Tw.N = 2 * n + 1) (lt : c.R < Tw.N) (m a) :
    Good fun (q : Q (worldOfWeightMass T Tw n gc D) c m) s => om T Tw n gc q.i (q.π a) (s a) := by
  obtain ⟨C, bd⟩ := (H.2 c.R c.R le_rfl k k' L K hS T gc bf).1
  have ex (e π) := (H.1.as k k' L K hS T gc bf Tw n e π).1
  obtain ⟨κ, -, w⟩ := H.1.wt k k' L K hS T gc bf c.R
  obtain ⟨K₁, w⟩ := (w Tw n N lt).1
  obtain ⟨_, _, _, ga⟩ := (H.1.epsG k k' L K hS T gc bf c.R Tw lt 0).2
  have g : Good fun (q : Q (worldOfWeightMass T Tw n gc D) c m) s => eps Tw q.i (q.π a) (s a) * gam Tw (q.π a) (s a) := by
    refine ⟨fun q => ?_, (Poly.const (|K₁| * 1)).le fun q => (w q.i _ _ (q.pool a).1 (by simp [q.pos.le]) (by rw [q.re, th_eq]; linarith only [q.pos, q.hi])).trans ?_⟩
    · obtain ⟨_, -, h⟩ := (H.1.functionalEquation₃ k k' L K hS T gc bf Tw n _ N ((q.pool a).1.trans_lt lt)).2 0
      exact (((h q.i).1 _).mul ((ga _ (q.pool a).1).1.differentiableAt ((isOpen_lt continuous_re continuous_const).mem_nhds
        (show (q.s a).re < th c.R by rw [q.re, th_eq]; linarith only [q.pos, q.hi])))).comp q.s ((Good.coord a).1 q)
    · have o (x : ℝ) : 1 ≤ max (Sized.T q ^ (base T).rank (q.π a)) x := le_max_of_le_left (one_le_pow₀ (Sized.one q))
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_one_of_one_le_of_nonpos (o _) (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) (by simp [q.pos.le]))))
        (Real.rpow_nonneg (zero_le_one.trans (o _)) _) (abs_nonneg _)
  have r := (good_inv A le (holomorphic_poly_bounded_world H bf) (·.pool a) (·.pool a) (.const 0) fun _ => rfl).1.2
  exact ((g.mul (good_as A ex (bd Tw n) 1 (fun q => pool_star A (q.pool a)) (Good.coord a).neg fun q => by simp [q.pos.le])).mul
    (good_as A ex (bd Tw n) (-1) (·.pool a) (.coord a) fun q => by simp [q.pos.le])).mul
    (.of (f := fun q => ((W0 T Tw n gc).Res (q.π a) : ℂ)⁻¹) (r.norm.le fun q => by rw [norm_inv, norm_inv, norm_real, TowerWithFamilies.Res, norm_norm]; rfl))
end CommonShift

open CommonShift in
theorem PShift_holds : ArtinGalois.AutomorphicHeckeAnalysis.Fz.PShift := by
  intro H k k' L K _ _ _ _ hS T bf A _ C₁ C1
  obtain no | ⟨⟨gc₀⟩⟩ := isEmpty_or_nonempty ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants
  · exact ⟨0, fun _ _ _ _ _ gc => no.elim gc⟩
  obtain ⟨n₀, l6⟩ := H.1.l6 k k' L K hS T gc₀ bf (2 * A + 1)
  refine ⟨n₀ + A + 1, fun n hn Tw N m gc C => ?_⟩
  obtain ⟨O, l6⟩ := l6 n (by omega)
  obtain ⟨K₁, l6⟩ := l6 Tw N 0
  obtain ⟨A₀, a4⟩ := H.1.a4 k k' L K hS T bf
  obtain ⟨C', -, a4⟩ := a4 (A₀ + A) (by omega)
  have a4 := a4 C₁ Tw n gc (Dom T Tw n gc m)
  have le : Consts.R ⟨A, C₁, C⟩ ≤ Consts.R ⟨A₀ + A, C₁, C'⟩ := by simp [Consts.R]
  let W := worldOfWeightMass T Tw n gc (Dom T Tw n gc m)
  obtain ⟨K₂, h⟩ := nu_le a4 le (holomorphic_poly_bounded_world H bf) (polyBounded_omega H bf a4 le N (by simp only [Consts.R]; omega)) C1 (W.N * (A * O - -A))
  refine ⟨max (K₂ * |K₁|) 1, 2, by positivity, fun i two f hf σ lo hi => ?_⟩
  have X : 1 ≤ W.X i := one_le_pow₀ (one_le_two.trans two)
  have f0 : 0 ≤ W.integralLpNorm 2 f := Real.rpow_nonneg (MeasureTheory.integral_nonneg fun _ => by positivity) _
  refine (h i two _ (|K₁| * W.X i ^ (-A : ℝ) * W.integralLpNorm 2 f) (by positivity) (test_of (f := f) (fun π => (a4.star π).2.1) fun j π ρ a b =>
    (l6 i _ (one_le_pow₀ X) f hf j j π ρ a b).imp fun g h => ⟨h.1, fun z r => (h.2 0 z le_rfl le_rfl r).trans ?_⟩) σ lo hi).trans ?_
  swap
  · rw [Real.rpow_natCast_mul (zero_le_two.trans two), zero_add]
    change _ * W.integralLpNorm 2 f ≤ W.X i ^ (A * O - -A) * _
    rw [Real.rpow_sub (by positivity), Real.rpow_natCast_mul (by positivity)]
    nth_grw 1 [le_abs_self K₁]
    apply le_of_eq; field_simp
  · change _ ≤ _ * W.X i ^ (-A : ℝ) * W.integralLpNorm 2 f
    simp only [← mul_assoc]; gcongr; exact le_max_left ..

end ArtinSoluble.X.Fr
