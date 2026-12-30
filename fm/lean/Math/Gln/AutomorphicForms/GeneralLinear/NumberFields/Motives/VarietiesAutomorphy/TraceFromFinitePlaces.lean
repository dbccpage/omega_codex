import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.ThickGraph
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.GraphPoints
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.TraceEstimate

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent GaussianVarieties GaussianVarieties.Fibre GaussianVarieties.Contract GaussianVarieties.Weil GaussianVarieties.Weil.Super GaussianVarieties.Fibre.Generic
open GaussianVarieties.Jets (rlen)

variable {A F R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] [FaithfulSMul A Qbar] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R]
  {P : Factor} {m : ℕ} [OpField F] [Algebra Qbar F] [IsHard (lin F)] [AlgClosed F] {γ : Germs F R} [γ.HasModels] [NeZero m] {X : Variety A} [e : Embedded X (P.power m)] [Jets.Base X]

variable (γ) in
structure IsFiniteB (v : Place A) (p j : ℕ) [Fact p.Prime] (s W : Set Qbar) : Prop where
  pos : j ≠ 0
  q : v.q = p ^ j
  scale : Tendsto v.N v.filter (γ.filter.map γ.n)
  field : ∃ _ : Algebra A (ZMod p), IsResidue (ZMod p) (p : A)
  out : ∃ (Λ : Type) (_ : Ring Λ) (_ : BigLength Λ) (Q : v.Value Λ), Q.op v.π = 0 ∧ moduleLength Λ Q = 1 ∧
    ∀ h > (0 : ℝ), Null Q (p ^ ⌈h * v.N ·⌉₊) ∧ (∀ x ∈ s, IsIntegral ℤ x → Null Q ((v.conj x ^ p ^ j - x) ^ ⌈h * v.N ·⌉₊)) ∧ ∀ x ∈ W, Null Q (x ^ ⌈h * v.N ·⌉₊)

open CategoryTheory CartesianMonoidalCategory in
set_option maxHeartbeats 600000 in
theorem trace_of_finiteB {M : Matrix P.Var P.Var Qbar} {f₁ : obj P ⟶ obj P} (sM : Stable P M) (lM : IsLin (obj P).e M f₁.map) {d₀ : ℤ} (ne₀ : d₀ ≠ 0)
    (int₀ : ∀ a b, IsIntegral ℤ (d₀ • M a b)) (C : Variety A) [Embedded C (curve.blocks false)] [Jets.Base C] (g : Good (X.prod X) γ Sum.isLeft curve) (const) (c : Equiv.Perm (Fin m) → ℝ)
    (gen : General A ((P.power m).prod (P.power m))) (spans : Spans g const) [Transfer.Rational A] (top : ↑g.filter ≤ (atTop : Filter ℕ))
    {p j : ℕ → ℕ} [∀ t, Fact (p t).Prime] (large : Tendsto p g.filter atTop) {B : ℕ → Matrix P.Var P.Var ℤ} (st : ∀ t, Stable P ((B t).map (Int.cast : ℤ → ZMod (p t))))
    (finite : ∀ s : Set Qbar, s.Finite → ∀ᶠ t in g.filter, IsFiniteB γ (g.v t) (p t) (j t) s {x | ∃ a b, d₀ • M a b - d₀ * B t a b = x})
    {β : ℕ → ℝ} (h : ∀ ℓ : Dual ℂ ((super γ).A (square P m)),
      (fun t => ℓ (immanant (H.kernel ((symmetry (g.symmetry t) (const t)).onH (X := obj P)).toLinearMap).even (c ·⁻¹) (snd .. ≫ proj P ·) (fst .. ≫ proj P ·))) =O[g.filter] β) :
    (fun t => ∑ σ, c σ * ((twistedB (AlgebraicClosure (ZMod (p t))) P (p t ^ j t) (B t) σ).ncard -
      (Young.cyc (fun n => H.str (((H.pull f₁).toLinearMap * ((symmetry (g.symmetry t) (const t)).onH (X := obj P)).toLinearMap) ^ n)) σ).re)) =o[g.filter] β := .of_bound fun ε pos => by
  have := Fact.mk top
  obtain ⟨fm, pw, lm⟩ := exists_isPow sM lM m
  obtain ⟨δ, hδ, main⟩ := exists_traceB C g const c gen spans pw h pos
  obtain ⟨o, wide⟩ := exists_wide X
  obtain ⟨a, roomy, lo⟩ := ((eventually_roomy (X.prod X)).and (eventually_ge_atTop o)).exists
  obtain ⟨a', ⟨b, lb, T, hT, main⟩, la⟩ := (main.and (eventually_gt_atTop (2 * a + 2 * (m * P.d) + 2))).exists
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show a ≤ b by omega)
  let z (w : T × Fin m × P.Var) := w.1.1.1.eval ((((P.power m).embedded Qbar).system w.2.1).val w.2.2)
  let z' (w : T × Fin m × P.Var) := (w.1.1.1.map fm.map).eval ((((P.power m).embedded Qbar).system w.2.1).val w.2.2)
  have hz (v k a) : z' (v, k, a) = ∑ b, M a b * z (v, k, b) := (congrArg v.1.1.eval (lm.val k a)).trans (by simp only [map_sum, map_smul]; rfl)
  have : Algebra.IsAlgebraic ℤ Qbar := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic x)⟩
  classical
  obtain ⟨d, ne, int⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (univ.image z)
  replace int (w) := int _ (mem_image_of_mem z (mem_univ w))
  choose k hk using fun w : T × Fin m => exists_notMem (((P.power m).embedded Qbar).system w.2) (w.1.1.1.map fm.map).pt
  have hx' (v k a) : (d₀ * d) • z' (v, k, a) = ∑ b, d₀ • M a b * d • z (v, k, b) := by simp only [hz, smul_sum, smul_mul_smul_comm]
  filter_upwards [main, finite _ (Set.finite_range (d • z ·)), large.eventually <| eventually_all.2 fun w : T × Fin m => eventually_coprime (A := A) (x := (d₀ * d) • z' (w.1, w.2, k w))
    (smul_ne_zero (mul_ne_zero ne₀ ne) (mt ((w.1.1.1.map fm.map).mem_pt (System.mem ..)).2 (hk w)))] with t main ⟨nj, q, scale, ⟨_, res⟩, Λ, _, _, Q, kill, one, null⟩ unit
  have sc : (g.v t).scale (S := (P.power m).prod (P.power m)) Sum.isLeft = Sum.elim (fun _ => p t ^ j t) 1 := funext fun | .inl _ => q | .inr _ => rfl
  have hu : (g.L t).u = ((g.v t).N · • Sum.elim (fun _ => p t ^ j t) 1) := funext₂ fun n k => by rw [(g.isUnitLayout_at_each_place t).u, sc, mul_comm]; cases k <;> rfl
  have scalar (x : A) : Q.scalar (algebraMap A _ x) = (action Q .one).op fun _ => x • 1 := congrArg Q.op (((g.v t).mat_const x).symm.trans (congrArg ((g.v t).mat .one) (by ext; simp)))
  let Y := (P.power m).var (ZMod (p t))
  obtain ⟨bad, count, tight⟩ := exists_tightB X Y hu (g.v t).tendsto_N (st t) res fun h l => Null.kills scalar (by simpa using (null h l).1) _
  simp only [mul_sub, sum_sub_distrib]
  refine le_of_forall_pos_le_add fun η pos => ?_
  obtain ⟨D, r, hD, hr, main⟩ := main η pos
  generalize ∑ σ, c σ * (Young.cyc _ σ : ℂ).re = tr at main ⊢
  suffices ∀ x ∉ bad, x < δ → 0 < x ∧ (∀ v ∈ T, ∑ i, v.2 i < x) →
      |(x / δ) ^ (m * P.d) * ∑ σ, c σ * (twistedB (AlgebraicClosure (ZMod (p t))) P (p t ^ j t) (B t) σ).ncard - tr| ≤ ε * |β t| + η by
    refine le_of_tendsto_of_frequently (x := 𝓝 δ) ((((continuous_id.div_const δ).pow (m * P.d)).mul_const
      (∑ σ, c σ * (twistedB (AlgebraicClosure (ZMod (p t))) P (p t ^ j t) (B t) σ).ncard) |>.sub (continuous_const (y := tr))).abs.tendsto' _ _ (by simp [hδ.1.ne'])) <| frequently_iff.2 fun {U} near => ?_
    obtain ⟨l, lt, sub⟩ := exists_Ioc_subset_of_mem_nhds (inter_mem near ((eventually_gt_nhds hδ.1).and (T.eventually_all.2 fun v k => eventually_gt_nhds (hT v k).2))) (exists_lt δ)
    obtain ⟨x, good, k⟩ := (count.dense_compl ℝ).exists_between lt
    exact ⟨x, (sub ⟨k.1, k.2.le⟩).1, this x good k.2 (sub ⟨k.1, k.2.le⟩).2⟩
  rintro x good lt ⟨px, marks⟩
  have hx : x ∈ Set.Ioc 0 1 := ⟨px, lt.le.trans hδ.2⟩
  obtain ⟨dim, tight⟩ := tight x ⟨hx, good⟩
  have graded := graded_times (g.L t) Q (fun i => graphB e (p t ^ j t) (B t) ^ ⌈x * (g.v t).N i⌉₊) one kill
  convert main Q _ kill one ⟨graded, fun _ _ k a t => Fibre.mem_top _ Q (Action.span_mono _ (fun _ => inf_le_left) (k a t))⟩ fun n l => ⟨?_, fun s mem => ?_, ?_⟩ using 3
  · have val (w hw σ y hy) := jets_graphB X Y hu (g.v t).tendsto_N (st t) res one nj scale (tight (b + a) (by omega)) hx (by omega) (g.v t).pos roomy wide lo gen
      (fun d l => le_trans (by omega) (hD.letters w hw d l)) (lt_of_lt_of_le (by omega) (hD.long w hw)) σ (hr.mem y hy)
    simp only [map_sum, map_smul, sc, Ord.jets_graph, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_congr rfl fun w hw => sum_congr rfl fun y hy => by rw [val w hw σ y hy]]
    simp only [smul_eq_mul, ← mul_sum, ← mul_assoc (r _), ← sum_mul, ← mul_div_assoc (r _), ← sum_div]
    rw [show ∑ i ∈ D.support, D i = _ from hD.sum, show ∑ i ∈ r.support, r i * i ^ (m * P.d) = _ from hr.sum, q]
    have := hδ.1; have := NeZero.pos (p t)
    simp only [div_pow]; push_cast; field_simp
  · exact (degreeDefect_times_nonpos one res (fun c _ => tight c (by omega)) <| (eventually_good_graph_pow X Y hu (g.v t).tendsto_N (B := B t) (d := n) (by omega) 0).mono fun i h => by
      simpa only [Embedded.unit_nought, sub_zero] using h.2 x hx.2).antisymm (graded.degreeDefect_nonneg _)
  · refine Local.Value.mem_sol.2 ⟨fun a => Fibre.mem_top _ Q (Action.span_mono _ (fun _ => inf_le_left) (mem a trivial)), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    let O := Algebra.adjoin A (.range (Sum.elim (Sum.elim (d • z ·) ((g.v t).conj <| d • z ·)) fun w : _ × _ => d₀ • M w.1 w.2))
    have mx (k a) : d • z (⟨v, hv⟩, k, a) ∈ O := Algebra.subset_adjoin ⟨.inl (.inl _), rfl⟩
    have mM (a b) : d₀ • M a b ∈ O := Algebra.subset_adjoin ⟨.inr (a, b), rfl⟩
    have mx' (k a) : (d₀ * d) • z' (⟨v, hv⟩, k, a) ∈ O := hx' .. ▸ sum_mem fun b _ => mul_mem (mM a b) (mx k b)
    have := times_le_markB scalar X (σ := (g.v t).conj) hu (funext fun k => ((g.isUnitLayout_at_each_place t).conj k).trans (by cases k <;> rfl)) (g.v t).tendsto_N (R := O)
      (fg_adjoin_of_finite (Set.finite_range _) (Set.forall_mem_range.2 (Sum.rec (Sum.rec (int · |>.tower_top) fun w => ((int w).map (g.v t).conj.toRingHom.toIntAlgHom).tower_top)
        fun w => (int₀ w.1 w.2).tower_top)))
      (fun k a => ⟨_, mx k a⟩) (fun k a => ⟨_, Algebra.subset_adjoin ⟨.inl (.inr (⟨v, hv⟩, k, a)), rfl⟩⟩) (fun k a => ⟨_, mx' k a⟩) (fun _ _ => rfl)
      (B t) (fun a b => ⟨_, mM a b⟩) d₀ (fun k a => Subtype.ext ((hx' ..).trans (map_sum O.val (fun b => ⟨_, mM a b⟩ * ⟨_, mx k b⟩) _).symm))
      (fun k => ⟨_, unit (⟨v, hv⟩, k) Fact.out O _⟩) (fun h l => ⟨(null h l).1, fun _ _ => (null h l).2.1 _ ⟨_, rfl⟩ (int _), fun a b => (null h l).2.2 _ ⟨a, b, rfl⟩⟩) (hT v hv).1 (marks v hv)
      (fun k => {f | MvPolynomial.eval (k.elim (fun k a => z (⟨v, hv⟩, k, a)) fun k a => z' (⟨v, hv⟩, k, a)) f = 0}) (fun k _ _ => by cases k <;> simp <;> ring) n mem
    convert! Submodule.mem_comap.1 this using 2
    · have l (i a) : (Embedded.system (X := ((P.power m).var Qbar).prod ((P.power m).var Qbar)) Embedded.prod i).val a = _ := MvPolynomial.aeval_X ..
      funext k; cases k <;> simp only [Jets.coordsMark, comp_def, l] <;> simp [z, z', Coords.map] <;> congr! 6 <;> erw [Algebra.TensorProduct.productMap_apply_tmul] <;> simp <;> rfl
    · ext; simp [Local.Value.form]
  · rw [(tight n (by omega)).rlen one res]
    exact (exists_le_rlenB X Y hu (g.v t).tendsto_N (st t) res one nj scale (tight n (by omega)) lt.le hδ.2 wide (by omega)).imp fun _ => id

end GeneralLinearForms.Link.VarietiesAutomorphy
