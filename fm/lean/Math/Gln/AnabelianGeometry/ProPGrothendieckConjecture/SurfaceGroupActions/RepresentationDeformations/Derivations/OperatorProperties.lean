import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.AnalyticFunctionAlgebra

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem k0_closed : IsClosed (Set.range (algebraMap ℚ_[p] ℂ_[p])) := by
  have i : Isometry (algebraMap ℚ_[p] ℂ_[p]) := AddMonoidHomClass.isometry_of_norm _ fun x => norm_algebraMap' ℂ_[p] x
  exact i.antilipschitz.isClosed_range i.uniformContinuous

theorem k0_mem_r {z : ℂ_[p]} : z ∈ Set.range (algebraMap ℚ_[p] ℂ_[p]) ↔ z ∈ (algebraMap ℚ_[p] ℂ_[p]).fieldRange := by
  rw [RingHom.mem_fieldRange]; rfl

structure IsOperatorDerivation (T : X.F → X.F) : Prop where
  op : EvOp T
  one : ∀ f, IsAnalyticFunction₂ f → T f 1 = 0
  lc : ∀ f, IsAnalyticFunction₂ f → IsLocallyConstant f → T f = 0
  rat : ∀ f, IsAnalyticFunction₂ f → (∀ q, f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) → ∀ q, T f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])

theorem k0_zero {T : X.F → X.F} (h : EvOp T) : T 0 = 0 := by
  simpa using h.smul 0 0 (evS X).zero_mem

theorem isOperatorDerivation_logOperator (an : LogarithmConvergenceBounds) (e : X.E) : IsOperatorDerivation (ActionLogarithm e : X.F → X.F) where
  op := evOp_logarithm an e
  one f _ := Tendsto.limUnder_eq (tendsto_const_nhds.congr fun k => by simp)
  lc f a c := by
    funext q
    have t := tendsto_action_pow_prime_pow an e a q
    have o : IsOpen ((Set.range f \ {f q})ᶜ) := ((c.range_finite.subset Set.sdiff_subset).isClosed).isOpen_compl
    have ev : ∀ᶠ k in atTop, f (X.κ (e ^ p ^ k) q) = f q := by
      filter_upwards [t (o.mem_nhds (by simp))] with k hk
      by_contra ne
      exact hk ⟨⟨_, rfl⟩, ne⟩
    show ActionLogarithm e f q = 0
    exact Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by filter_upwards [ev] with k hk; rw [hk, sub_self, mul_zero]))
  rat f a r q := k0_closed.mem_of_tendsto (ev_lim an e a q) (Eventually.of_forall fun k => by
    obtain ⟨a1, h1⟩ := r (X.κ (e ^ p ^ k) q)
    obtain ⟨b1, h2⟩ := r q
    exact ⟨((p : ℚ_[p]) ^ k)⁻¹ * (a1 - b1), by rw [← h1, ← h2]; simp⟩)

theorem IsOperatorDerivation.br {T U : X.F → X.F} (a : IsOperatorDerivation T) (b : IsOperatorDerivation U) : IsOperatorDerivation fun f => U (T f) - T (U f) where
  op := a.op.br b.op
  one f h := by simp [b.one _ (a.op.mem h), a.one _ (b.op.mem h)]
  lc f h c := by simp [a.lc f h c, b.lc f h c, k0_zero a.op, k0_zero b.op]
  rat f h r q := by
    obtain ⟨x, hx⟩ := b.rat _ (a.op.mem h) (a.rat f h r) q
    obtain ⟨y, hy⟩ := a.rat _ (b.op.mem h) (b.rat f h r) q
    exact ⟨x - y, by simp [hx, hy]⟩

theorem k0_sum {ι : Type} {T : ι → X.F → X.F} (h : ∀ i, IsOperatorDerivation (T i)) (x : ι →₀ ℚ_[p]) : IsOperatorDerivation fun f => x.sum fun u c => c • T u f where
  op := ev_sum (fun i => (h i).op) x
  one f a := by simp [Finsupp.sum, Finset.sum_apply, (h _).one f a]
  lc f a c := by funext q; simp [Finsupp.sum, Finset.sum_apply, (h _).lc f a c]
  rat f a r q := by
    rw [Finsupp.sum, Finset.sum_apply]
    refine k0_mem_r.2 (Subfield.sum_mem _ fun u _ => ?_)
    rw [Pi.smul_apply, Algebra.smul_def]
    exact Subfield.mul_mem _ (RingHom.mem_fieldRange_self _ _) (k0_mem_r.1 ((h u).rat f a r q))

theorem k0_wd (an : LogarithmConvergenceBounds) (u : FreeMagma X.E) : IsOperatorDerivation (wd u) := by
  induction u with
  | ih1 e => exact isOperatorDerivation_logOperator an e
  | ih2 u v a b => exact a.br b

theorem k0_go {T : X.F → X.F} (h : IsOperatorDerivation T) : IsBoundedBiderivation₂ T := by
  refine ⟨h.op.bd, fun f g a b => ⟨h.op.add f a g b, h.op.mul a b (k0_ac_mul a b)⟩,
    fun f a => ⟨fun c => h.op.smul c f a, h.one f a, h.lc f a, h.rat f a⟩, fun O c f o hf => h.op.pl O c f o hf, ?_⟩
  intro κ s u v f a b d x y
  have := h.op.co (κ := s) (u := fun k => u k) (v := fun k => v k) (fun k => b k k.2) a
    (fun x y => by rw [d x y, ← Finset.sum_coe_sort s]) x y
  rwa [Finset.sum_coe_sort s (fun k => T (u k) x * v k y + u k x * T (v k) y)] at this

theorem k0_go_wd (an : LogarithmConvergenceBounds) (u : FreeMagma X.E) : IsBoundedBiderivation₂ (wd u) := k0_go (k0_wd an u)
theorem k0_go_ev (an : LogarithmConvergenceBounds) (w : GeometricWordSpace X) : IsBoundedBiderivation₂ (ev w) := k0_go (k0_sum (fun u : {w : FreeMagma X.E // HasGeometricBracket w} => k0_wd an u.1) w)
theorem isBoundedBiderivation_of_finsupp (an : LogarithmConvergenceBounds) (e : X.E →₀ ℚ_[p]) : IsBoundedBiderivation₂ (eu e) := k0_go (k0_sum (fun u => isOperatorDerivation_logOperator an u) e)

end ProPGrothendieck.SurfaceGroupOuterActions.A
