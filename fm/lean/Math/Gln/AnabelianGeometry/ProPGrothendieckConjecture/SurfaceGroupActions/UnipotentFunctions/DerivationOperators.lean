import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.AnalyticClosure

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (k0_closed k0_mem_r)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

structure IsAdmissibleDerivation (T : X.F → X.F) : Prop where
  op : EvOp T
  one : ∀ f, HasGeometricDecay f → T f 1 = 0
  lc : ∀ f, HasGeometricDecay f → IsLocallyConstant f → T f = 0
  rat : ∀ f, HasGeometricDecay f → (∀ q, f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) → ∀ q, T f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])

theorem k0_zero {T : X.F → X.F} (h : EvOp T) : T 0 = 0 := by
  simpa using h.smul 0 0 (evS X).zero_mem

theorem isAdmissibleDerivation_log_action (an : LogarithmConvergenceBounds₂) (e : X.E) : IsAdmissibleDerivation (ActionLogarithm₂ e : X.F → X.F) where
  op := evOp_log_action an e
  one f _ := Tendsto.limUnder_eq (tendsto_const_nhds.congr fun k => by simp)
  lc f a c := by
    funext q
    have t := tendsto_action_pow_prime_pow₂ an e a q
    have o : IsOpen ((Set.range f \ {f q})ᶜ) := ((c.range_finite.subset Set.sdiff_subset).isClosed).isOpen_compl
    have ev : ∀ᶠ k in atTop, f (X.κ (e ^ p ^ k) q) = f q := by
      filter_upwards [t (o.mem_nhds (by simp))] with k hk
      by_contra ne
      exact hk ⟨⟨_, rfl⟩, ne⟩
    show ActionLogarithm₂ e f q = 0
    exact Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by filter_upwards [ev] with k hk; rw [hk, sub_self, mul_zero]))
  rat f a r q := k0_closed.mem_of_tendsto (ev_lim an e a q) (Eventually.of_forall fun k => by
    obtain ⟨a1, h1⟩ := r (X.κ (e ^ p ^ k) q)
    obtain ⟨b1, h2⟩ := r q
    exact ⟨((p : ℚ_[p]) ^ k)⁻¹ * (a1 - b1), by rw [← h1, ← h2]; simp⟩)

theorem IsAdmissibleDerivation.br {T U : X.F → X.F} (a : IsAdmissibleDerivation T) (b : IsAdmissibleDerivation U) : IsAdmissibleDerivation fun f => U (T f) - T (U f) where
  op := a.op.br b.op
  one f h := by simp [b.one _ (a.op.mem h), a.one _ (b.op.mem h)]
  lc f h c := by simp [a.lc f h c, b.lc f h c, k0_zero a.op, k0_zero b.op]
  rat f h r q := by
    obtain ⟨x, hx⟩ := b.rat _ (a.op.mem h) (a.rat f h r) q
    obtain ⟨y, hy⟩ := a.rat _ (b.op.mem h) (b.rat f h r) q
    exact ⟨x - y, by simp [hx, hy]⟩

theorem k0_sum {ι : Type} {T : ι → X.F → X.F} (h : ∀ i, IsAdmissibleDerivation (T i)) (x : ι →₀ ℚ_[p]) : IsAdmissibleDerivation fun f => x.sum fun u c => c • T u f where
  op := ev_sum (fun i => (h i).op) x
  one f a := by simp [Finsupp.sum, Finset.sum_apply, (h _).one f a]
  lc f a c := by funext q; simp [Finsupp.sum, Finset.sum_apply, (h _).lc f a c]
  rat f a r q := by
    rw [Finsupp.sum, Finset.sum_apply]
    refine k0_mem_r.2 (Subfield.sum_mem _ fun u _ => ?_)
    rw [Pi.smul_apply, Algebra.smul_def]
    exact Subfield.mul_mem _ (RingHom.mem_fieldRange_self _ _) (k0_mem_r.1 ((h u).rat f a r q))

theorem k0_wd (an : LogarithmConvergenceBounds₂) (u : FreeMagma X.E) : IsAdmissibleDerivation (wd u) := by
  induction u with
  | ih1 e => exact isAdmissibleDerivation_log_action an e
  | ih2 u v a b => exact a.br b

theorem k0_go {T : X.F → X.F} (h : IsAdmissibleDerivation T) : IsBoundedBiderivation T := by
  refine ⟨h.op.bd, fun f g a b => ⟨h.op.add f a g b, h.op.mul a b (k0_ac_mul a b)⟩,
    fun f a => ⟨fun c => h.op.smul c f a, h.one f a, h.lc f a, h.rat f a⟩, fun O c f o hf => h.op.pl O c f o hf, ?_⟩
  intro κ s u v f a b d x y
  have := h.op.co (κ := s) (u := fun k => u k) (v := fun k => v k) (fun k => b k k.2) a
    (fun x y => by rw [d x y, ← Finset.sum_coe_sort s]) x y
  rwa [Finset.sum_coe_sort s (fun k => T (u k) x * v k y + u k x * T (v k) y)] at this

theorem k0_go_wd (an : LogarithmConvergenceBounds₂) (u : FreeMagma X.E) : IsBoundedBiderivation (wd u) := k0_go (k0_wd an u)
theorem k0_go_ev (an : LogarithmConvergenceBounds₂) (w : WordCombination X) : IsBoundedBiderivation (ev w) := k0_go (k0_sum (fun u : {w : FreeMagma X.E // HasTwoGeometricLetters w} => k0_wd an u.1) w)
theorem isBoundedBiderivation_of_finsupp₂ (an : LogarithmConvergenceBounds₂) (e : X.E →₀ ℚ_[p]) : IsBoundedBiderivation (eu e) := k0_go (k0_sum (fun u => isAdmissibleDerivation_log_action an u) e)

end ProPGrothendieck.SurfaceGroupOuterActions.K
