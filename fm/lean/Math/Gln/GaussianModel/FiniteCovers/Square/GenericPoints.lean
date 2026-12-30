import Gln.GaussianModel.FiniteCovers.Square.GoodPrimes

noncomputable section
namespace FiniteCoverTheory.Plane
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Graphs Lin.Sub Filter Topology MeasureTheory Set

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {φ ψ α : Z → ℝ} {J : L.Place → ℝ} {X Y : L.Sub Unit}

structure Generic (y : P.c.Point) : Prop where
  fine : y.Fine
  dom_K (w) {φ} : IsProfile φ → y.Dom (P.K w φ)
  apply_K (w) {φ} : IsProfile φ → y (P.K w φ) = P.van w (y.graph φ)
  dom_T (w x) : y.Dom (P.T w x)
  dom_mult (w p s) : y.Dom (P.mult w p s)
  coprime_ord (φ p) : Coprime (y.graph φ) (P.c.ord p)

theorem eventually_coprime (r : P.c.Regular J) : ∀ᶠ y : P.c.Point in P.c.generic, ∀ φ, Coprime (y.graph φ) J :=
  ((inferInstance : PurePlaces P.c).regular_near r).mono fun y h _ => h.mono fun v h =>
    (y.unit_nonneg v).eq_or_lt.imp (mul_eq_zero_of_left ·.symm _) fun p => h (GaussianFoundations.Curve.Point.pure_of_unit p).near

theorem eventually_generic : ∀ᶠ y in P.c.generic, P.Generic y := by
  have dom {X : ℝ → L.Sub Unit} (m : Monotone X) (c : ∀ x, P.Const (X x)) : ∀ᶠ y : P.c.Point in P.c.generic, ∀ x, y.Dom (X x) := by
    have i : Isometry fun Y : range X => rk Y.1 := .of_dist_eq <| by
      rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
      wlog l : b ≤ a
      · rw [dist_comm, this P m c b a (le_of_not_ge l), dist_comm]
      rw [Subtype.dist_eq, dist_comm (X a), dist_of_le (m l), Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (rk_mono (m l)))]
    have := i.isEmbedding.secondCountableTopology
    simpa using P.c.eventually_dom_separable (.of_subtype (range X)) (forall_mem_range.2 fun x => P.rat_of_const (c x))
  filter_upwards [GaussianFoundations.Curve.fine, eventually_countable_forall.2 fun w => (P.frame w).val_K,
    eventually_countable_forall.2 fun w => dom (P.T_mono w) (P.const_T w),
    eventually_countable_forall.2 fun i : ℕ × Nat.Primes => dom ((P.mult_anti i.1 i.2).comp fun _ _ => neg_le_neg) fun _ => P.const_mult ..,
    eventually_countable_forall.2 fun p => P.eventually_coprime (P.regular_prime p 1)] with y f k t m c
  exact ⟨f, fun w _ p => (k w _ p).1, fun w _ p => (k w _ p).2, t, fun w p s => by simpa using m (w, p) (-s), fun φ p => by simpa [prime] using c p φ⟩

variable {P} in
theorem Generic.regular {y} (g : P.Generic y) (p : IsProfile φ) : P.c.Regular (y.graph φ) := g.fine.regular p

variable {P} in
theorem Generic.integral {y} (g : P.Generic y) (p : IsProfile φ) : ∫ v, y.graph φ v = mass φ := g.fine.integral_graph p.2.1

theorem coprime_graph (y : P.c.Point) (d : ∀ z, φ z = 0 ∨ ψ z = 0) : Coprime (y.graph φ) (y.graph ψ) :=
  .of_forall fun v => (d (y.offset v)).imp (mul_eq_zero_of_right _) (mul_eq_zero_of_right _)

theorem eventually_excAt (x : P.Rat X) (y : P.Rat Y) : ∀ᶠ y : P.c.Point in P.c.generic, ∀ᵐ v, 0 < y.unit v → ∀ a, excessAtDepth X Y v a = exc X Y := by
  let A : Bool → L.Sub Unit := fun b => cond b X Y
  have m b : (Class.gen A).closure (A b) := subset_closure (Class.gen_self A b)
  filter_upwards [(inferInstance : PurePlaces P.c).exact_near (Class.gen_le.2 (Bool.forall_bool.2 ⟨P.c.reg_of_alg y, P.c.reg_of_alg x⟩))
    (Class.isCountable_gen A)] with z h
  refine .of_forall fun v p a => (excessAt_le_excess ..).antisymm (.trans ?_ (excess_val_le_excessAt ..))
  obtain ⟨φ, e⟩ := h v (GaussianFoundations.Curve.Point.pure_of_unit p).near
  rw [← e, ← e]; exact (φ.exc_apply_apply (m true) (m false)).ge

theorem eventually_excMod (x : P.Rat X) (y : P.Rat Y) :
    ∀ᶠ y : P.c.Point in P.c.generic, ∀ φ, IsProfile φ → excMod (y.graph φ) X Y = mass φ * exc X Y := by
  filter_upwards [P.eventually_excAt x y, P.eventually_generic] with z h g φ p
  rw [← g.integral p, ← integral_mul_const]
  refine integral_congr_ae (h.mono fun v h => ?_)
  obtain e | q := (z.unit_nonneg v).eq_or_lt
  · simp [GaussianFoundations.Curve.Point.graph, ← e]
  · exact Crossings.excTo_of_const (z.graph_nonneg p v) fun _ _ => h q _

theorem fits_adj (a : 0 ≤ α) (b : 0 ≤ φ) (c : 0 ≤ ψ) (h : ∀ z u, 0 < α z → 0 < φ u → α z + φ u / Z.exp z ≤ ψ (z * u)) :
    Fits P.c.square.box ψ α (Z.adj φ) := fun σ ϑ => by
  have e : (Z.exp σ)⁻¹ * Z.adj φ ϑ = φ ϑ⁻¹ / Z.exp (σ * ϑ) := by simp [Flow.adj]; ring
  have n : 0 ≤ φ ϑ⁻¹ / Z.exp (σ * ϑ) := div_nonneg (b _) (Z.exp_pos _).le
  rw [e]; refine le_antisymm ?_ (GraphBoxes.nonneg ..)
  obtain z | p := (a (σ * ϑ)).eq_or_lt
  · exact (GraphBoxes.mono (c σ) le_rfl le_rfl).trans ((GraphBoxes.zero (a _) n).trans_le (by simp [← z]))
  obtain z | q := (b ϑ⁻¹).eq_or_lt
  · exact (GraphBoxes.mono (c σ) le_rfl le_rfl).trans ((GraphBoxes.zero (a _) n).trans_le (by simp [← z]))
  exact (GraphBoxes.mono (by simpa only [mul_inv_cancel_right] using h _ _ p q) le_rfl le_rfl).trans (Crossings.binomial P.c _ _ (a _) n).le

theorem eventually_excess_van_le_h1 {F G : Factor P.c.square} (d : Disjoint G.sites F.sites) {γ γ' : Z → ℝ} (a : P.Fin α) (g : P.Fin γ) (g' : P.Fin γ')
    (h : ∀ z u, 0 < α z → 0 < γ u → α z + γ u / Z.exp z ≤ γ' (z * u)) (m : mass γ < F.width / 2) : ∀ᶠ y in P.c.square.generic,
      F.width * exc (G.van (P.c.square.graph y γ')) (F.Γ (G.K α) ⊔ F.van (P.c.square.graph y γ)) ≤ h1 ⊥ (G.K α) (F.width / 2) := by
  have t := Cross.tower d .zero g g.profile g' a (zero_add γ).ge (P.fits_adj a.1.nonneg g.1.nonneg g'.1.nonneg h) m
  have c := F.const_Γ (G.K α)
  filter_upwards [F.val_K, G.val_K, P.c.square.eventually_dom (P.c.square.const_alg c), P.c.square.val_const c] with y f k dom e
  rw [F.K_zero, inf_top_eq] at t
  rwa [← (f _ g.profile).2, ← (k _ g'.profile).2, ← e, ← PHom.map_sup _ dom (f _ g.profile).1,
    PartialRankEmbedding.exc_apply_apply _ (k _ g'.profile).1 (Class.sup _ dom (f _ g.profile).1)]

end FiniteCoverTheory.Plane
