import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.LowDegreeStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part03
import Mathlib.Topology.MetricSpace.Ultra.Pi

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
attribute [local instance 2000] tR
open Multiplicative
theorem eval_eq_zero_of_density {p : ℕ} [Fact p.Prime] {V I A : Type} [NormedAddCommGroup A] [IsUltrametricDist A] [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Fintype I] {z : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis z χ) {x : V → A} (cx : Continuous x) (hx : ∀ a b, x (a * b) = x a + x b)
    {φ : V → ℂ_[p]} (cφ : Continuous φ) {F} (h : ∀ s ∈ FiniteOrderCharacters₂ p V, (∀ t, x t = 0 → s t = 1) → ∃ e : MvPowerSeries I ℤ_[p] →+ ℂ_[p], Continuous e ∧ (∀ t, e (χ t) = s t * φ t) ∧ e F = 0) {f : A → ℂ_[p]} (cf : Continuous f)
    {ev : MvPowerSeries I ℤ_[p] →+ ℂ_[p]} (c : Continuous ev) (q : ∀ t, ev (χ t) = f (x t) * φ t) : ev F = 0 := by
  have := u.1
  obtain ⟨K, K0, hK⟩ := (isCompact_range cφ).isBounded.exists_pos_norm_le
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_)
  obtain ⟨δ, δ0, w⟩ := Metric.uniformContinuousOn_iff_le.1 ((isCompact_range cx).uniformContinuousOn_of_continuous cf.continuousOn) _ (div_pos ε0 K0)
  let B := IsUltrametricDist.ball_openAddSubgroup A δ0
  let π : V →* Multiplicative (A ⧸ B.toAddSubgroup) := .mk' (fun t => .ofAdd (x t)) fun a b => by rw [hx]; rfl
  have := QuotientAddGroup.discreteTopology (N := B.toAddSubgroup) B.isOpen
  have lc : IsLocallyConstant π.rangeRestrict := .desc _ Subtype.val ((IsLocallyConstant.iff_continuous fun t => (x t : A ⧸ B.toAddSubgroup)).2 (QuotientAddGroup.continuous_mk.comp cx)) Subtype.val_injective
  have : Finite π.range := Set.finite_univ_iff.1 (π.rangeRestrict_surjective.range_eq ▸ lc.range_finite)
  choose r hr using π.rangeRestrict_surjective
  obtain ⟨a, ha⟩ := le_four (p := p) fun γ : π.range => f (x (r γ))
  let S (σ : π.range →* ℂ_[p]ˣ) := ((Units.coeHom _).comp σ).comp π.rangeRestrict
  have s1 σ : S σ ∈ FiniteOrderCharacters₂ p V := lc.comp ((Units.coeHom _).comp σ)
  choose E k1 k2 k3 using fun σ => h _ (s1 σ) fun t o => by rw [MonoidHom.comp_apply, show π.rangeRestrict t = 1 from Subtype.ext (by simp [π, o]), map_one]
  let Λ : MvPowerSeries I ℤ_[p] →+ ℂ_[p] := .mk' (fun g => ev g - ∑ σ ∈ a.support, a σ * E σ g) fun _ g => by simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
  have : Λ F ∈ (IsUltrametricDist.closedBall_openAddSubgroup ℂ_[p] ε0).toAddSubgroup := (denseRange_linearCombination_character u).induction_on (p := fun f => Λ f ∈ _) F
    (Metric.isClosed_closedBall.preimage (c.sub (continuous_finsetSum _ fun σ _ => (k1 σ).const_mul _))) fun b => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine sum_mem fun t _ => ?_
    rw [map_zsmul]
    refine AddSubgroup.zsmul_mem _ (mem_closedBall_zero_iff.2 ?_) _
    rw [show Λ (χ t) = (f (x t) - f (x (r (π.rangeRestrict t)))) * φ t by
      simp only [Λ, AddMonoidHom.mk'_apply, q, k2, ← ha, Finsupp.sum, sub_mul, Finset.sum_mul, mul_assoc]; rfl, ← div_mul_cancel₀ ε K0.ne']
    refine norm_mul_le_of_le ((dist_eq_norm _ _).symm.trans_le (w _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ ?_)) (hK _ ⟨t, rfl⟩)
    rw [dist_eq_norm, sub_eq_neg_add]
    exact (mem_ball_zero_iff.1 (QuotientAddGroup.eq.1 (congrArg Subtype.val (hr (π.rangeRestrict t))))).le
  simpa [Λ, k3] using mem_closedBall_zero_iff.1 this
section
open Module
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {U : Subgroup Q} {h : ℕ} {z : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h}
  (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter z χ) {K : Subgroup (MulAut Q)} (le : ∀ k ∈ K, ∀ y, k y ∈ U ↔ y ∈ U)
include hQ u p2
theorem Zq_le_Fk_of_iterated_difference_eq_zero {ev : SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧} (ce : Continuous ev) {i} (n : ev (.X i) ≠ 0)
    (A : ∀ l : List Kᵐᵒᵖ, l.length = 2 * h → ∀ s ∈ ContinuousTwistedCocycles χ, ∀ y, ev (l.foldr (fun k b => (b ∘ fun y : U => (⟨_, (le _ k.unop.2 y).2 y.2⟩ : U)) - b) s y) = 0) : PlaneCocycles (ev ∘ χ) ≤ WordKilledCocycles K (ev ∘ χ) (2 * h) := fun c m => Submodule.subset_span ⟨m, fun l a b => by
  choose α f1 f2 using exists_foxVector p2 hQ u
  let r : Kᵐᵒᵖ → U → U := fun k y => ⟨_, (le _ k.unop.2 y).2 y.2⟩
  obtain ⟨l, rfl⟩ : ∃ l' : List Kᵐᵒᵖ, l'.map r = l := (Set.range_list_map r).ge fun k' o => (b k' o).elim fun k w => ⟨.op ⟨k, w.1⟩, funext fun y => Subtype.ext (w.2 y).symm⟩
  rw [List.foldr_map]
  replace A (s) (o : s ∈ ContinuousTwistedCocycles χ) : ev ∘ l.foldr (fun k b => b ∘ r k - b) s = 0 := funext (A l (by simpa using a) s o)
  let W : End (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧) := (l.map fun k => LinearMap.funLeft (PolynomialPowerSeries ℂ_[p]⟦X⟧) (PolynomialPowerSeries ℂ_[p]⟦X⟧) (r k) - LinearMap.id).prod
  have w (s) : l.foldr (fun k b => b ∘ r k - b) s = W s := by
    simp only [W]
    clear a b A W
    induction l with
    | nil => rfl
    | cons k l I => rw [List.foldr_cons, I]; rfl
  let δ : _ → SurfacePowerSeriesRing p h := fun j => SurfaceGroupOuterActions.mu MvPowerSeries.X (Pi.single j 1)
  have d {R : Type} [CommRing R] (e : SurfacePowerSeriesRing p h →+* R) (v) : SurfaceGroupOuterActions.mu (e.toMonoidHom.comp χ ∘ z - 1) v = ∑ j, e (δ j) * v j := by simp [SurfaceGroupOuterActions.mu, δ, u.2.2.2, Pi.single_apply, sub_eq_add_neg, Finset.sum_add_distrib, add_comm, apply_ite e]
  choose s s1 s2 using fun j => (mu_eq_zero_iff_exists_cocycle p2 hQ u (e := .id _) continuous_id (Pi.single j (δ i.swap) - Pi.single i.swap (δ j))).1 ((d _ _).trans (by simp [-Fintype.sum_sum_type, mul_sub, Pi.single_apply, mul_comm]))
  have m' : c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) := mem_Zc_iff_continuous_cocycle.2 (mem_planeCocycles_iff.1 m)
  have e : ev (δ i.swap) • c = ∑ j, c (z j) • ev ∘ s j := funext fun y => by
    have o := (mu_eq_zero_iff_exists_cocycle p2 hQ u ce _).2 ⟨c, m', rfl⟩
    rw [d] at o
    have q (j) : s j y = α y j * δ i.swap - α y i.swap * δ j := (f1 y _ (.id _) continuous_id _ (s1 j)).trans (by
      simp [-Fintype.sum_sum_type, show ∀ i, s j (z i) = _ from congrFun (s2 j), mul_sub, Pi.single_apply])
    simp only [Pi.smul_apply, Finset.sum_apply, Function.comp, smul_eq_mul, q, map_sub, map_mul] at o ⊢
    rw [f1 y _ _ ce c m', ← sub_zero (_ * _), ← mul_zero (ev (α y i.swap)), ← o, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [w, ← smul_eq_zero_iff_right (show ev (δ i.swap) ≠ 0 by cases i <;> simpa [δ, SurfaceGroupOuterActions.mu, Pi.single_apply] using n), ← map_smul, e, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul, ← w, List.foldr_hom (ev ∘ ·) (g₁ := fun k b => b ∘ r k - b) fun _ _ => funext fun _ => (map_sub ev ..).symm, A _ (s1 j), smul_zero]⟩
variable (ct : ∀ k ∈ K, Continuous k)
include ct
theorem iterated_difference_cocycle_eq_zero (l : List Kᵐᵒᵖ) (a : l.length = 2 * h) (s) (o : s ∈ ContinuousTwistedCocycles χ) {e : SurfacePowerSeriesRing p h →+* ℂ_[p]} (ce : Continuous e) (un : IsUnipotentOnCocycles K (e.toMonoidHom.comp χ)) (fx : ∀ k ∈ K, ∀ y y' : U, y'.1 = k y → e (χ y') = e (χ y)) (y) :
    e (l.foldr (fun k b => (b ∘ fun y : U => (⟨_, (le _ k.unop.2 y).2 y.2⟩ : U)) - b) s y) = 0 := by
  choose α f1 f2 using exists_foxVector p2 hQ u
  let r : Kᵐᵒᵖ → U → U := fun k y => ⟨_, (le _ k.unop.2 y).2 y.2⟩
  exact show e (l.foldr (fun k b => b ∘ r k - b) s y) = 0 by
    let ψ := e.toMonoidHom.comp χ
    let ρ : Kᵐᵒᵖ →* End ℂ_[p] (ContinuousTwistedCocycles ψ) := ⟨⟨fun k => (LinearMap.funLeft _ _ (r k)).restrict fun c o => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 o).1.comp (((ct _ k.unop.2).comp continuous_subtype_val).subtype_mk _), fun x y => by
      change c (r k _) = c (r k x) + e (χ x) * c (r k y)
      rw [show r k (x * y) = r k x * r k y from Subtype.ext (map_mul k.unop.1 _ _), (mem_Zc_iff_continuous_cocycle.1 o).2, ← fx _ k.unop.2 x (r k x) rfl]; rfl⟩, rfl⟩, fun _ _ => rfl⟩
    have ij : Function.Injective (LinearMap.funLeft ℂ_[p] ℂ_[p] z ∘ₗ (ContinuousTwistedCocycles ψ).subtype) := (injective_iff_map_eq_zero _).2 fun b o => Subtype.ext (funext fun y => by rw [f1 y _ _ ce b b.2]; simp [show ∀ i, b.1 (z i) = 0 from congrFun o])
    have := Module.Finite.of_injective _ ij
    have := congrFun (congrArg Subtype.val (foldr_sub_eq_zero_of_unipotent l _ ρ (fun k => (End.isNilpotent_iff_of_finite ..).2 fun b => (un _ k.unop.2 (r k) (fun _ => rfl) _ b.2).imp fun n o => Subtype.ext (by
      rw [End.pow_apply]; exact (Function.Semiconj.iterate_right (f := Subtype.val) (fun _ => rfl) n b).trans o)) ((LinearMap.finrank_le_finrank_of_injective ij).trans (by simpa [two_mul] using a.ge))
      ⟨e ∘ s, mem_Zc_iff_continuous_cocycle.2 ⟨ce.comp (mem_Zc_iff_continuous_cocycle.1 o).1, fun s t => by simp [(mem_Zc_iff_continuous_cocycle.1 o).2, ψ]⟩⟩)) y
    rw [← List.foldr_hom Subtype.val (g₂ := fun k b => b ∘ r k - b) fun _ _ => rfl, List.foldr_hom (e ∘ ·) (g₁ := fun k b => b ∘ r k - b) fun _ _ => funext fun _ => (map_sub e ..).symm] at this
    simpa using this
end
theorem tendsto_line_difference_quotient_mul {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {τ : Multiplicative ℤ_[p] →* MulAut Q} {y : Q} (c : Continuous fun z : ℤ_[p] => τ (ofAdd z) y) {φ g : Q → ℂ_[p]} (cφ : Continuous φ) (cg : Continuous g)
    (h : TendstoUniformly (fun (k : ℕ) y => ((p : ℂ_[p]) ^ k)⁻¹ * (φ ((τ (ofAdd 1) ^ p ^ k) y) - φ y)) g atTop) (q : ℤ_[p]) : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (φ (τ (ofAdd ((p ^ k : ℕ) * q)) y) - φ y)) atTop (𝓝 (zC p q * g y)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε o => ?_
  obtain ⟨δ, d0, d⟩ := Metric.continuousAt_iff.1 ((cg.comp c).continuousAt (x := 0)) ε o
  filter_upwards [Metric.tendstoUniformly_iff.1 h ε o, (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p]) |>.2 dvd_rfl)).norm.eventually_lt_const (by simpa using d0)] with k k1 k2
  refine PadicInt.denseRange_natCast.induction_on q (isClosed_le ((((cφ.comp (c.comp (continuous_const_mul _))).sub continuous_const).const_mul _).dist (SurfaceActionWeightCriterion.continuous_zC.mul_const _)) continuous_const) fun j => ?_
  induction j with
  | zero => simpa using o.le
  | succ j I =>
    have a := k1 (τ (ofAdd ((p ^ k : ℕ) * j)) y)
    have b := d (x := (p ^ k : ℕ) * j) (by rw [dist_zero_right, norm_mul, Nat.cast_pow]; exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt k2)
    rw [← MulAut.mul_apply, ← map_pow, ← map_mul, ← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul, ← mul_add, add_comm, dist_comm] at a
    simp only [Metric.mem_closedBall, dist_eq_norm, Function.comp, ofAdd_zero, map_one, MulAut.one_apply, Nat.cast_succ, map_add] at a b I ⊢
    exact (congrArg _ (by ring)).trans_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le I ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.le b.le))))
theorem exists_normalized_subgroup_fixing_Kf : ForallGroupMultiplierLayer fun p _ Y G s _ _ U => ∀ t α β x a, Tq G s U t α β x a → ∃ G' K : Subgroup (MulAut Y.Q), (∀ T, VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups T → T p Y.Q G') ∧ s ∈ G' ∧ t ∈ G' ∧ t ∈ Subgroup.normalizer (K : Set (MulAut Y.Q)) ∧
    (∀ k ∈ K, ∀ y ∈ U, x (k y) = x y ∧ a (k y) = a y) ∧ Kf K (.single s 1) (.single t 1) α β U x a := by
  rintro p hp Y G s _ U mo - sm ss - sn - cr _ α β x a ⟨⟨hx, x0, -, -, ⟨D, hD⟩, ha⟩, -, -, τ₀, -, B, n, q, K, -, rfl, cτ, hB, n0, lq, kk, -, nm, kb, un⟩
  obtain ⟨G', c1, c2, c3, c4, -⟩ := (((cg_holds p Y).2.2 G mo.1).2.1 fun k m => Subgroup.subset_closure (sm k m).1).2 s sn ss
  have ag := (((cg_holds p Y).2.2 G' c1).2.1 (c4.trans inf_le_left)).1
  have H := ag _ (ad_k nodalCurveReduction_holds₇)
  have op : IsOpen (U : Set Y.Q) := cr.1
  obtain ⟨τ, e, tG⟩ : ∃ τ : _ →* MulAut Y.Q, (∀ z, (τ₀ z).1 = τ z) ∧ ∀ z, τ z ∈ G' := ⟨G.subtype.comp τ₀, fun _ => rfl, fun z => c2 (τ₀ z).2⟩
  simp only [e] at *
  have n1 := nm (Subgroup.subset_closure (.inl rfl))
  have n2 := nm (Subgroup.subset_closure (.inr rfl))
  have le := fun k m y => ((kb k m).2 y).1
  have h0 := fun n => (ha n _ rfl).1
  have fx : ∀ k ∈ K, ∀ y ∈ U, x (k y) = x y ∧ a (k y) = a y := fun k m y o => by
    obtain ⟨u, v, w⟩ := (hB _).1 (((kb k m).2 y).2 o)
    exact ⟨by simpa [v] using hx.2.2 _ u _ o, Polynomial.ext fun n => by simpa [w] using (h0 n).2.2 _ u _ o⟩
  refine ⟨G', K, ag, c3, tG _, n2, fx, le, by simpa using ⟨⟨n, n0.bot_lt, n1⟩, 1, one_pos, by simpa using n2⟩, ?_, fun m φ pq o => ?_⟩
  · obtain ⟨pp, h, z, χ, u⟩ := ag (fun p _ Q _ _ _ _ => ProP p Q ∧ ∀ U : Subgroup Q, IsOpen (U : Set Q) → ∃ (h : _) (z : _ → U) (χ : _ →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter z χ) (fun p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 _ _ _ _ _ _ _ _ => ⟨h2, universalStatement_holds p Q g a b G h1 h2 h3 h4 h5⟩) |>.imp_right (· U op)
    refine ⟨2 * h, fun t ht t1 => ?_⟩
    obtain ⟨ev, e1, e2, -⟩ := ev_ex hx h0 ht hD (ub_of_uv pp u)
    obtain ⟨i, o⟩ := l2_x (ub_of_uv pp u) hx x0
    have := Zq_le_Fk_of_iterated_difference_eq_zero Y.odd pp u le e2 (i := i) (fun w => o t (Polynomial.C_eq_zero.1 (by rw [← l2_c (a := a), ← e1, u.2.2.2, map_add, w]; simp))) fun l w s m y => polynomialPowerSeries_coeff_ext fun i n j => ?_
    · rwa [show ev ∘ χ = _ from funext e1] at this
    have cp : ∀ j n, Continuous fun v : ℂ_[p] × (Fin (D + 1) → ℂ_[p]) => (Polynomial.ofFn (D + 1) v.2 ^ j).coeff n := fun j => j.rec (fun _ => continuous_const) fun j I n => by
      simp only [pow_succ, Polynomial.coeff_mul]
      exact continuous_finsetSum _ fun b _ => (I _).mul ((((Polynomial.lcoeff ℂ_[p] b.2).comp (Polynomial.ofFn (D + 1))).continuous_of_finiteDimensional.comp (continuous_snd (X := ℂ_[p])) :))
    have oa : ∀ y, Polynomial.ofFn (D + 1) (fun i => (a y).coeff i) = a y := fun y => Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (hD y))
    have : IsUltrametricDist (ℂ_[p] × (Fin (D + 1) → ℂ_[p])) := ⟨fun a b c => max_le ((dist_triangle_max a.1 b.1 c.1).trans (max_le_max (le_max_left ..) (le_max_left ..))) ((dist_triangle_max a.2 b.2 c.2).trans (max_le_max (le_max_right ..) (le_max_right ..)))⟩
    refine (eval_eq_zero_of_density (ub_of_uv pp u) (x := fun y : U => (x y, fun i : Fin (D + 1) => (a y).coeff i)) ((hx.1.comp continuous_subtype_val).prodMk (continuous_pi fun i => (h0 i).1.comp continuous_subtype_val))
      (fun y w => Prod.ext (hx.2.2 _ y.2 _ w.2) (funext fun i => (h0 i).2.2 _ y.2 _ w.2)) (φ := t) ht.continuous (fun σ v v' => ?_) (f := fun v => (j.factorial : ℂ_[p])⁻¹ * (v.1 ^ i / i.factorial * _)) ((((continuous_fst.fun_pow i).div_const _).mul (cp j n)).const_mul _)
      (ev := (kc i n j).toAddMonoidHom.comp ev) ((continuous_cf₂ ..).comp e2) fun y => show cf _ _ _ (ev _) = _ by rw [e1, cf_Ex_eq, oa]; ring).trans polynomialPowerSeries_coeff_zero.symm
    obtain ⟨ev', f1, f2, -⟩ := ev_ex hx h0 (t := σ * t) (IsLocallyConstant.mul v ht) hD (ub_of_uv pp u)
    let ε : SurfacePowerSeriesRing p h →+* ℂ_[p] := (constantCoeff.comp (Polynomial.constantCoeff.comp constantCoeff)).comp ev'
    have ec : ∀ f, ε f = cf 0 0 0 (ev' f) := fun f => by simp [ε, cf]
    have f3 : ε.toMonoidHom.comp χ = σ * t := MonoidHom.ext fun y => (ec _).trans (by simp [f1, cf_Ex_eq])
    have cε : Continuous ε := ((continuous_cf₂ 0 0 0).comp f2).congr fun f => (ec f).symm
    have kB : B.subgroupOf U ≤ (σ * t).ker := fun y o => show σ y * t y = 1 by rw [t1 y ((hB _).1 o).2.1, v' y (Prod.ext ((hB y).1 o).2.1 (funext fun i => congrArg (·.coeff i.1) ((hB y).1 o).2.2)), mul_one]
    exact ⟨ε, cε, DFunLike.congr_fun f3, iterated_difference_cocycle_eq_zero Y.odd pp u le (fun k m => (kb k m).1) l w s m cε (f3 ▸ un _ (IsLocallyConstant.mul v ht).continuous kB) (fun k m y y' e => by
      have : (ε.toMonoidHom.comp χ) (y' * y⁻¹) = 1 := f3 ▸ kB (show y'.1 * y.1⁻¹ ∈ B from e ▸ ((kb k m).2 y).2 y.2)
      exact (congrArg _ (by rw [← map_mul, inv_mul_cancel_right])).trans ((map_mul ε (χ (y' * y⁻¹)) (χ y)).trans ((congrArg (· * _) this).trans (one_mul _)))) y⟩
  obtain ⟨W, ρ, L, w1, _, w2, w3, -⟩ := ag _ nodalCurveReduction_holds₇ {φ, fun y => (a y).coeff 0} (by simp [pq, pq_of_ho H op (h0 0)])
  have td : ∀ k (ψ : W), Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (ρ (k ^ p ^ i) ψ - ψ)) atTop (𝓝 (L k ψ)) := fun k ψ => tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun y => by simpa [w3] using (w3 k ψ).2.2 y)
  have p0 : ∀ i : ℕ, (p : ℂ_[p]) ^ i ≠ 0 := fun i => pow_ne_zero _ (NeZero.ne _)
  have t1 : ∀ k (ψ : W), Tendsto (fun i : ℕ => ρ (k ^ p ^ i) ψ) atTop (𝓝 ψ) := fun k ψ => by
    simpa [p0] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(p : ℂ_[p])‖ < 1 by rw [← map_natCast (zC p), SenTheoryCharts.norm_zC₂]; exact (PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)).smul (td k ψ)).add_const ψ
  have cz : ∀ y, Continuous fun z : ℤ_[p] => τ (ofAdd z) y := fun y => cτ.comp (continuous_ofAdd.prodMk continuous_const)
  have nz : ∀ m, ∀ ψ ∈ Fn p K m, Continuous ψ → ∀ z, ψ ∘ τ (ofAdd z) ∈ Fn p K m := fun m ψ o c z => PadicInt.denseRange_natCast.induction_on z ((isClosed_differenceFiltration m).preimage (continuous_pi fun y => c.comp (cz y))) fun j => by
    rw [← nsmul_one, ofAdd_nsmul, map_pow]; exact normality_property (pow_mem n2 j) o
  let σ : G' := ⟨s ^ n, pow_mem c3 n⟩
  let t : G' := ⟨_, tG (ofAdd 1)⟩
  have cG : ∀ k ∈ G', Continuous k := ag (fun _ _ _ _ _ _ G => ∀ k ∈ G, Continuous k) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s _ ⟨g, e⟩ => e ▸ (s g).1
  have A : ∀ m (ψ : W), ψ.1 ∈ Fn p K (m + 1) → (L t ψ).1 ∈ Fn p K (m + 1) ∧ (L t (ρ σ ψ) - zC p q • ρ σ (L t ψ)).1 ∈ Fn p K m := fun m ψ o => by
    have c := (w2 _ ψ.2).1
    have u : ∀ j : ℕ, ψ.1 ∘ ⇑(s ^ n * τ (ofAdd 1) ^ j * (s ^ n)⁻¹) - ψ.1 ∘ τ (ofAdd (j * q)) ∈ Fn p K m := fun j => j.rec (by simp) fun j I => by
      convert nz m _ (add_mem (normality_property (K.le_normalizer kk) I) (mem_differenceFiltration_succ.1 (nz _ _ o c (j * q)) _ kk)) ((((c.comp (cG _ (σ * t ^ j * σ⁻¹).2)).sub (c.comp (cG _ (tG _)))).comp (kb _ kk).1).add (((c.comp (cG _ (tG _))).comp (kb _ kk).1).sub (c.comp (cG _ (tG _))))) q using 1
      ext y; simp [pow_succ, add_mul, ofAdd_add]
    let ι : W →ₗ[ℂ_[p]] C(Y.Q, ℂ_[p]) := ⟨⟨fun ψ => ⟨ψ.1, (w2 _ ψ.2).1⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine ⟨(w3 t ψ).2.1 ▸ log_mem_of_isClosed H t.2 (w2 _ ψ.2) (isClosed_differenceFiltration _) fun j => sub_mem (normality_property (pow_mem n2 j) o) o, (isClosed_differenceFiltration m).mem_of_tendsto (b := atTop) (tendsto_pi_nhds.2 fun y => ?_) (.of_forall fun i => (Fn p K m).smul_mem ((p : ℂ_[p]) ^ i)⁻¹ (normality_property n1 (u (p ^ i))))⟩
    convert ((w3 t (ρ σ ψ)).2.2 y).sub (tendsto_line_difference_quotient_mul (cz ((s ^ n) y)) c (w2 _ (L t ψ).2).1 (by
      convert ContinuousMap.tendsto_iff_tendstoUniformly.1 ((ι.continuous_of_finiteDimensional.tendsto _).comp (td t ψ)) using 3; all_goals simp [ι, w3, t]) q) using 2
    · simp [w3, σ, t]; ring
    · simp [w3, σ]
  have ρm : ∀ k k' (ψ : W), ρ (k * k') ψ = ρ k' (ρ k ψ) := fun k k' ψ => Subtype.ext (by simp only [w3]; rfl)
  have A' : ∀ m (N : ℕ) (ψ : W), ψ.1 ∈ Fn p K (m + 1) → (L t (ρ (σ ^ N) ψ) - zC p q ^ N • ρ (σ ^ N) (L t ψ)).1 ∈ Fn p K m := fun m N ψ o => N.rec (by simp [show ∀ ψ, ρ 1 ψ = ψ from fun ψ => Subtype.ext (w3 1 ψ).1]) fun N I => by
    convert add_mem (A m (ρ (σ ^ N) ψ) ((w3 _ ψ).1 ▸ normality_property (pow_mem n1 N) o)).2 ((Fn p K m).smul_mem (zC p q) ((w3 σ _).1 ▸ normality_property n1 I)) using 1
    rw [← Submodule.coe_smul, ← Submodule.coe_add, pow_succ, ρm, ρm, map_sub, map_smul, smul_sub, smul_smul, pow_succ', sub_add_sub_cancel]
  have T : ∀ ψ : W, Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (L t (ρ (σ ^ p ^ i) ψ) - zC p q ^ p ^ i • ρ (σ ^ p ^ i) (L t ψ)) + (((p : ℂ_[p]) ^ i)⁻¹ • (zC p q ^ p ^ i - 1)) • ρ (σ ^ p ^ i) (L t ψ)) atTop (𝓝 (L t (L σ ψ) - L σ (L t ψ))) := fun ψ =>
    ((((L t).continuous_of_finiteDimensional.tendsto _).comp (td σ ψ)).sub (td σ (L t ψ))).congr fun i => by simp only [Function.comp, map_smul, map_sub, smul_eq_mul]; module
  have tq : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (zC p q ^ p ^ i - 1)) atTop (𝓝 (n * (β - α))) := by
    let f : W := ⟨_, w1 (fun y => (a y).coeff 0) (by simp)⟩
    obtain ⟨y, y0⟩ := Function.ne_iff.1 x0
    have ey : Continuous fun ψ : W => ψ.1 y := (continuous_apply y).comp continuous_subtype_val
    replace y0 : (L t f).1 y ≠ 0 := by rwa [(w3 t f).2.1, show lg t.1 f.1 = x by simpa [lw] using (ha 0 _ rfl).2.1]
    have z := fun N => Subtype.ext (a2 := (0 : W)) (A' 0 N f (mem_differenceFiltration_succ.2 fun k m => funext fun y => sub_eq_zero.2 ((em (y ∈ U)).elim (fun o => congrArg (·.coeff 0) (fx k m y o).2) fun o => ((h0 0).2.1 _ (mt (le k m y).1 o)).trans ((h0 0).2.1 _ o).symm)))
    have u := (ey.tendsto _).comp (t1 σ (L t f))
    exact lq ▸ tendsto_nhds_limUnder ⟨_, (((ey.tendsto _).comp (T f)).div u y0).congr' ((u.eventually_ne y0).mono fun i o => by
      simp only [Pi.div_apply, Function.comp, z, smul_zero, zero_add] at o ⊢; exact mul_div_cancel_right₀ _ o)⟩
  let f : W := ⟨φ, w1 φ (by simp)⟩
  have := ((isClosed_differenceFiltration m).preimage continuous_subtype_val).mem_of_tendsto ((T f).sub (tq.smul (t1 σ (L t f)))) (.of_forall fun i => by rw [add_sub_cancel_right]; exact (Fn p K m).smul_mem _ (A' m _ f o))
  have ls : ∀ ψ, L σ ψ = (n : ℂ_[p]) • L ⟨s, c3⟩ ψ := fun ψ => Subtype.ext (by simpa [w3] using ag _ (log_pow_eq_smul nodalCurveReduction_holds₇) s c3 _ n (w2 _ ψ.2))
  rw [← Submodule.smul_mem_iff _ (neg_ne_zero.2 (Nat.cast_ne_zero.2 n0) : -(n : ℂ_[p]) ≠ 0)]
  convert this using 1
  rw [Set.mem_preimage, ls, ls, map_smul]
  exact Iff.of_eq (congrArg (· ∈ _) (funext fun y => by simp [ad, br, lw, w3, f, t]; ring))
theorem cusp_statement_holds : PairDefectNilpotent := by
  intro p hp Y G s q U mo ju sm ss hm sn fl cr t α β x a _ tq
  obtain ⟨G', K, ag, c1, c2, -, -, le, -, ⟨N, kn⟩, lo⟩ := exists_normalized_subgroup_fixing_Kf p Y G s q U mo ju sm ss hm sn fl cr t α β x a tq
  have H := ag _ (ad_k nodalCurveReduction_holds₇)
  have l := (lo_lw_and_lo_ad (α := α) (β := β) (θ := .single s 1) (d := .single t 1) H cr.1 (by simp [c1, c2]) 1).2
  refine ⟨N, fun c m h => funext fun y => polynomialPowerSeries_coeff_ext fun i n j => (extendByZero_apply_coe₂ ..).symm.trans ((congrFun (show xt i n j (c N) = 0 from ?_) y).trans polynomialPowerSeries_coeff_zero.symm)⟩
  have : ∀ e, ∀ i n j, IsPolynomialAlongLayer (xt i n j (c e)) ∧ xt i n j (c e) ∈ Fn p K (N - e) := fun e => e.rec (fun i n j => ⟨coeff_planeCocycle_polynomial (IsLocallyConstant.const 1) cr.1 (fun O o => (H.2 O o).1) m i n j, ((mem_Fk_iff le).1 (kn 1 (IsLocallyConstant.const 1) (fun _ _ => rfl) m)).2 i n j⟩)
    fun e I i n j => (l.ax (fun i n j => (I i n j).1) (h e) i n j).2 ▸ ⟨(l _ (I i n j).1).1, lo _ _ (I i n j).1 (monotone_differenceFiltration (by omega) (I i n j).2)⟩
  exact (Nat.sub_self N ▸ (this N i n j).2 :)
end ProPGrothendieck.SO.A.U
