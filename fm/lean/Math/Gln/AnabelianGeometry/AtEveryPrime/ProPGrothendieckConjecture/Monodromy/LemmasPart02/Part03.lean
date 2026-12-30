import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part03
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part08


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.D
open Module Filter AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.VirtuallySolubleAction Multiplicative Finset MvPowerSeries ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂ twistedCocycle_rel exists_cocycle_with_values₂ onePlusXMulPderiv)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MonodromyTensorLemmas.K (IsSlotTensor ac PreservesLinesSemilinearly od lf wg)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical Matrix
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {ev : Pt p h} {D : CharacterVariety.DerivationFamily p h}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : GermWeightData p G}
variable {X : FdAtEveryPrime p W} {r} {δ : (Fin (r + 1) → _) → padicIntMvPowerSeries p X.h} {ev : Pt p X.h} {D : CharacterVariety.DerivationFamily p X.h} (dm : IsAlternatingDecomposableInKer δ X.ρ X.d)
include dm

theorem cl_l_atEveryPrime {v} (t : Tq v) : Lw W (fun e => tp _ (X.J e).1) δ D v (-r - (if IsPointOfLevel v 0 then 1 else 0 : ℕ)) := fun B u y o jo => by
    split_ifs with k
    · exact eval_sum_mem_weight_space_atEveryPrime (A := fun e => tp _ (X.J e).1) (f := fun z => u.foldr (D ·) (δ z)) (fun _ e => (X.J e).1) (fun _ _ _ => rfl) (-1) (by simp; ring) ⊤ (fun _ => ⟨fun w _ s => GermWeightData.sum fun t => GermWeightData.cg (GermWeightData.sm (w t) (X.en k s t).1) (.of_forall fun _ => mul_comm ..), fun _ => trivial⟩) y
    obtain ⟨i, b⟩ := Function.ne_iff.1 (mt (FdAtEveryPrime.l0 t).2 k)
    simpa [tp] using cl_w b (J := fun e => (X.J e).1.map v) ((X.ad.nr t).mono fun e q => funext fun i => by simpa [RingHom.map_mulVec, ← Function.comp_assoc, show v ∘ X.σ e = v from congrArg DFunLike.coe q] using congrArg (v <| · i) (X.ke e).1) (fun _ _ a b => (X.co t a b).1)
      (f := fun s => v (u.foldr (D ·) (δ s))) (fun s => by simpa using jo.r o le_rfl (dm.1 s)) (fun s j k n => by simpa [n] using! congrArg (v <| jtL (D := D) u ·) ((dm.2 s).1 (.swap j k))) (fun s j => jo.r o le_rfl ((dm.2 s).2 j _ rfl).1) y
variable (l : IsPointOfLevel ev 0) (d : CharacterVariety.IsInvariantDerivation D)
include l d

theorem cl_0_atEveryPrime (n : X.LayerChainCondition) (s) : ev (δ s) = 0 := by
  obtain ⟨-, i, j, n⟩ := n
  have r0 := (FdAtEveryPrime.l0 ⟨0, l⟩).1 l
  have k x {I : Type} [Fintype I] {κ : I → _} {t : I → _} (o : ∀ i, ev (κ i) = 0) (H : ∑ i, κ i * δ (t i) = 0) : ∑ i, ev (D x (κ i)) * ev (δ (t i)) = 0 := by simpa [o, mul_comm] using congrArg (ev <| D x ·) H
  have := We.mem (δ := ev ∘ δ) (w := ev ∘ D (.proj j) ∘ X.ρ) (F := LinearMap.ker (dotProductBilin ℕ _ (ev ∘ D (.proj i) ∘ X.d))) (fun s => by
    simpa [show ∀ t, ev (X.ρ t) = 0 from congrFun r0] using k (.proj j) (fun j => by simp [show ∀ t, ev (X.ρ t) = 0 from congrFun r0]) (dm.1 s)) (fun s => k _ (congrFun (X.j1 l d 0).1) ((dm.2 s).2 0 _ rfl).1) s
  rw [(X.j1 l d _).2.2, (X.j1 l d _).2.1, (X.j1 l d _).2.1] at this
  exact (mul_eq_zero.1 ((dotProduct_smul (ev (δ s)) (X.a i ᵥ* Matrix.J _ _) (X.a j)).symm.trans this)).resolve_right n

theorem cl_1_atEveryPrime (d0 : ∀ s, ev (δ s) = 0) (ξ : _ → ℂ_[p]) : IsAlternatingDecomposableInKer (lf X.φ 1 ξ ∘ δ) (∑ i, ξ i • X.a i) ((∑ i, ξ i • X.a i) ᵥ* Matrix.J _ _) := by
  have r0 := (FdAtEveryPrime.l0 ⟨0, l⟩).1 l
  have L f : lf X.φ 1 ξ f = ∑ i, ξ i * ev (D (.proj i) f) := .symm (sum_nbij (Finsupp.single · 1) (by simp) (Finsupp.single_left_injective one_ne_zero).injOn (fun e m => by simpa using Finsupp.range_single_one.ge (show e.degree = 1 by simpa [Finsupp.degree_eq_sum] using m)) fun i _ => by
    rw [level_zero_iff_constantCoeff.1 l, RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_derivation_eq_sum d]; simp [Pi.single_apply, Finsupp.single_apply, mul_comm])
  have k {I : Type} [Fintype I] (b : I → ℤ) {κ : I → _} {t : I → _} (o : ∀ i, ev (κ i) = 0) (H : ∑ i, b i * κ i * δ (t i) = 0) : ∑ i, b i * lf X.φ 1 ξ (κ i) * lf X.φ 1 ξ (δ (t i)) = 0 := by
    have := congrArg (fun f => ∑ i, ∑ j, ξ i * ξ j * ev (D (.proj i) (D (.proj j) f))) H
    simp only [map_sum, mul_sum, map_zero, mul_zero, sum_const_zero] at this
    refine add_self_eq_zero.1 (.trans ?_ (sum_comm.trans ((sum_congr rfl fun _ _ => sum_comm).trans this)))
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp [L, o, d0, mul_add, sum_add_distrib, mul_sum, sum_mul]
    exact congrArg₂ _ (sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have x1 : ∑ i, ξ i • X.a i = lf X.φ 1 ξ ∘ X.ρ := funext fun t => by simp [L, show ∀ i, X.a i = _ from fun i => (X.j1 l d (.proj i)).2.1.symm]
  have x2 : (lf X.φ 1 ξ ∘ X.ρ) ᵥ* Matrix.J _ _ = lf X.φ 1 ξ ∘ X.d := funext fun t => by rcases t with t | t <;> simp [L, X.hd, Matrix.J, Matrix.vecMul_fromBlocks, Matrix.vecMul_neg]
  rw [x1, x2]
  have we w (o : ∀ i, ev (w i) = 0) (H : We δ w) : We (lf X.φ 1 ξ ∘ δ) (lf X.φ 1 ξ ∘ w) := fun s => by simpa using k (fun j : Fin (r + 2) => (-1) ^ j.1) (κ := fun j => w (s j)) (t := fun j => s ∘ j.succAbove) (fun _ => o _) (by simpa using H s)
  refine ⟨we _ (congrFun r0) dm.1, fun s => ⟨fun π => by simp [(dm.2 s).1, L, Units.smul_def, mul_sum, mul_left_comm], ?_⟩⟩
  rintro j _ rfl
  exact ⟨by simpa [dotProduct, -Fintype.sum_sum_type] using k 1 (κ := X.d) (t := Function.update s j) (congrFun (X.j1 l d 0).1) (by simpa [dotProduct, -Fintype.sum_sum_type] using ((dm.2 s).2 j _ rfl).1), we _ (fun _ => d0 _) ((dm.2 s).2 j _ rfl).2⟩

omit dm l d in
theorem cl_holds_atEveryPrime : StableModuleVectorLinearAtOneAtEveryPrime := fun p _ G _ _ _ W X F n sb st => by
  have := uniqueFactorizationMonoid_series_ring (p := p) (h := X.h)
  obtain ⟨D, d, -⟩ := exists_dr_proj_eq_klD (p := p) (h := X.h)
  obtain ⟨ev, l⟩ : ∃ ev : Pt p X.h, IsPointOfLevel ev 0 := ⟨_, level_zero_iff_constantCoeff.2 rfl⟩
  have ρ0 : (⟨_, sb.1⟩ : F) ≠ 0 := fun q => n.2.elim fun i ⟨j, n⟩ => n (by simp [show X.a j = _ from (X.j1 l d (.proj j)).2.1.symm, show X.ρ = 0 from congrArg Subtype.val q, Function.comp_def])
  obtain ⟨r, e⟩ := Nat.exists_eq_add_one.2 ((finrank_pos_iff_exists_ne_zero (R := padicIntMvPowerSeries p X.h)).2 ⟨_, ρ0⟩)
  obtain ⟨z, li, -⟩ := exists_linearIndependent_head_eq (R := padicIntMvPowerSeries p X.h) ρ0 r (by omega)
  obtain ⟨a, a0, δ, q, pv, we, dm⟩ := cl_a sb e li
  have nz e : X.σ e a ≠ 0 := by simpa
  have s g := cl_s (r := r + 1) (X.σ g) (X.J g).1
  obtain ⟨c, m⟩ := exists_isLineMultiplier (σ := X.σ) (A := fun e => tp _ (X.J e).1) pv ⟨smul_right_injective _ a0 (by simp only [← Matrix.mulVec_smul, q, cl_t, fun i => (X.l 1 1 ((sb.2 _).1 (z i).2)).1]), fun e e' => smul_right_injective _ (nz (e * e')) (by
    beta_reduce; rw [← (s _).1, show X.σ (e * e') a = X.σ e (X.σ e' a) by simp, ← (s _).1, ← (s _).1, q]; simp only [s, fun i => (X.l e e' ((sb.2 _).1 (z i).2)).2])⟩ fun g => by
      obtain ⟨u, u0, v, o⟩ := exists_det_proportional e li fun i => ⟨_, st g _ (z i).2⟩
      exact ⟨_, mul_ne_zero u0 (nz g), v * a, by rw [mul_smul, mul_smul, ← (s _).1, q, (s _).2]; exact funext o⟩
  have d0 := cl_0_atEveryPrime dm l d n
  obtain ⟨c1, c2, c3⟩ := count_by_orders X.ad d n.1 m pv rfl ((monodromyOrbit_holds p _ _ δ D ev 1 _ rfl d l).1.1 fun u y _ o => by rw [List.length_eq_zero_iff.1 (Nat.lt_one_iff.1 o)]; exact d0 y) fun _ => cl_l_atEveryPrime dm
  exact ⟨r, δ, c, e, we, pv, dm, c1, m, c2, fun ξ _ o => o ▸ cl_1_atEveryPrime dm l d d0 ξ, c3⟩

end ProPGrothendieck.MonodromyTensorLemmas.D
