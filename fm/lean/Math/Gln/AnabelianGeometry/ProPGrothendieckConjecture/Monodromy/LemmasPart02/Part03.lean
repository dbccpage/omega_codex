import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part02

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
section
variable {R n : Type} [CommRing R] [Fintype n] {r : ℕ}
theorem cl_t (J : Matrix n n R) (z : Fin r → n → R) : (tp r J *ᵥ fun s => (Matrix.of fun i j => z i (s j)).det) = fun s => (Matrix.of fun i j => (J *ᵥ z i) (s j)).det := funext fun s => by
  simp only [Matrix.mulVec, dotProduct, tp, Matrix.of_apply, Matrix.det_apply', prod_univ_sum, Fintype.piFinset_univ, mul_sum, prod_mul_distrib]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..)
theorem We.ex {δ : (Fin (r + 1) → n) → R} {w} (o : We δ w) (s t) : w t * δ s = ∑ j : Fin (r + 1), (-1) ^ j.1 * w (s j) * δ (Fin.cons t (s ∘ j.succAbove)) := by
  have := o (Fin.cons t s)
  rw [Fin.sum_univ_succ, sum_congr rfl fun j _ => congrArg (_ * δ ·) (show Fin.cons t s ∘ j.succ.succAbove = Fin.cons t (s ∘ j.succAbove) from funext fun k => k.cases (by simp) (by simp))] at this
  simpa [pow_succ, add_neg_eq_zero, Function.comp_def] using this
theorem We.mem {δ : (Fin (r + 1) → n) → R} {w} (o : We δ w) {F : Submodule R (n → R)} (m : ∀ s, (fun i => δ (Function.update s 0 i)) ∈ F) (s) : δ s • w ∈ F := by
  convert F.sum_mem (t := univ) fun (j : Fin (r + 1)) _ => F.smul_mem ((-1) ^ j.1 * w (s j)) (m (Fin.cons (s 0) (s ∘ j.succAbove)))
  exact funext fun t => by simpa [mul_comm (δ s)] using o.ex s t
theorem cl_a [IsDomain R] [WfDvdMonoid R] {ρ d : n → R} {F} (sb : K.IsSaturatedBetween ρ d F) (e : finrank R F = r + 1) {z : Fin (r + 1) → F} (li : LinearIndependent R z) : ∃ a ≠ (0 : R), ∃ δ, (a • δ = fun s => (Matrix.of fun i j => (z i).1 (s j)).det) ∧ K.IsPrimitiveVector₂ δ ∧ (∀ w, w ∈ F ↔ We δ w) ∧ IsAlternatingDecomposableInKer δ ρ d := by
  obtain ⟨s₀, n₀⟩ := exists_det_ne_zero_of_linearIndependent _ _ (li.map' F.subtype F.ker_subtype)
  obtain ⟨a, δ, a0, q, pv⟩ := exists_eq_mul_primitive (fun s : Fin (r + 1) → _ => (Matrix.of fun i j => (z i).1 (s j)).det) n₀
  have sl s j : (fun i => δ (Function.update s j i)) ∈ F := (sb.2 _).2 a a0 (by simpa only [q] using! det_update_mem_submodule z s j)
  have we w : w ∈ F ↔ We δ w := ⟨fun m s => mul_left_cancel₀ a0 (by
    have : (Matrix.of fun i j => (Fin.cons (α := fun _ => F) ⟨w, m⟩ z i).1 (s j)).det = 0 := by_contra fun o => by simpa [(Cardinal.toNat_eq_iff r.succ_ne_zero).1 e, -Nat.cast_add] using (LinearIndependent.of_comp (v := Fin.cons (α := fun _ => F) ⟨w, m⟩ z) (LinearMap.funLeft _ _ s ∘ₗ F.subtype) (Matrix.linearIndependent_rows_of_det_ne_zero o)).cardinal_le_rank
    simpa only [Matrix.det_succ_row_zero, mul_sum, mul_left_comm a, ← q, mul_zero] using! this), fun o => (sb.2 _).2 _ (right_ne_zero_of_mul (q s₀ ▸ n₀ :)) (o.mem (sl · 0) s₀)⟩
  exact ⟨a, a0, δ, (funext q).symm, pv, we, (we _).1 sb.1, fun s => ⟨fun π => mul_left_cancel₀ a0 (by rw [mul_smul_comm, ← q, ← q]; simpa [Units.smul_def] using! Matrix.det_permute' π (.of fun i j => (z i).1 (s j))), fun j w o => o ▸ ⟨(sb.2 _).1 (sl s j), (we _).1 (sl s j)⟩⟩⟩
theorem cl_s (σ : RingAut R) (J : Matrix n n R) : (∀ (c : R) u, tp r J *ᵥ (σ ∘ (c • u)) = σ c • tp r J *ᵥ (σ ∘ u)) ∧ ∀ z : Fin r → n → R, tp r J *ᵥ (σ ∘ fun s => (Matrix.of fun i j => z i (s j)).det) = fun s => (Matrix.of fun i j => (J *ᵥ σ ∘ z i) (s j)).det :=
  ⟨fun c u => (congrArg (_ *ᵥ ·) (funext fun _ => map_mul σ ..)).trans (Matrix.mulVec_smul _ (σ c) (σ ∘ u)), fun z => (congrArg (_ *ᵥ ·) (funext fun _ => RingEquiv.map_det σ _)).trans (cl_t _ (σ ∘ z ·))⟩
end
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : GermWeightData p G}
theorem cl_w {n : Type} [Fintype n] {r} {ρ d : n → ℂ_[p]} {i} (u : ρ i ≠ 0) {J : G → Matrix n n ℂ_[p]} (nr : ∀ᶠ e in nhds 1, J e *ᵥ ρ = ρ) (co : ∀ z w, ρ ⬝ᵥ z = 0 → d ⬝ᵥ w = 0 → (fun e => z ⬝ᵥ J e *ᵥ w) ∈ W.C (-1)) {f : (Fin (r + 1) → n) → ℂ_[p]}
    (o : We f ρ) (a : ∀ s j k, j ≠ k → f (s ∘ Equiv.swap j k) = -f s) (b : ∀ s j, (d ⬝ᵥ fun i => f (Function.update s j i)) = 0) (y : Fin (r + 1) → n) : (fun e => ∑ s : _ → n, (∏ j, J e (y j) (s j)) * f s) ∈ W.C (-r) := by
  obtain ⟨M, hM⟩ : ∃ M : MultilinearMap ℂ_[p] (fun _ : Fin (r + 1) => n → ℂ_[p]) ℂ_[p], ∀ z, ∑ s : _ → n, (∏ j, z j (s j)) * f s = M z := ⟨∑ s, f s • (MultilinearMap.mkPiAlgebra ..).compLinearMap fun j => .proj (s j), by simp [mul_comm]⟩
  have m0 z (q : ∀ j, z j ⬝ᵥ ρ = 0) : M z = 0 := mul_left_cancel₀ u (by
    simp only [← hM, mul_sum, mul_left_comm (ρ i), o.ex _ i, mul_zero]
    refine sum_comm.trans (sum_eq_zero fun j _ => ?_)
    rw [← (j.insertNthEquiv fun _ => n).sum_comp, Fintype.sum_prod_type_right]
    exact sum_eq_zero fun s _ => .trans (.trans (sum_congr rfl fun t _ => by simp [j.prod_univ_succAbove, Function.comp_def]; ring) (mul_sum ..).symm) (mul_eq_zero_of_right ((-1) ^ j.1 * (∏ k, z (j.succAbove k) (s k)) * f (Fin.cons i s)) (q j)))
  have m1 z j k (l : j ≠ k) (q : z j = z k) : M z = 0 := CharZero.eq_neg_self_iff.1 (by
    rw [← hM, ← sum_neg_distrib, ← ((Equiv.swap j k).arrowCongr (.refl n)).sum_comp]
    exact sum_congr rfl fun s _ => (congrArg₂ _ (Fintype.prod_equiv (Equiv.swap j k) _ _ fun t => by rw [Equiv.apply_swap_eq_self q]; rfl) (a s j k l)).trans (mul_neg ..))
  obtain ⟨v, v0, v1⟩ : ∃ v : _ → _, (∀ j, ρ ⬝ᵥ v j = 0) ∧ ∀ e, (fun j => J e (y j)) = (fun j => (ρ (y j) / ρ i) • J e i) + fun j => v j ᵥ* J e :=
    ⟨fun j => Pi.single (y j) 1 - Pi.single i (ρ (y j) / ρ i), by simp [mul_div_cancel₀ _ u], fun e => by ext; simp [Matrix.sub_vecMul]⟩
  replace nr := nr.mono (q := fun e => (J e i - Pi.single i 1) ⬝ᵥ ρ = 0 ∧ ∀ j, v j ᵥ* J e ⬝ᵥ ρ = 0) fun e q => ⟨by simpa [sub_eq_zero] using! congrFun q i, fun j => by rw [← Matrix.dotProduct_mulVec, q, dotProduct_comm, v0]⟩
  simp only [hM, v1, M.map_add_univ]
  refine GermWeightData.sum fun T => GermWeightData.cg (GermWeightData.sm _ (?_ : (fun e => M (T.piecewise (fun _ => J e i) fun j => v j ᵥ* J e)) ∈ _)) (.of_forall fun e => (M.map_piecewise_smul (fun j => ρ (y j) / ρ i) _ T).symm.trans (congrArg M (funext fun j => by by_cases q : j ∈ T <;> simp [q])))
  obtain rfl | ⟨j, q⟩ := T.eq_empty_or_nonempty
  · exact GermWeightData.cg (zero_mem _) (nr.mono fun e q => (m0 _ (by simpa using q.2)).symm)
  obtain rfl | ⟨j, q, k, q', l⟩ := eq_singleton_or_nontrivial q
  · refine GermWeightData.cg (f := fun e => M (Function.update (fun j => v j ᵥ* J e) j (Pi.single i 1))) ?_ (nr.mono fun e q => .symm (sub_eq_zero.1 (((congrArg (M · - _) (piecewise_singleton ..)).trans (M.map_update_sub _ j (J e i) _).symm).trans (m0 _ fun k => by by_cases o : k = j; exacts [by rw [o, Function.update_self, q.1], by rw [Function.update_of_ne o, q.2]]))))
    convert tensor_sum_mem_weight_sum _ (fun k e => .of fun _ => Function.update (fun j => v j ᵥ* J e) j (Pi.single i 1) k) (Function.update (-1) j 0) f (fun _ => LinearMap.ker (dotProductBilin ℕ _ d)) (fun k => ⟨fun w m s => _, (b · k)⟩) y using 2
    exacts [by simp [j.sum_univ_succAbove], (hM _).symm, by
      by_cases q : k = j
      exacts [by simpa [q, Matrix.mulVec] using GermWeightData.sm _ W.ok.1, by simpa [q, Matrix.mulVec, Matrix.dotProduct_mulVec] using co _ w (v0 k) m]]
  exact GermWeightData.cg (zero_mem _) (.of_forall fun e => (m1 _ j k l (by simp [show j ∈ T from q, show k ∈ T from q'])).symm)
variable {X : Fd p W} {r} {δ : (Fin (r + 1) → _) → padicIntMvPowerSeries p X.h} {ev : Pt p X.h} {D : CharacterVariety.DerivationFamily p X.h} (dm : IsAlternatingDecomposableInKer δ X.ρ X.d)
include dm
theorem cl_l {v} (t : Tq v) : Lw W (fun e => tp _ (X.J e).1) δ D v (-r - (if IsPointOfLevel v 0 then 1 else 0 : ℕ)) := fun B u y o jo => by
    split_ifs with k
    · exact eval_sum_mem_weight_space (A := fun e => tp _ (X.J e).1) (f := fun z => u.foldr (D ·) (δ z)) (fun _ e => (X.J e).1) (fun _ _ _ => rfl) (-1) (by simp; ring) ⊤ (fun _ => ⟨fun w _ s => GermWeightData.sum fun t => GermWeightData.cg (GermWeightData.sm (w t) (X.en k s t).1) (.of_forall fun _ => mul_comm ..), fun _ => trivial⟩) y
    obtain ⟨i, b⟩ := Function.ne_iff.1 (mt (Fd.l0 t).2 k)
    simpa [tp] using cl_w b (J := fun e => (X.J e).1.map v) ((X.ad.nr t).mono fun e q => funext fun i => by simpa [RingHom.map_mulVec, ← Function.comp_assoc, show v ∘ X.σ e = v from congrArg DFunLike.coe q] using congrArg (v <| · i) (X.ke e).1) (fun _ _ a b => (X.co t a b).1)
      (f := fun s => v (u.foldr (D ·) (δ s))) (fun s => by simpa using jo.r o le_rfl (dm.1 s)) (fun s j k n => by simpa [n] using! congrArg (v <| jtL (D := D) u ·) ((dm.2 s).1 (.swap j k))) (fun s j => jo.r o le_rfl ((dm.2 s).2 j _ rfl).1) y
variable (l : IsPointOfLevel ev 0) (d : CharacterVariety.IsInvariantDerivation D)
include l d
theorem cl_0 (n : X.LayerChainCondition) (s) : ev (δ s) = 0 := by
  obtain ⟨-, i, j, n⟩ := n
  have r0 := (Fd.l0 ⟨0, l⟩).1 l
  have k x {I : Type} [Fintype I] {κ : I → _} {t : I → _} (o : ∀ i, ev (κ i) = 0) (H : ∑ i, κ i * δ (t i) = 0) : ∑ i, ev (D x (κ i)) * ev (δ (t i)) = 0 := by simpa [o, mul_comm] using congrArg (ev <| D x ·) H
  have := We.mem (δ := ev ∘ δ) (w := ev ∘ D (.proj j) ∘ X.ρ) (F := LinearMap.ker (dotProductBilin ℕ _ (ev ∘ D (.proj i) ∘ X.d))) (fun s => by
    simpa [show ∀ t, ev (X.ρ t) = 0 from congrFun r0] using k (.proj j) (fun j => by simp [show ∀ t, ev (X.ρ t) = 0 from congrFun r0]) (dm.1 s)) (fun s => k _ (congrFun (X.j1 l d 0).1) ((dm.2 s).2 0 _ rfl).1) s
  rw [(X.j1 l d _).2.2, (X.j1 l d _).2.1, (X.j1 l d _).2.1] at this
  exact (mul_eq_zero.1 ((dotProduct_smul (ev (δ s)) (X.a i ᵥ* Matrix.J _ _) (X.a j)).symm.trans this)).resolve_right n
theorem cl_1 (d0 : ∀ s, ev (δ s) = 0) (ξ : _ → ℂ_[p]) : IsAlternatingDecomposableInKer (lf X.φ 1 ξ ∘ δ) (∑ i, ξ i • X.a i) ((∑ i, ξ i • X.a i) ᵥ* Matrix.J _ _) := by
  have r0 := (Fd.l0 ⟨0, l⟩).1 l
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
theorem cl_holds : StableModuleVectorLinearAtOne := fun p _ G _ _ _ W X F n sb st => by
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
  have d0 := cl_0 dm l d n
  obtain ⟨c1, c2, c3⟩ := count_by_orders X.ad d n.1 m pv rfl ((monodromyOrbit_holds p _ _ δ D ev 1 _ rfl d l).1.1 fun u y _ o => by rw [List.length_eq_zero_iff.1 (Nat.lt_one_iff.1 o)]; exact d0 y) fun _ => cl_l dm
  exact ⟨r, δ, c, e, we, pv, dm, c1, m, c2, fun ξ _ o => o ▸ cl_1 dm l d d0 ξ, c3⟩
end ProPGrothendieck.MonodromyTensorLemmas.D
