import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part05
import Gln.ForMathlib.Compatibility.MemLp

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
variable {R S n : Type} [CommRing R] [CommRing S] [Fintype n]
theorem sl_k (c : R) (N : Matrix n n R) (a b : n → R) (s : n × n) : ∑ t : n × n, c * (N s.1 t.1 * N s.2 t.2) * wg a b t = wg (c • N *ᵥ a) (N *ᵥ b) s := by
  simp only [wg, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [mul_sum _ _ c, mul_sum _ _ c, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => by ring).trans (sum_sub_distrib ..)
theorem sl_r [IsDomain R] {ρ d : n → R} {m} {y : Fin m → Bool} {δ} (o : IsSlotTensor ρ d y δ) (j z) {I : Type} [Fintype I] {κ : I → R} {s : I → n × n} (H : ∀ w, (bif y j then d else ρ) ⬝ᵥ w = 0 → ∑ i, κ i * wg (bif y j then ρ else d) w (s i) = 0) : ∑ i, κ i * δ (Function.update z j (s i)) = 0 := by
  obtain ⟨q, q0, m⟩ := o
  have := (Submodule.span_le (p := LinearMap.ker (∑ i, κ i • LinearMap.proj (Function.update z j (s i)) : _ →ₗ[R] R))).2 (by
    rintro _ ⟨w, a, rfl⟩
    simp [← mul_prod_erase univ _ (mem_univ j), ← mul_assoc, prod_congr rfl fun k m => congrArg (wg _ (w k)) (Function.update_of_ne (ne_of_mem_erase m) _ z), ← sum_mul, H _ (a j)]
    all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))) m
  simpa [q0, mul_left_comm _ q, ← mul_sum] using this
end
theorem HasOrderAlong.r {Y I : Type} [Fintype I] {δ : Y → padicIntMvPowerSeries p h} {B i} (j : HasOrderAlong δ D B ev i) {l : List _} (o : ∀ x ∈ l, B ≤ LinearMap.ker x) (q : l.length ≤ i) {κ : I → _} {s : I → Y} (H : ∑ i, κ i * δ (s i) = 0) : ∑ i, ev (κ i) * ev (l.foldr (D ·) (δ (s i))) = 0 := by
  simpa only [map_sum, map_zero, ← j.ld o q] using! congrArg (ev <| jtL (D := D) l ·) H
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : GermWeightData p G} {X : Fd p W} {ev : Pt p X.h} {D : CharacterVariety.DerivationFamily p X.h}
theorem Fd.ke (e) : PreservesLinesSemilinearly X.ρ X.d (X.σ e) (X.J e).1 1 (X.u e) := (X.ok.2.2.2.2.2.2.2.2.1 e).1
theorem Fd.co (t : Tq ev) {z w} (a : (ev ∘ X.ρ) ⬝ᵥ z = 0) (b : (ev ∘ X.d) ⬝ᵥ w = 0) : (fun e => z ⬝ᵥ (X.J e).1.map ev *ᵥ w) ∈ W.C (-1) ∧ (fun e => z ⬝ᵥ (X.J e)⁻¹.1.map ev *ᵥ w) ∈ W.C 1 := by
  obtain ⟨c, m, rfl⟩ := (Fd.ze t w).1 b
  generalize hψ : ev.toMonoidHom.comp X.χ = ψ at m
  have o : IsOpen (ψ.ker : Set X.U.Q) := ((coneFrameCocycles_holds p G W X).2.1 ψ).2 ⟨ev, t, hψ.symm⟩ |>.elim fun n r => ψ.ker.isOpen_of_mem_nhds (g := 1) ((eventually_all.2 fun i => ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ n).comp_continuous ((continuous_apply i).comp X.ok.2.1)).eventually_eq 1).mono fun y q =>
    r y fun i => Ideal.mem_span_singleton.1 ((PadicInt.ker_toZModPow n).le ((q i).trans ((congrArg (PadicInt.toZModPow n <| ·.toAdd i) X.τ.map_one).trans (map_zero _)))))
  have wt y := X.ok.2.2.2.2.2.2.2.2.2 ⟨_, o⟩ _ y ⟨IsClopen.continuous_indicator ⟨ψ.ker.isClosed_of_isOpen o, o⟩ (continuous_and_cocycle_of_mem_Zc₂ m).1, fun _ m => Set.indicator_of_notMem m _, fun u r v n => by
    simp only [Set.indicator_of_mem, SetLike.mem_coe, show u ∈ ψ.ker from r, show v ∈ ψ.ker from n, mul_mem, (continuous_and_cocycle_of_mem_Zc₂ m).2, show ψ u = 1 from r, one_mul]⟩
  have nr := (X.ad.nr t).mono (q := fun e => (∀ y, ψ (X.α e y) = ψ y) ∧ ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ X.α e⁻¹ ∘ X.x = (X.J e).1.map ev *ᵥ (c ∘ X.x)) fun e q =>
    ⟨fun y => hψ ▸ (congrArg ev (X.s e y)).trans (DFunLike.congr_fun q _), fun c m => (X.ok.2.2.2.2.2.2.2.2.1 e).2 _ ev t.choose_spec.1 c (by rwa [q, hψ])⟩
  have K (k : G → G) v (u : ∀ y, (fun e => Set.indicator ψ.ker c (X.α (k e) y)) ∈ W.C v) (nr : ∀ᶠ e in nhds 1, ∀ y, ψ (X.α (k e) y) = ψ y) : (fun e => z ⬝ᵥ c ∘ X.α (k e) ∘ X.x) ∈ W.C v := by
    by_cases r : ev ∘ X.ρ = 0
    · exact GermWeightData.sum fun i => GermWeightData.sm _ (by simpa [hψ.symm.trans (Fd.e0 t r)] using u (X.x i))
    refine mem_of_wedgeCovector_mem (F := (W.C v).comap (LinearMap.pi fun e => (dotProductBilin _ ℕ).flip (c ∘ X.α (k e) ∘ X.x))) r (fun i => GermWeightData.cg (u (rel ![X.x i.1] ![X.x i.2])) (nr.mono fun e q => ?_)) a
    refine (Set.indicator_of_mem (s := (ψ.ker : Set _)) (a := X.α (k e) (rel ![X.x i.1] ![X.x i.2])) (show ψ (X.α (k e) (rel ![X.x i.1] ![X.x i.2])) = 1 by rw [q, ProPGrothendieck.rel, List.ofFn_succ, List.ofFn_zero, List.prod_singleton, map_mul, map_mul, map_mul, mul_right_comm (ψ _), mul_assoc, ← map_mul, ← map_mul]; simp) c).trans ((twistedCocycle_rel (continuous_and_cocycle_of_mem_Zc₂ (cocycle_comp_mulAut₃ m (X.ca _) q)).2 ..).trans (.trans ?_ (wedgeCovector_dotProduct i _).symm))
    simp [wg, X.hr, ← hψ, mul_comm]
  refine ⟨GermWeightData.cg (K _ _ (fun y => (wt y).2) (nr.mono fun e q y => (q.1 _).symm.trans (by simp))) (nr.mono fun e q => congrArg _ (q.2 c m)), GermWeightData.cg (K id _ (fun y => (wt y).1) (nr.mono fun e q => q.1)) (nr.mono fun e q => congrArg _ ?_)⟩
  rw [show c ∘ X.x = _ from .trans (funext (by simp)) (q.2 _ (cocycle_comp_mulAut₃ m (X.ca e) q.1)), Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ ev.map_zero ev.map_one, Matrix.one_mulVec]; rfl
theorem Fd.en (l : IsPointOfLevel ev 0) (i j) : (fun e => ev ((X.J e).1 i j)) ∈ W.C (-1) ∧ (fun e => ev ((X.J e)⁻¹.1 i j)) ∈ W.C 1 := by
  simpa [-Matrix.coe_units_inv] using Fd.co ⟨0, l⟩ (z := Pi.single i 1) (w := Pi.single j 1) (by rw [(Fd.l0 ⟨0, l⟩).1 l, zero_dotProduct]) (by rw [X.hd, map_comp_vecMul_J, (Fd.l0 ⟨0, l⟩).1 l, Matrix.zero_vecMul, zero_dotProduct])
theorem Fd.j1 (l : IsPointOfLevel ev 0) (d : CharacterVariety.IsInvariantDerivation D) (x) : ev ∘ X.d = 0 ∧ ev ∘ D x ∘ X.ρ = (fun i => zC p (x (X.τ (X.x i)).toAdd)) ∧ ev ∘ D x ∘ X.d = (ev ∘ D x ∘ X.ρ) ᵥ* Matrix.J _ _ := ⟨by rw [X.hd, map_comp_vecMul_J, (Fd.l0 ⟨0, l⟩).1 l, Matrix.zero_vecMul],
  funext fun i => by simp [X.hr, X.k, (d x).2, continuous_eval_smul l.1, show ∀ a, ev (th p a) = 1 by simpa using l.2], funext fun i => by rcases i with i | i <;> simp [X.hd, Matrix.J, Matrix.vecMul_fromBlocks, Matrix.vecMul_neg]⟩
theorem Fd.u1 (n : X.LayerChainCondition) (l : IsPointOfLevel ev 0) : ev ∘ X.u ∈ W.C (-2) := by
  obtain ⟨D, d, -⟩ := exists_dr_proj_eq_klD (p := p) (h := X.h)
  obtain ⟨-, i, j, n⟩ := n
  have a e i : (X.J e).1.map ev *ᵥ X.a i = ev ∘ D (.proj i ∘ₗ (X.g e⁻¹).toLinearMap) ∘ X.ρ ∧ (ev ∘ D (.proj i ∘ₗ (X.g e⁻¹).toLinearMap) ∘ X.d) ᵥ* (X.J e).1.map ev = ev (X.u e) • X.a i ᵥ* Matrix.J _ _ := by
    have s f : ev (X.σ e f) = ev f := DFunLike.congr_fun ((level_zero_iff_constantCoeff.1 (X.ad.lv l e)).trans (level_zero_iff_constantCoeff.1 l).symm) f
    have c f : ev (D (.proj i ∘ₗ (X.g e⁻¹).toLinearMap) (X.σ e f)) = ev (D (.proj i) f) := (congrArg ev (X.ad.cm d e f [_])).trans ((s _).trans (congrArg (ev <| D · f) (LinearMap.ext (by simp))))
    obtain ⟨u, v, w⟩ := X.j1 l d (.proj i)
    rw [show X.a i = _ from v.symm, ← w]
    generalize D (.proj i ∘ₗ (X.g e⁻¹).toLinearMap) = E at c
    exact ⟨funext fun t => by simpa [Matrix.mulVec, dotProduct, c, s, show ∀ t, ev (X.ρ t) = 0 from congrFun ((Fd.l0 ⟨0, l⟩).1 l), -Fintype.sum_sum_type] using congrArg (ev <| E <| · t) (X.ke e).1,
      funext fun t => by simpa [Matrix.vecMul, dotProduct, c, s, show ∀ t, ev (X.d t) = 0 from congrFun u, mul_comm, -Fintype.sum_sum_type] using congrArg (ev <| E <| · t) (X.ke e).2⟩
  have b i t : (fun e => ((X.J e).1.map ev *ᵥ X.a i) t) ∈ W.C (-1) := GermWeightData.sum fun s => GermWeightData.cg (GermWeightData.sm (X.a i s) (X.en l t s).1) (.of_forall fun _ => mul_comm ..)
  refine GermWeightData.cg (GermWeightData.sm (X.a i ᵥ* Matrix.J _ _ ⬝ᵥ X.a j)⁻¹ (GermWeightData.sum fun t => GermWeightData.mul (GermWeightData.sum fun s => GermWeightData.sm (Matrix.J _ _ s t) (b i s)) (b j t))) (.of_forall fun e => (inv_mul_eq_iff_eq_mul₀ n).2 ?_)
  rw [mul_comm, ← smul_eq_mul, ← smul_dotProduct, Function.comp, ← (a e i).2, ← Matrix.dotProduct_mulVec, (X.j1 l d _).2.2, ← (a e i).1]
  simp only [Matrix.vecMul, dotProduct, mul_comm (Matrix.J _ _ _ _)]
theorem eval_sum_mem_weight_space {S : Type} [Fintype S] {m} {A : G → Matrix (Fin m → S) (Fin m → S) _} (M : Fin m → G → Matrix S S _) (q : ∀ e s t, A e s t = ∏ j, M j e (s j) (t j)) {v} (w : Fin m → ℤ) (r : v = ∑ j, w j) {f : _ → padicIntMvPowerSeries p X.h} (T : Fin m → Set (S → ℂ_[p]))
    (H : ∀ j, (∀ v ∈ T j, ∀ s, (fun e => ∑ t, ev (M j e s t) * v t) ∈ W.C (w j)) ∧ ∀ y, (fun s => ev (f (Function.update y j s))) ∈ T j) (y) : (fun e => ∑ z, ev (A e y z * f z)) ∈ W.C v := by
  simpa only [q, r, map_mul, map_prod] using! tensor_sum_mem_weight_sum m (fun j e => (M j e).map ev) w (ev ∘ f) (.span _ <| T ·) (fun j => ⟨fun v m s => (Submodule.span_le (p := (W.C (w j)).comap (.pi fun e => .proj s ∘ₗ ((M j e).map ev).mulVecLin))).2 (fun v m => (H j).1 v m s) m,
    fun y => Submodule.subset_span ((H j).2 y)⟩) y
variable {N : Bool → G → _} (hN : ∀ b e, N b e = bif b then (X.J e).1 else (X.J e)⁻¹.1ᵀ) {m} {y : Fin m → Bool} {δ : (Fin m → _) → padicIntMvPowerSeries p X.h}
include hN
theorem sl_A (e s t) : X.A y e s t = ∏ j, (bif y j then 1 else X.u e) * (N (y j) e (s j).1 (t j).1 * N (y j) e (s j).2 (t j).2) := by
  rw [prod_mul_distrib, Fd.A, Matrix.smul_apply, smul_eq_mul, ← prod_const, prod_filter]
  exact congrArg₂ (· * ·) (prod_congr rfl fun j _ => by cases y j <;> simp) (by simp only [hN, ac, Matrix.of_apply])
theorem sl_e (b e) : (bif b then 1 else X.u e) • N b e *ᵥ (X.σ e ∘ bif b then X.ρ else X.d) = bif b then X.ρ else X.d := by
  cases b
  exacts [by simp only [hN, cond_false]; rw [← Matrix.mulVec_smul, ← (X.ke e).2, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one], by simpa [hN] using (X.ke e).1]
attribute [-simp] Bool.cond_eq_ite Nat.factorization_def WithZero.inv_exp le_max_iff lt_max_iff lt_min_iff max_lt_iff min_le_iff min_lt_iff Set.image_insert_eq Function.Embedding.coe_trans iInf_of_isEmpty iSup_of_empty' Submodule.norm_coe Circle.norm_coe Associates.mk_eq_mk_iff_associated Associates.quot_mk_eq_mk Associates.quotient_mk_eq_mk TensorProduct.congr_symm Finsupp.ofSupportFinite_coe ENNReal.edist_eq_top_iff exteriorPower.finrank_eq Rat.padicValuation_cast ContinuousLinearMap.coe_le_coe_iff stdSimplex.add_eq_one List.tfae_cons_of_mem WeakPseudoEMetricSpace.edist_self in
theorem sl_w (n : X.LayerChainCondition) (sl : IsSlotTensor X.ρ X.d y δ) (t : Tq ev) : Lw W (X.A y) δ D ev (wt y - (if IsPointOfLevel ev 0 then m else 0 : ℕ)) := fun B l z o jo => by
    split_ifs with r
    · refine eval_sum_mem_weight_space (A := X.A y) (f := fun z => l.foldr (D ·) (δ z)) (fun j e => .of fun s t => (bif y j then 1 else X.u e) * (N (y j) e s.1 t.1 * N (y j) e s.2 t.2)) (sl_A hN) (fun j => (bif y j then -1 else 1) - 1) (by simp [wt]) ⊤ (fun j => ⟨fun v _ s => GermWeightData.sum fun t => ?_, fun _ => trivial⟩) z
      simp only [mul_comm _ (v t), hN, map_mul, Matrix.of_apply]
      cases y j
      exacts [GermWeightData.sm _ (GermWeightData.mul (X.u1 n r) (GermWeightData.mul (X.en r ..).2 (X.en r ..).2)), GermWeightData.sm _ (GermWeightData.sm (ev 1) (GermWeightData.mul (X.en r ..).1 (X.en r ..).1))]
    have r0 := mt (Fd.l0 t).2 r
    refine eval_sum_mem_weight_space (A := X.A y) (f := fun z => l.foldr (D ·) (δ z)) (fun j e => .of fun s t => (bif y j then 1 else X.u e) * (N (y j) e s.1 t.1 * N (y j) e s.2 t.2)) (sl_A hN) _ (sub_zero _) (fun j => wg (ev ∘ bif y j then X.ρ else X.d) '' {w | (ev ∘ bif y j then X.d else X.ρ) ⬝ᵥ w = 0}) (fun j => ⟨?_, fun z => ?_⟩) z
    · rintro _ ⟨w, a, rfl⟩ s
      simp only [map_mul, Matrix.of_apply]
      refine GermWeightData.cg (f := fun e => wedgeCovector (ev ∘ bif y j then X.ρ else X.d) s ⬝ᵥ (N (y j) e).map ev *ᵥ w) ?_ ((X.ad.nr t).mono fun e q => .symm ((sl_k _ ((N (y j) e).map ev) ..).trans (.trans (congrArg (wg · _ s) (funext fun i => ?_)) (wedgeCovector_dotProduct ..).symm)))
      · simp only [hN]
        revert a; cases y j <;> intro a
        exacts [by simpa only [cond_false, Matrix.transpose_map, Matrix.mulVec_transpose, dotProduct_comm (wedgeCovector _ s), ← Matrix.dotProduct_mulVec] using (X.co t a (dotProduct_wedgeCovector s)).2, (X.co t (dotProduct_wedgeCovector s) a).1]
      simpa [RingHom.map_mulVec, ← Function.comp_assoc, show ev ∘ X.σ e = ev from congrArg DFunLike.coe q] using congrArg (ev <| · i) (sl_e hN (y j) e)
    obtain ⟨i, u⟩ := Function.ne_iff.1 (show ev ∘ (bif y j then X.ρ else X.d) ≠ 0 by cases y j; exacts [Fd.d0 t r0, r0])
    have dr : (bif y j then X.d else X.ρ) ⬝ᵥ (bif y j then X.ρ else X.d) = 0 := by cases y j <;> simp [-Bool.cond_eq_ite, Bool.cond_true, Bool.cond_false, dotProduct_comm X.ρ, X.hd, vecMul_J_dotProduct_eq_neg_mu, SurfaceGroupOuterActions.mu, mul_comm]
    have a := jo.r o le_rfl (sl_r sl j z (s := (i, ·)) fun w q => by simpa only [wg, mul_sub, mul_left_comm, sum_sub_distrib, dotProduct, mul_sum, mul_zero, sub_zero] using congrArg₂ (_ * · - w i * ·) q dr)
    generalize q : (bif y j then X.ρ else X.d) = ρ at u
    have b s := jo.r o le_rfl (sl_r sl j z (κ := ![ρ i, ρ s.2, -ρ s.1]) (s := ![s, (i, s.1), (i, s.2)]) fun w _ => by simp [Fin.sum_univ_three, wg, q]; ring
                                                                                                                      all_goals (first | rfl | assumption | (simp; done) | (simp_all; done) | omega | infer_instance | grind))
    exact ⟨(ev (ρ i))⁻¹ • _, (dotProduct_smul ..).trans (smul_eq_zero_of_right _ a), funext fun s => by have := b s; simp [Fin.sum_univ_three, wg] at this u ⊢; field_simp; linear_combination -this⟩
attribute [-simp] Bool.cond_eq_ite Nat.factorization_def WithZero.inv_exp le_max_iff lt_max_iff lt_min_iff max_lt_iff min_le_iff min_lt_iff Set.image_insert_eq Function.Embedding.coe_trans iInf_of_isEmpty iSup_of_empty' Submodule.norm_coe Circle.norm_coe Associates.mk_eq_mk_iff_associated Associates.quot_mk_eq_mk Associates.quotient_mk_eq_mk TensorProduct.congr_symm Finsupp.ofSupportFinite_coe ENNReal.edist_eq_top_iff exteriorPower.finrank_eq Rat.padicValuation_cast ContinuousLinearMap.coe_le_coe_iff stdSimplex.add_eq_one List.tfae_cons_of_mem WeakPseudoEMetricSpace.edist_self in
theorem sl_l (sl : IsSlotTensor X.ρ X.d y δ) : X.A y 1 *ᵥ δ = δ ∧ ∀ e e', X.A y (e * e') *ᵥ (X.σ (e * e') ∘ δ) = X.A y e *ᵥ (X.σ e ∘ (X.A y e' *ᵥ (X.σ e' ∘ δ))) := by
  have pu e (w : Fin m → _) : X.A y e *ᵥ (X.σ e ∘ fun s => ∏ j, wg (bif y j then X.ρ else X.d) (w j) (s j)) = fun s => ∏ j, wg (bif y j then X.ρ else X.d) (N (y j) e *ᵥ (X.σ e ∘ w j)) (s j) := funext fun s => by
    conv_rhs => enter [2, j]; rw [← sl_e hN (y j) e, ← sl_k]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    exact sum_congr rfl fun t _ => by simp [sl_A hN, prod_mul_distrib, wg]
  have iv e w (q : X.d ⬝ᵥ w = 0) : (X.J e)⁻¹.1 *ᵥ w = X.σ e ∘ ((X.J e⁻¹).1 *ᵥ (X.σ e⁻¹ ∘ w)) := by
    have := (X.l e e⁻¹ q).2
    rw [mul_inv_cancel, map_one, RingAut.coe_one, Function.id_comp, (X.l 1 1 q).1] at this
    conv_lhs => rw [this, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  obtain ⟨q, q0, sp⟩ := sl
  have sm {Y : Type} e (c : padicIntMvPowerSeries p X.h) (u : Y → _) : X.σ e ∘ (c • u) = X.σ e c • X.σ e ∘ u := funext fun _ => map_mul ..
  suffices X.A y 1 *ᵥ (X.σ 1 ∘ (q • δ)) = q • δ ∧ ∀ e e', X.A y (e * e') *ᵥ (X.σ (e * e') ∘ (q • δ)) = X.A y e *ᵥ (X.σ e ∘ (X.A y e' *ᵥ (X.σ e' ∘ (q • δ)))) by
    simp only [sm, Matrix.mulVec_smul] at this
    exact ⟨smul_right_injective _ q0 (by simpa using this.1), fun e e' => smul_right_injective _ ((map_ne_zero_iff _ (X.σ (e * e')).injective).2 q0) ((this.2 e e').trans (by simp))⟩
  generalize q • δ = δ at sp
  induction' sp using Submodule.span_induction with _ a u v _ _ a b c u _ a
  · obtain ⟨w, a, rfl⟩ := a
    simp only [pu]
    refine ⟨funext fun s => prod_congr rfl fun j _ => ?_, fun e e' => funext fun s => prod_congr rfl fun j _ => ?_⟩ <;> specialize a j <;> revert a <;> cases y j <;> intro a <;>
      simp only [hN, cond_false, cond_true, ← wedgeCovector_dotProduct, Matrix.mulVec_transpose, dotProduct_comm (wedgeCovector _ _), ← Matrix.dotProduct_mulVec, iv _ _ (dotProduct_wedgeCovector _)]
    · simp [(X.l 1 1 (dotProduct_wedgeCovector _)).1]
    · simp [(X.l 1 1 a).1]
    · have s e u (v : Fin X.U.g ⊕ Fin X.U.g → _) : X.σ e ∘ u ⬝ᵥ X.σ e ∘ v = X.σ e (u ⬝ᵥ v) := ((X.σ e).toRingHom.map_dotProduct ..).symm
      rw [s, s, ← Matrix.dotProduct_mulVec, iv _ (_ *ᵥ X.σ _ ∘ _) (dotProduct_mulVec_eq_zero_of_ke (σ := (X.σ _).toRingHom) (X.ke _) (dotProduct_wedgeCovector _)), s, mul_inv_rev, (X.l _ _ (dotProduct_wedgeCovector _)).2, map_mul]; rfl
    · rw [(X.l e e' a).2]
  · simp [Function.comp_def, ← Pi.zero_def]
  · simp only [show ∀ (Y : Type) e (u v : Y → _), X.σ e ∘ (u + v) = X.σ e ∘ u + X.σ e ∘ v from fun _ _ _ _ => funext fun _ => map_add .., Matrix.mulVec_add, a, b, implies_true, and_self]
  simp only [sm, Matrix.mulVec_smul, a]; simp
omit hN in
theorem sl_holds : SL := fun _ _ _ _ _ _ _ _ _ _ _ _ n sl _ => ⟨fun _ => sl_w (fun _ _ => rfl) n sl, sl_l (fun _ _ => rfl) sl⟩
end ProPGrothendieck.MonodromyTensorLemmas.D
