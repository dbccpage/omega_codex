import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.GaugeSystems.TranscendentalSubalgebra
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.PowerSeries.TranscendentalSubalgebra
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Assembly.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Layers.SplitStep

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
theorem aeval_funLeft_charpoly_eq_zero {R U I : Type} [CommRing R] [Fintype I] [DecidableEq I] (t : U → U) (z : I → U) (α : U → I → R) (W : Submodule R (U → R)) (h : ∀ c ∈ W, c ∘ t ∈ W) (g : ∀ c ∈ W, ∀ y, c y = ∑ i, α y i * c (z i)) (c) (o : c ∈ W) :
    Polynomial.aeval (LinearMap.funLeft R R t : Module.End R _) (charpoly (of fun e i => α (t (z e)) i)) c = 0 := by
  have e (P : Polynomial R) : ∀ c ∈ W, Polynomial.aeval (LinearMap.funLeft R R t : Module.End R _) P c ∈ W ∧ Polynomial.aeval (LinearMap.funLeft R R t : Module.End R _) P c ∘ z = Polynomial.aeval (of fun e i => α (t (z e)) i) P *ᵥ c ∘ z :=
    P.induction_on (fun f c o => ⟨by simpa using W.smul_mem f o, by ext1; simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]⟩) (fun P Q u v c o => ⟨by rw [map_add]; exact add_mem (u c o).1 (v c o).1, by rw [map_add, map_add, add_mulVec, ← (u c o).2, ← (v c o).2]; rfl⟩) fun n f I c o => by
      simp only [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, Polynomial.aeval_X, Module.End.mul_apply, ← mulVec_mulVec]
      rw [← show (c ∘ t) ∘ z = (of fun e i => α (t (z e)) i) *ᵥ c ∘ z from funext fun e => g c o _]
      exact I _ (h c o)
  obtain ⟨v, w⟩ := e (charpoly (of fun e i => α (t (z e)) i)) c o
  rw [aeval_self_charpoly, zero_mulVec] at w
  exact funext fun y => (g _ v y).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun w i))
set_option maxHeartbeats 800000 in
theorem double_weight_good_point_of (tr : LogTranscendentalOverBounded) (dg : BoundedDegreeOfFiniteRank) (mm : MM) (cs : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (s t : MulAut Y.Q) U α β x a, IsOpenCharacteristicSubgroup U → Continuous t → IsWeightPlane (p := p) (.single s 1) (.single t 1) α β U x a → (∃ N, IsUnipotentLogarithm U t N) → A.ShiftsPlane U x a t) : DoubleWeightGoodPoint := by
  intro p hp Y G s q U mo ju sm ss hm sn fl cr t κ x a k0 tq
  obtain ⟨G', K, ag, sG, tG, nt, fx, kf⟩ := exists_normalized_subgroup_fixing_Kf p Y G s q U mo ju sm ss hm sn fl cr t κ _ x a tq
  have op : IsOpen (U : Set Y.Q) := cr.1
  have su : ∀ k ∈ (Finsupp.single s (1 : ℂ_[p])).support ∪ (Finsupp.single t (1 : ℂ_[p])).support, k ∈ G' := by simp [sG, tG]
  have al := fun T (h : P.ForallWeightPlanes T) => ag (fun p _ Q _ _ _ G => ∀ (e f : MulAut Q →₀ ℂ_[p]) (U : Subgroup Q), (∀ k ∈ e.support ∪ f.support, k ∈ G) → IsOpen (U : Set Q) → ∀ α β x a, α ≠ 0 → IsWeightPlane e f α β U x a → T p Q G e f α β U x a) h _ _ U su op κ _ x a k0 tq.1
  have H := ag _ (ad_k nodalCurveReduction_holds₇)
  have cG : ∀ k ∈ G', Continuous k := ag (fun _ _ _ _ _ _ G => ∀ k ∈ G, Continuous k) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s _ ⟨g, e⟩ => e ▸ (s g).1
  obtain ⟨ς, sf⟩ := cs p Y s t U _ _ x a cr (cG t tG) tq.1 tq.2.1
  have kU : ∀ k ∈ G', ∀ y ∈ U, k y ∈ U := fun k m y o => cr.2 k (cG k m) y o
  obtain ⟨pp, h, z, χ, u⟩ := ag (fun p _ Q _ _ _ _ => ProP p Q ∧ ∀ U : Subgroup Q, IsOpen (U : Set Q) → ∃ (h : _) (z : _ → U) (χ : _ →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter z χ) (fun p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 _ _ _ _ _ _ _ _ => ⟨h2, universalStatement_holds p Q g a b G h1 h2 h3 h4 h5⟩) |>.imp_right (· U op)
  obtain ⟨ev, e1, gp⟩ := al _ exists_character_Go K kf h z χ u
  obtain ⟨t', ht'⟩ : ∃ t' : U →* U, ∀ y, (t' y).1 = t y := ⟨(t.toMonoidHom.comp U.subtype).codRestrict U fun y => kU t tG y y.2, fun _ => rfl⟩
  have ct : Continuous t' := continuous_induced_rng.2 (((cG t tG).comp continuous_subtype_val).congr fun y => (ht' y).symm)
  choose α f1 _ using exists_foxVector Y.odd pp u
  let I := RingHom.ker (constantCoeff.comp (ev 1))
  have := (RingHom.kerLift_injective (constantCoeff.comp (ev 1))).isDomain
  have := algebraRat.charZero (Polynomial ℂ_[p]⟦X⟧)
  have := (RingHom.kerLift (constantCoeff.comp (ev 1))).charZero
  obtain ⟨d, d0, hd⟩ := exists_dvd_separable_pow_after_localization ((charpoly_monic (of fun e => α (t' (z e)))).map (Ideal.Quotient.mk I)).ne_zero
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨ψ, hψ, ψ1, ψx, gk, tf, go⟩ := gp d fun o => d0 (Ideal.Quotient.eq_zero_iff_mem.2 o)
  obtain ⟨e1, e2⟩ := e1 ψ hψ
  obtain ⟨A, a1, a2, a3, a4, ⟨m, a5⟩, a6⟩ := al _ (exists_transcendental_derivative_stable_subalgebra tr) (fun y => (tq.2.2.1 y 0).1) ψ hψ h z χ _ u e2 e1
  obtain ⟨N, fg⟩ := al _ Fg_comap_Fk K kf
  obtain ⟨r, ba⟩ := al _ ba_holds₂
  obtain ⟨b, μ, B, -, -, ba, -⟩ := ba ψ hψ
  replace fg := fg ψ hψ ψx r b μ B ba
  have mm := al _ mm ψ hψ ψ1
  obtain ⟨⟨hx, -, sx, tx, -, ha⟩, -⟩ := tq
  replace ha := fun n => ha n _ rfl
  have pq := fun c => coeff_planeCocycle_polynomial (x := x) (a := a) (c := c) hψ op fun O o => (H.2 O o).1
  obtain ⟨T1, T2⟩ := ax_ad_eq_de H op su pq ba _ rfl
  have li := ba.1.fintypeLinearCombination_injective
  have lr := (Fintype.range_linearCombination _ b).trans ba.2.1
  generalize Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) b = l at T1 T2 li lr fg
  replace T2 : ∀ v, ActsOnCoefficients (lw (.single t 1)) (l v) (aw ∘ l v - l (de κ (2 * κ) μ B 0 v)) := fun v => by simpa [ad] using (T2 0 v).ac
  have l1 : ∀ k : MulAut Y.Q, lw (p := p) (.single k 1) = lg k := fun k => funext fun f => by simp [lw]
  have zl (v) : l v ∈ PlaneCocycles (PlaneCharacter x a ψ) := lr.le ⟨v, rfl⟩
  have iv {f : Y.Q → ℂ_[p]} (o : IsZeroExtendedHom U f) (y w : U) : f (y * w⁻¹ : U) = f y - f w := eq_sub_of_add_eq (by simpa using (o.2.2 _ (y * w⁻¹).2 _ w.2).symm)
  have mu (y w) : PlaneCharacter x a ψ (y * w) = PlaneCharacter x a ψ y * PlaneCharacter x a ψ w := by rw [← e1, ← e1, ← e1, map_mul, map_mul]
  have xt' (y : U) : x (t' y) = x y := (ht' y).symm ▸ (sf y y.2).1
  have ψt (y : U) : ψ (t' y) = ψ y := by rw [← inv_mul_cancel_right (t' y) y, map_mul, ψx _ (by rw [iv hx, xt', sub_self]), one_mul]
  obtain ⟨σ, sh⟩ := exists_isVariableShift (-ς)
  have σE (y : U) : σ (PlaneCharacter x a ψ (t' y)) = PlaneCharacter x a ψ y := gc_z fun j => by
    have := (sh j (PlaneCharacter x a ψ (t' y))).sub (X_pow_dvd_Ex_sub_taylor_sum (x := x) (a := a) (t := ψ) (-ς) (t' y) j)
    rwa [sub_sub_sub_cancel_right, show PlaneCharacter x (fun y => a y + .C (-ς * x y)) ψ (t' y) = PlaneCharacter x a ψ y by simp [PlaneCharacter, ψt, xt', show a (t' y) = _ from (ht' y).symm ▸ (sf y y.2).2]] at this
  have cf' {c w : U → PolynomialPowerSeries ℂ_[p]⟦X⟧} {j} (o : ∀ y, X ^ (j + 1) ∣ c y - w y) (i n) : cf i n j ∘ c = cf i n j ∘ w := funext fun y => sub_eq_zero.1 (polynomialPowerSeries_coeff_sub.symm.trans (gc_x.1 (o y) i n j j.lt_succ_self))
  have cC : IsAdicallyClosed {c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧ | Continuous c} := fun c o => continuous_iff_continuous_cf.2 fun i n j => let ⟨w, a, b⟩ := o (j + 1); cf' b i n ▸ continuous_iff_continuous_cf.1 a i n j
  have zc : IsAdicallyClosed (PlaneCocycles (PlaneCharacter x a ψ) : Set (U → PolynomialPowerSeries ℂ_[p]⟦X⟧)) := fun c o => mem_planeCocycles_iff.2 ⟨cC c fun n => (o n).imp fun w v => ⟨(mem_planeCocycles_iff.1 v.1).1, v.2⟩, fun y w => gc_z fun n => let ⟨c', v, b⟩ := o n; by
    convert ((b (y * w)).sub (b y)).sub ((b w).mul_left (PlaneCharacter x a ψ y)) using 1; rw [(mem_planeCocycles_iff.1 v).2]; ring⟩
  have zT : ∀ c ∈ PlaneCocycles (PlaneCharacter x a ψ), σ ∘ c ∘ t' ∈ PlaneCocycles (PlaneCharacter x a ψ) := fun c o => mem_planeCocycles_iff.2 ⟨shift_comp_mem_of_isAdicallyClosed sh (W := ⟨⟨⟨{c | Continuous c}, Continuous.add⟩, continuous_const⟩, fun r c o => continuous_iff_continuous_cf.2 fun i n j => by simpa [Function.comp_def] using (continuous_iff_continuous_cf.1 o i n j).const_mul r⟩) cC
    (fun c o => (continuous_const.mul (continuous_iff_continuous_cf.2 fun i n j => by simp only [Function.comp_def, cf_dw_eq_succ_mul]; fun_prop)).comp o) ((mem_planeCocycles_iff.1 o).1.comp ct), fun y w => by simp [(mem_planeCocycles_iff.1 o).2, σE]⟩
  let φ : SurfacePowerSeriesRing p h →+* A := (Polynomial.constantCoeff.comp (constantCoeff.comp (ev ψ))).codRestrict A fun f => by simpa using a4 f 0 0
  let k₀ : PolynomialPowerSeries ℂ_[p]⟦X⟧ →+* PolynomialPowerSeries ℂ_[p]⟦X⟧ := C.comp constantCoeff
  have c₀ : Continuous k₀ := continuous_iff_continuous_cf.2 fun i n j => by cases j; exacts [(continuous_cf₂ i n 0).congr fun f => by simp [k₀, cf], (continuous_const (y := 0)).congr fun f => by simp [k₀, cf, coeff_C]]
  have lf (f) : constantCoeff (ev ψ f) = .C (φ f).1 := Polynomial.ext fun n => by
    cases n with
    | zero => simp [φ]
    | succ n => exact PowerSeries.ext fun i => by simpa [cf] using show cf i (n + 1) 0 (ev ψ f) = 0 from mem_of_isClosed_of_character_values (ub_of_uv pp u) (e := (kc i (n + 1) 0).toAddMonoidHom.comp (ev ψ).toAddMonoidHom) ((continuous_cf₂ ..).comp e2) ⊥ isClosed_singleton (fun y => show cf i (n + 1) 0 (ev ψ (χ y)) = 0 by simp [e1, cf_Ex_eq, Polynomial.coeff_one]) f
  obtain ⟨P, M, p1, p2, Q, p3⟩ := hd A (Ideal.Quotient.lift I φ fun f o => Subtype.ext (Polynomial.C_eq_zero.1 ((lf f).symm.trans (by simpa using tf f 0 (by simpa using RingHom.mem_ker.1 o))))) (by
    obtain ⟨f, e⟩ := (isUnit_iff_constantCoeff.2 (Ne.isUnit (show constantCoeff (φ d).1 ≠ 0 by simpa [lf] using gk))).exists_left_inv
    exact .of_mul_eq_one_right ⟨f, a3 f (.of_mul (y := (φ d).1) (mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul_eq_one e)) (isAlgebraic_algebraMap (φ d)) (by rw [mul_comm, e]; exact isAlgebraic_one))⟩ (Subtype.ext e))
  have E1 : PlaneCharacter x a ψ - 1 ∈ PlaneCocycles (PlaneCharacter x a ψ) := mem_planeCocycles_iff.2 ⟨((e2.comp u.2.2.1).congr e1).sub continuous_const, fun y w => by simp [mu]; ring⟩
  obtain ⟨y₀, w, hw⟩ : ∃ y w, w * (PlaneCharacter x a ψ y - 1) = 1 := (DFunLike.ne_iff.1 ψ1).imp fun y o => (isUnit_iff_constantCoeff.2 (l2_c ψ y ▸ (isUnit_iff_constantCoeff.2 (Ne.isUnit (by
    rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_smul_rescale_exp]; simpa [sub_eq_zero] using o))).map Polynomial.C)).exists_left_inv
  have sp {c} : c ∈ Submodule.span (PolynomialPowerSeries ℂ_[p]⟦X⟧) {PlaneCharacter x a ψ - 1} ↔ (c y₀ * w) • (PlaneCharacter x a ψ - 1) = c := Submodule.mem_span_singleton.trans ⟨by rintro ⟨f, rfl⟩; simp [mul_comm _ w, mul_left_comm w, hw], fun o => ⟨_, o⟩⟩
  let F : ℕ → Submodule (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧) := fun n => if n = 1 then .span _ {PlaneCharacter x a ψ - 1} else WordKilledCocycles K (PlaneCharacter x a ψ) (n - 1)
  have xk {k} (m : ∀ y, k y ∈ U ↔ y ∈ U) {k' : U → U} (e : ∀ y, (k' y).1 = k y) (c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧) (i n j) : xt i n j (c ∘ k') = xt i n j c ∘ (k : MulAut Y.Q) := funext fun y => (em (y ∈ U)).elim
    (fun o => (extendByZero_apply_coe₂ i n j ⟨y, o⟩).trans ((extendByZero_apply_coe₂ (c := c) i n j (k' ⟨y, o⟩)).symm.trans (congrArg (xt i n j c) (e ⟨y, o⟩)))) fun o => (extendByZero_apply_of_not_mem₂ i n j o).trans (extendByZero_apply_of_not_mem₂ i n j (mt (m y).1 o)).symm
  choose T hT using exists_relations_Fk (p := p) kf.1
  obtain ⟨J, ε, hε⟩ := transcendental_subalgebra_derivative (t := t') (α := κ) (β := 2 * κ) (μ := μ) (B := B) sh l li lr zc (fun c o => mem_planeCocycles_iff.2 ⟨continuous_iff_continuous_cf.2 fun i n j => by simpa [Function.comp_def] using continuous_iff_continuous_cf.1 (mem_planeCocycles_iff.1 o).1 i n (j + 1),
      fun y w => mul_left_cancel₀ X_ne_zero (by simpa [mul_add, mul_left_comm] using (mem_planeCocycles_iff.1 o).2 y w)⟩) zT (fun v y => (tendsto_inv_pow_smul_sub_of_ac_lg H tG (pq _ (zl v)) (l1 t ▸ T2 v) y (fun i => t'^[p ^ i] y) fun i => (p ^ i).rec rfl fun n I => by
        rw [Function.iterate_succ_apply', ht', I, pow_succ']; rfl).congr fun i => by rw [show ∀ c, (tu t' ^ p ^ i) c = c ∘ t'^[p ^ i] from (p ^ i).rec (fun _ => rfl) fun n I c => by rw [pow_succ', Module.End.mul_apply, I]; rfl]; rfl)
    a1 a2 a3 p1 p2 (N := M) (fun c o y => by
      have v := aeval_funLeft_charpoly_eq_zero t' z (fun y i => k₀.comp (ev ψ) (α y i)) (ContinuousTwistedCocycles ((k₀.comp (ev ψ)).toMonoidHom.comp χ)) (fun c o => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 o).1.comp ct, fun y w => by
        rw [Function.comp, map_mul, (mem_Zc_iff_continuous_cocycle.1 o).2]; exact congrArg (c (t' y) + · * c (t' w)) (show k₀ (ev ψ (χ (t' y))) = k₀ (ev ψ (χ y)) by simp [e1, k₀, PlaneCharacter, ψt, xt'])⟩) (fun c o y => f1 y _ _ (c₀.comp e2) c o) (k₀ ∘ c)
        (mem_Zc_iff_continuous_cocycle.2 ⟨c₀.comp (mem_planeCocycles_iff.1 o).1, fun y w => show k₀ _ = k₀ _ + k₀ (ev ψ (χ y)) * k₀ _ by rw [(mem_planeCocycles_iff.1 o).2, e1, map_add, map_mul]⟩)
      rw [p3, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, show (((cc.comp A.val.toRingHom).comp (Ideal.Quotient.lift I φ _)).comp (Ideal.Quotient.mk I)) = k₀.comp (ev ψ) from RingHom.ext fun f => (congrArg C (lf f)).symm, ← charpoly_map, mul_comm, map_mul, Module.End.mul_apply]
      refine dvd_linearMap_apply _ (fun y => ?_) y
      have := dvd_linearMap_apply (Polynomial.aeval (tu t') (charpoly (of fun e i => k₀.comp (ev ψ) (α (t' (z e)) i)))) (c := c - k₀ ∘ c) (fun y => X_dvd_iff.2 (by simp [k₀])) y
      rwa [map_sub, v, sub_zero] at this)
    a5 F fun n => by
      by_cases o : n = 1 <;> simp only [F, o, if_true, if_false]
      · exact ⟨fun c v => sp.2 (funext fun y => gc_z fun n => let ⟨c', v, b⟩ := v n; by convert ((b y₀).mul_right (w * (PlaneCharacter x a ψ y - 1))).sub (b y) using 1; rw [← congrFun (sp.1 v) y]; simp; ring),
          fun c v => Submodule.mem_span_singleton.2 ⟨σ (c y₀ * w), funext fun y => by simp [← congrFun (sp.1 v) (t' y), σE]⟩, fun v => (v rfl).elim⟩
      have cl : IsAdicallyClosed {c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧ | ∀ i m j, xt i m j c ∈ Fn p K (n - 1)} := fun c v i m j => (v (j + 1)).elim fun w o => Set.mem_of_eq_of_mem ((extendByZero_eq_extend i m j).trans ((congrArg (Function.extend Subtype.val · (0 : Y.Q → ℂ_[p])) (cf' o.2 i m)).trans (extendByZero_eq_extend i m j).symm)) (o.1 i m j)
      refine ⟨fun c v => (mem_Fk_iff kf.1).2 ⟨zc c fun n => (v n).imp fun w u => ⟨((mem_Fk_iff kf.1).1 u.1).1, u.2⟩, cl c fun n => (v n).imp fun w u => ⟨((mem_Fk_iff kf.1).1 u.1).2, u.2⟩⟩, fun c v => (mem_Fk_iff kf.1).2 ⟨zT c ((mem_Fk_iff kf.1).1 v).1,
        shift_comp_mem_of_isAdicallyClosed sh (W := ⟨⟨⟨{c | ∀ i m j, xt i m j c ∈ Fn p K (n - 1)}, fun a b i m j => by rw [map_add]; exact add_mem (a i m j) (b i m j)⟩, fun i m j => by rw [map_zero]; exact zero_mem _⟩, fun r c a i m j => by rw [map_smul]; exact Submodule.smul_mem _ r (a i m j)⟩) cl
          (fun c a i m j => xt_aw_comp_mem (S := fun _ => Fn p K (n - 1)) fun _ _ => a ..) fun i m j => Set.mem_of_eq_of_mem (xk (fun y => ⟨fun o => by simpa using kU _ (inv_mem tG) _ o, kU t tG y⟩) ht' c i m j) (normality_property nt (((mem_Fk_iff kf.1).1 v).2 i m j))⟩,
        fun _ v c => ⟨(fg.2.2.2.2 _).2.1 v c, (a6 _ _ (zl v) ((hT ..).1 c).2).imp fun f e => ⟨e.1, Submodule.span_mono (by exact fun c u => ⟨u.1, (hT ..).2 ⟨u.1, u.2.1⟩, u.2.2⟩) e.2⟩⟩⟩
  obtain ⟨x₀, h0⟩ := lr.ge E1
  have cb {k} (m : k ∈ G') {c'} (o : ActsOnCoefficients (lw (.single k 1)) (l x₀) c') (y : U) {η : Polynomial ℂ_[p]} (e : ∀ n, η.coeff n = lw (.single k 1) (fun y => (a y).coeff n) y) : c' y = SO.P.lm (lw (.single k 1) x y, η) * PlaneCharacter x a ψ y := by
    rw [l1] at o e ⊢
    let f : ℕ → U := fun i => ⟨_, kU _ (pow_mem m (p ^ i)) _ y.2⟩
    refine tendsto_nhds_unique (tendsto_inv_pow_smul_sub_of_ac_lg H m (pq _ (zl _)) o y f fun _ => rfl) (((tendsto_inv_smul_Ex_sub_one (x := x) (A := a) (t := ψ) (u := fun i => f i * y⁻¹) (r := fun i => (p : ℂ_[p]) ^ i) (η := η) (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one)) (fun _ => pow_ne_zero _ (NeZero.ne _))
      ((ad_ev H m (isOpen_map_ker_of_finiteOrderCharacter op hψ) y).mono fun i ⟨w, v, e⟩ => (show w = f i * y⁻¹ from Subtype.ext e) ▸ v) ((ad_tend H m (pq_of_ho H op hx) y).congr fun i => by rw [iv hx]) fun n => by rw [e n]; exact (ad_tend H m (pq_of_ho H op (ha n).1) y).congr fun i => by rw [iv (ha n).1]).mul_const (PlaneCharacter x a ψ y)).congr fun i => ?_)
    rw [h0, smul_mul_assoc, sub_mul, ← mu]; simp
  have x1 : (fun b => D0 κ (2 * κ) (x₀ b) + μ b • x₀ b) = 0 := li ((map_zero l).symm ▸ funext fun y => by
    simpa [h0, gt_01, sx, ← (derivations_planeCharacter y).1] using cb sG (T1 x₀).ac y (η := (2 * κ) • a y + (a y).derivative) fun n => by simp [(ha n).2.2])
  have x2 : de κ (2 * κ) μ B 0 x₀ = 0 := li ((map_zero l).symm ▸ funext fun y => by
    simpa [h0, gt_w1, tx, ← (derivations_planeCharacter (α := 0) (β := 0) y).2] using cb tG (T2 x₀) y (η := .C (x y)) fun n => by rw [(ha n).2.1, Polynomial.coeff_C]; split_ifs <;> rfl)
  have F1 : (F 1).comap l = .span _ {x₀} := by rw [show F 1 = _ from if_pos rfl, ← h0, ← Set.image_singleton, ← Submodule.map_span, Submodule.comap_map_eq_of_injective li]
  have F2 : F 1 ≤ WordKilledCocycles K (PlaneCharacter x a ψ) 1 := (if_pos rfl).le.trans ((Submodule.span_singleton_le_iff_mem ..).2 ((mem_Fk_iff kf.1).2 ⟨E1, fun i m j => mem_differenceFiltration_succ.2 fun k o => sub_eq_zero.2 ((xk (kf.1 k o) (k' := fun y => ⟨_, (kf.1 k o y).2 y.2⟩) (fun _ => rfl) _ i m j).symm.trans (congrArg _ (funext fun y => by
    have : ψ ⟨_, (kf.1 k o y).2 y.2⟩ = ψ y := by rw [← inv_mul_cancel_right ⟨_, _⟩ y, map_mul, ψx _ (by rw [iv hx]; exact sub_eq_zero.2 (fx k o y y.2).1), one_mul]
    simp [PlaneCharacter, this, fx k o y y.2])))⟩))
  obtain ⟨g0, g1, g2, -, g4⟩ := fg
  obtain ⟨ν, g, B', ⟨_, i0⟩, gu, mr, tb, rfl, gx⟩ := gt_of dg _ κ 0 r k0 μ B (N + 1) (fun n => (F n).comap l) J _ ε x₀ ⟨g0, top_unique (g1.ge.trans (g2 N.le_succ)), monotone_nat_of_le_succ fun
      | 0 => g0.le.trans bot_le
      | 1 => Submodule.comap_mono F2
      | n + 2 => g2 (n + 1).le_succ, fun _ => .inl rfl, fun
      | 0 => ⟨(g4 0).1, (g4 0).2.1, (g4 0).2.2.1, fun v o => (g4 0).2.2.2 v (F2 o)⟩
      | 1 => ⟨fun v => ⟨fun f f0 o => sp.2 (smul_right_injective _ f0 (by simpa [mul_smul] using sp.1 o)), fun o => F1.ge (let ⟨f, e⟩ := Submodule.mem_span_singleton.1 (F1.le o); Submodule.mem_span_singleton.2 ⟨a0 κ (2 * κ) f, funext fun b => by
          have := congrFun x1 b; simp only [← e, ← a0_eq_D0, Pi.smul_apply, smul_eq_mul, a0_mul₂, ← mul_smul_comm, Pi.zero_apply] at this ⊢; linear_combination (-f) * this⟩)⟩,
        fun v o => F1.ge (let ⟨f, e⟩ := Submodule.mem_span_singleton.1 (F1.le o); Submodule.mem_span_singleton.2 ⟨aw f, funext fun b => by
          have := congrFun x2 b; simp only [← e, de, if_true, mulVec_smul, Pi.add_apply, ← aw_eq_X_mul_dw, Pi.smul_apply, smul_eq_mul, aw_mul, Pi.zero_apply] at this ⊢; linear_combination (-f) * this⟩), (g4 0).2.2.1, fun v o => (g0.le.trans bot_le) ((g4 0).2.2.2 v o)⟩
      | n + 2 => g4 (n + 1)⟩ (fun n => by
      obtain ⟨S, s1, s2⟩ : ∃ S, F n ⊓ S = ⊥ ∧ PlaneCocycles (PlaneCharacter x a ψ) ≤ F n ⊔ S ∧ F n ≤ PlaneCocycles (PlaneCharacter x a ψ) := by
        by_cases o : n = 1 <;> simp only [F, o, if_true, if_false]
        · exact ⟨LinearMap.ker (.proj y₀), bot_unique fun c v => (sp.1 v.1).symm.trans (by simp [show c y₀ = 0 from v.2]), fun c _ => Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton.2 ⟨c y₀ * w, rfl⟩, _, by simp [mul_assoc, hw], add_sub_cancel ..⟩, (Submodule.span_singleton_le_iff_mem ..).2 E1⟩
        exact (go _).imp fun S v => ⟨v.1, v.2.ge, le_sup_left.trans v.2.le⟩
      exact ⟨S.comap l, disjoint_iff.2 (by rw [← Submodule.comap_inf, s1]; exact LinearMap.ker_eq_bot.2 li), codisjoint_iff_le_sup.2 fun v _ => by
        obtain ⟨c, c1, c', c2, e⟩ := Submodule.mem_sup.1 (s2.1 (zl v))
        obtain ⟨c, rfl⟩ := lr.ge (s2.2 c1)
        exact Submodule.mem_sup.2 ⟨c, c1, v - c, show _ ∈ S by rwa [map_sub, ← e, add_sub_cancel_left], add_sub_cancel ..⟩⟩) Subtype.val_injective hε F1 (fun o => by simpa [← congrFun h0 y₀, o] using (show w * (PlaneCharacter x a ψ - 1) y₀ = 1 from hw)) (congrFun x1) x2
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0.ne'
  have lc : Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) (fun i => l (g *ᵥ Pi.single i 1)) = l ∘ₗ g.mulVecLin := LinearMap.pi_ext' fun i => LinearMap.ext_ring (by simp)
  suffices Ba (.single s 1) (.single t 1) κ (2 * κ) (PlaneCharacter x a ψ) (fun i => l (g *ᵥ Pi.single i 1)) ν B' from ⟨ψ, hψ, ψ1, ψx, r, _, ν, B', this, (congrArg l (funext fun b => by simpa using gx b)).trans h0, tb, mm _ _ _ _ this _⟩
  refine ⟨linearIndependent_iff_injective_fintypeLinearCombination.2 (by rw [lc]; exact li.comp (mulVec_injective_of_isUnit gu)), by rw [← Fintype.range_linearCombination, lc, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 gu)), lr], fun i => ⟨?_, ?_⟩⟩
  · have := (T1 (g *ᵥ Pi.single i 1)).ac
    rw [IntertwinesOperatorPairs.th mr.1, show (fun b => D0 κ (2 * κ) ((Pi.single i 1 : Fin (r + 1) → PolynomialPowerSeries ℂ_[p]⟦X⟧) b) + ν b • (Pi.single i 1 : Fin (r + 1) → PolynomialPowerSeries ℂ_[p]⟦X⟧) b) = ν i • Pi.single i 1 from funext fun b => by by_cases o : b = i <;> simp [o, ← a0_eq_D0, gt_01],
      mulVec_smul, l.map_smul_of_tower] at this
    exact fun a n j y => this a n j y
  have := T2 (g *ᵥ Pi.single i 1)
  rw [mr.de, show de κ (2 * κ) ν B' 0 (Pi.single i 1) = (B' · i) from funext fun b => by by_cases o : b = i <;> simp [de, o, ← aw_eq_X_mul_dw, gt_w1], show l (g *ᵥ (B' · i)) = _ from (LinearMap.congr_fun lc _).symm, Fintype.linearCombination_apply] at this
  exact fun a n j y => this a n j y
end ProPGrothendieck.SO.A.U
