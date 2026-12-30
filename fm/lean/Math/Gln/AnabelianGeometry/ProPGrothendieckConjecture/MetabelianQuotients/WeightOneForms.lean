import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.PuncturedCurveGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Main

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.CrossedProductTowers (LogFormPullbackAt WeightOneHomomorphisms ArithSemidirectProduct₂)
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]

theorem logFormPullbackAt_map {K K' Γ Γ' : Type} [Field K] [Field K'] [Algebra (Qb p) K] [Algebra (Qb p) K'] (j : K →+* K')
    (hj : ∀ s : Qb p, j (algebraMap (Qb p) K s) = algebraMap (Qb p) K' s) {x g : K} {a : Γ → K → K}
    {a' : Γ' → K' → K'} {Q : Set Γ} {Q' : Set Γ'} (pr : Γ' → Γ) (hQ : ∀ d, pr d ∈ Q)
    (ha : ∀ d z, j (a (pr d) z) = a' d (j z)) {h : ℕ} {c : Fin h → ℂ_[p]} {P : Γ → Fin h → ℤ_[p]}
    (H : LogFormPullbackAt p x a Q c P ![1] ![g]) : LogFormPullbackAt p (j x) a' Q' c (fun d => P (pr d)) ![1] ![j g] := by
  intro n G io q L x0 F hL D h1 h2 h3 h4 h5
  obtain ⟨T, hT, h5⟩ := h5
  obtain ⟨g1, g2⟩ := H n G (io.comp j) (fun σ => pr (q σ)) L x0 F hL D
    (fun s => by rw [RingHom.comp_apply, hj, h1]) h2 h3 h4
    ⟨T, hT, fun σ hσ => ⟨hQ _, fun z => by
      rw [RingHom.comp_apply, RingHom.comp_apply, ha, (h5 σ hσ).2]⟩⟩
  refine ⟨g1, fun k => ?_⟩
  rw [g2 k]
  simp

omit [FiniteDimensional (RatFunc (Qb p)) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] in
theorem hasAssociatedForm_unique (hP : PointsAndDerivationsExist p M) {h : ℕ} {c : Fin h → ℂ_[p]} {P : GaM M → Fin h → ℤ_[p]} {g g' : M}
    (H : HasAssociatedForm p c P g) (H' : HasAssociatedForm p c P g') : g = g' := by
  obtain ⟨⟨n, G, io, h1, h2, h3⟩, hP⟩ := hP
  obtain ⟨⟨q, hq⟩, k2, k3⟩ := hP n G io h1 h2 h3
  obtain ⟨L, x0, F, hL, D, hD, hB⟩ := k2 {algebraMap M _ (xM p M)}
  have hx := hB _ (Finset.mem_singleton_self _)
  obtain ⟨k, hk⟩ := (k3 L x0 F hL D hD hx).1
  have hq' := CrossedProductTowers.OM.gaussField_ev_mono hq (Q2 := fun σ => q σ ∈ (Set.univ : Set (GaM M)) ∧ ∀ z, σ.1 (io z) = io (q σ z))
    fun σ h => ⟨trivial, h⟩
  have e := ((H n G io q L x0 F hL D h1 h2 hx hD hq').2 k).symm.trans ((H' n G io q L x0 F hL D h1 h2 hx hD hq').2 k)
  have e2 := mul_right_cancel₀ hk e
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul] at e2
  exact (algebraMap M _).injective (io.injective e2)

theorem map_mem_WW_zero {L : Type} [Field L] [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
    [Algebra (Qb p) L] [IsScalarTower (Qb p) (RatFunc (Qb p)) L] (f : L →ₐ[RatFunc (Qb p)] M) (g : L)
    (hg : g ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L)) : f g ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) M) := by
  let _ : Algebra L M := f.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc (Qb p)) L M := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have : IsScalarTower (Qb p) L M := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) L,
      ← IsScalarTower.algebraMap_apply (RatFunc (Qb p)) L M]
  have : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite (RatFunc (Qb p)) L M
  have h := FunctionFieldAdelesRiemannRoch.conormProperties_holds₂ (Qb p) L M g (algebraMap (RatFunc (Qb p)) L RatFunc.X)
  rw [← IsScalarTower.algebraMap_apply, FunctionFieldAdelesRiemannRoch.dx_algebraMap_ratFunc_X, FunctionFieldAdelesRiemannRoch.dx_algebraMap_ratFunc_X, mul_one, mul_one] at h
  exact h.1 hg

theorem additive_eq_zero_on_cyclic_closure_of_isConj {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {w : F → ℂ_[p]} (hc : Continuous w)
    (ha : ∀ v v', w (v * v') = w v + w v') {y y' v : F} (hy : w y = 0) (hj : IsConj y y') (hv : v ∈ ProcyclicUniformWeights.Cyc y') : w v = 0 := by
  let φ : F →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun v => Multiplicative.ofAdd (w v)) fun a b => by rw [ha]; rfl
  have h1 : φ y' = 1 := by
    have := isConj_iff_eq.1 (φ.map_isConj hj)
    rw [← this]; exact hy
  have h2 : ProcyclicUniformWeights.Cyc y' ≤ φ.ker := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h1)
    (isClosed_eq (g := fun _ => (0 : ℂ_[p])) hc continuous_const)
  exact h2 hv

theorem weight_one_hom_form_unique {Y : L0.Ctx p} {A : L0.Arith Y} {b : Fin Y.n → Place (Qb p) M} {S1 S : Finset (Place (Qb p) M)}
    {π : GaM M →* Y.F} {ε : ℕ → Qb p} {s : A.G1 →* RingAut (AlgebraicClosure M)}
    (hπ : CurveSurfaceGroup.Grp p S1 π) (hC : CurveSurfaceGroup.IsCuspGeneratorFamily p ε S1 π b Y.x) (hs : CurveSurfaceGroup.Sec p M s) (hj : CurveSurfaceGroup.IsConjugationAction₂ p s π A.ρ1)
    (T : CrossedProductTowers.Pre A) (κ : T.KK →+* AlgebraicClosure M) (hF : T.Full)
    (t1 : ∀ r : RatFunc (Qb p), κ (algebraMap (RatFunc (Qb p)) T.KK r) =
        algebraMap M (AlgebraicClosure M) (algebraMap (RatFunc (Qb p)) M r))
    (t3 : ∀ (γ : GaM M) (z : T.KK), κ (T.a (π γ) z) = γ (κ z))
    (t5 : ∀ z : T.KK, z ∈ T.M ⊤ ↔ ∃ m : M, algebraMap M (AlgebraicClosure M) m = κ z)
    (hS : S ⊆ S1) {h : ℕ} {c : Fin h → ℂ_[p]} {P : GaM M → Fin h → ℤ_[p]} (c1 : ∀ i, IsHom p ⊤ fun γ => P γ i)
    (c2 : ∀ γ, FixesMaxProPUnramifiedOutside p S γ → P γ = 0) {B : Finset (AlgebraicClosure M)}
    (c3 : ∀ σ τ, LiesOverAndFixes₂ p σ τ B → ∀ γ γ' : GaM M, (∀ z, γ' (τ z) = τ (γ z)) → form c (P γ') = chi p σ * σ • form c (P γ))
    (hB : ∀ σ : A.G1, ∀ z ∈ B, s σ z = z) :
    ∃ w ∈ WeightOneHomomorphisms A ⊤, (∀ γ, w (π γ) = form c (P γ)) ∧ ∃ (gT : T.KK) (g : M), T.IsFormOfHomomorphism ⊤ w gT ∧ κ gT = algebraMap M _ g ∧
      HasAssociatedForm p c P g ∧ (S = ∅ → g ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) M)) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : IsGalois M (AlgebraicClosure M) := inferInstance
  let f : GaM M →* Multiplicative (Fin h → ℤ_[p]) := MonoidHom.mk' (fun γ => Multiplicative.ofAdd (P γ)) fun a b =>
    funext fun i => (c1 i).2 a trivial b trivial
  have hf : Continuous f := continuous_pi fun i => continuousOn_univ.1 (c1 i).1
  obtain ⟨Q, hQ, hq⟩ := CurveSurfaceGroup.as_lift π f hπ.1 hπ.2.1 hf fun γ hγ => c2 γ fun N n1 n2 n3 n4 =>
    (CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ S1 γ).2 ((hπ.2.2 γ).1 hγ) N n1 n2 n3 fun V O hV => n4 V O fun h => hV (hS h)
  let R : Y.F → Fin h → ℤ_[p] := fun v => Multiplicative.toAdd (Q v)
  have hR : ∀ γ, R (π γ) = P γ := hq
  have rc : ∀ i, Continuous fun v => R v i := fun i => (continuous_apply i).comp hQ
  have ra : ∀ v v' i, R (v * v') i = R v i + R v' i := fun v v' i => congrFun (Q.map_mul v v') i
  clear_value R
  have wc : Continuous fun v => form c (R v) := by
    simp only [form]
    have := CrossedProductTowers.OM.continuous_zc_weightOneForms (p := p)
    fun_prop
  have wa : ∀ v v', form c (R (v * v')) = form c (R v) + form c (R v') := fun v v' => by
    simp only [form, ra, map_add, add_mul, Finset.sum_add_distrib]
  have hq0 : ∀ a : Qb p, algebraMap (Qb p) (AlgebraicClosure M) a = algebraMap M _ (algebraMap (Qb p) M a) :=
    fun a => IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M) a
  have hw : (fun v => form c (R v)) ∈ WeightOneHomomorphisms A ⊤ := by
    refine ⟨wc.continuousOn, fun v _ v' _ => wa v v', ⊤, isOpen_univ, fun u _ v _ => ⟨trivial, ?_⟩⟩
    obtain ⟨γ, rfl⟩ := hπ.2.1 v
    obtain ⟨γ', h1⟩ := CurveSurfaceGroup.as_conj (M := M) (s u) (fun z => by
      obtain ⟨z', hz'⟩ := hs.2.1 u⁻¹ z
      exact ⟨z', by rw [← hz', ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl⟩) γ
    show form c (R (A.ρ1 u (π γ))) = _ * _ • form c (R (π γ))
    rw [← hj u γ γ' h1, hR, hR]
    exact c3 u (s u) ⟨fun a => by rw [hq0, hq0, hs.1], hB u⟩ γ γ' h1
  have hG := CrossedProductTowers.galoisTheory_holds p Y A T.toPre0 ⊤ isOpen_univ
  have := hG.1
  obtain ⟨⟨gT, hO, -⟩, hO2⟩ := (CrossedProductTowers.differentialOfCharacter₂ p Y A T ⊤ isOpen_univ).1 _ hw
  obtain ⟨o1, ⟨g0, rfl, o2⟩, -⟩ := hO2 gT hO
  obtain ⟨j0, hj0⟩ := ClosedSurfaceTowers.PuncturedCurveTower.exists_ringHom_factor_of_range_le (κ.comp (algebraMap (T.M ⊤) T.KK)) (algebraMap M (AlgebraicClosure M))
    fun z => (t5 z).1 z.2
  let j : T.M ⊤ →ₐ[RatFunc (Qb p)] M := { j0 with
    commutes' := fun r => (algebraMap M (AlgebraicClosure M)).injective ((hj0 _).trans (t1 r)) }
  refine ⟨_, hw, fun γ => by simp only [hR], g0, j g0, hO, (hj0 g0).symm, ?_, fun h0 => map_mem_WW_zero j g0 ?_⟩
  · have hD : ∀ d, π d ∈ ((T.D ⊓ ⊤ : Subgroup Y.F) : Set Y.F) := fun d =>
      ⟨show SemidirectProduct.inl (π d) ∈ T.E from hF.1 ▸ Subgroup.mem_top _, trivial⟩
    have H := logFormPullbackAt_map (Q' := Set.univ) (a' := fun (γ : GaM M) z => γ z) κ (fun a => by
      rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK, t1, hq0, ← IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M])
      π hD t3
      (o1 h c R (fun i => ⟨(rc i).continuousOn, fun v _ v' _ => ra v v' i⟩) fun _ _ => rfl)
    have e1 : κ T.x = algebraMap M _ (xM p M) := t1 _
    have e2 : κ g0 = algebraMap M _ (j g0) := (hj0 g0).symm
    simp only [hR] at H
    rw [e1, e2] at H
    exact H
  · by_cases hz : g0 = 0
    · exact Or.inl hz
    refine Or.inr fun V => ?_
    obtain ⟨O, hO⟩ := CrossedProductTowers.DE.exists_place_comap_fixedField_eq T ⊤ V
    obtain ⟨ν, hν, -⟩ := (hG.2.2.2.2.2.1 O).2
    refine ((o2 V O ν hO hν).1.resolve_left hz).2 ?_
    have m := ((hν.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))).2
    rcases hF.2.2.2 O with k | ⟨a, t, k⟩
    · have := wa 1 1
      rw [mul_one] at this
      rw [k ν m]
      linear_combination -this
    · obtain ⟨γ, ⟨O', n1, -⟩, n2⟩ := hC.2.2 a
      refine additive_eq_zero_on_cyclic_closure_of_isConj wc wa (y := π γ) ?_ (n2.trans (isConj_iff.2 ⟨t, rfl⟩)) ((k ν).1 m)
      rw [hR, c2 γ fun N _ _ _ n4 => n4 (b a) O' (by simp [h0]) n1.1 γ n1.2]
      simp [form]

theorem weight_one_forms_of_padicFunctionFieldFirstProperty : padicFunctionFieldFirstProperty → aFE := by
  classical
  intro hP p _ M _ _ _ _ _ hp S h c P ⟨c1, c2, B, c3⟩
  refine ⟨?_, fun S' h' c' P' g g' ⟨d1, d2, B', d3⟩ H H' => ?_⟩
  · obtain ⟨Y, A, c0, b, S1, π, ε, s, k1, k2, k3, k4, hπ, hε, hC, hs, hj, hS, -, hB⟩ := exists_marked_group_punctured_curve hp M 3 S B ⊤ isOpen_univ
    obtain ⟨T, κ, hF, t1, -, t3, -, t5⟩ := ClosedSurfaceTowers.PuncturedCurveTower.exists_fullTower_in_algebraicClosure Y A M b S1 π ε s k3.ge hπ hε hC hs hj
    obtain ⟨w, -, -, gT, g, -, -, e⟩ := weight_one_hom_form_unique hπ hC hs hj T κ hF t1 t3 t5 hS c1 c2 c3 hB
    exact ⟨g, e⟩
  obtain ⟨Y, A, c0, b, S1, π, ε, s, k1, k2, k3, k4, hπ, hε, hC, hs, hj, hS, -, hB⟩ :=
    exists_marked_group_punctured_curve hp M 3 (S ∪ S') (B ∪ B') ⊤ isOpen_univ
  obtain ⟨T, κ, hF, t1, -, t3, -, t5⟩ := ClosedSurfaceTowers.PuncturedCurveTower.exists_fullTower_in_algebraicClosure Y A M b S1 π ε s k3.ge hπ hε hC hs hj
  obtain ⟨w, hw, e1, gT, g1, o1, e2, e3, -⟩ := weight_one_hom_form_unique hπ hC hs hj T κ hF t1 t3 t5
    (Finset.subset_union_left.trans hS) c1 c2 c3 fun σ z hz => hB σ z (Finset.mem_union_left _ hz)
  obtain ⟨w', hw', f1, gT', g2, o2, f2, f3, -⟩ := weight_one_hom_form_unique hπ hC hs hj T κ hF t1 t3 t5
    (Finset.subset_union_right.trans hS) d1 d2 d3 fun σ z hz => hB σ z (Finset.mem_union_right _ hz)
  obtain rfl := hasAssociatedForm_unique (hP p M) H e3
  obtain rfl := hasAssociatedForm_unique (hP p M) H' f3
  have := (CrossedProductTowers.galoisTheory_holds p Y A T.toPre0 ⊤ isOpen_univ).1
  obtain ⟨u1, u2⟩ := (CrossedProductTowers.differentialOfCharacter₂ p Y A T ⊤ isOpen_univ).1 _ hw
  constructor
  · rintro rfl γ
    obtain rfl : gT = gT' := κ.injective (e2.trans f2.symm)
    have hns : CuspedSurfaceGroupWeights.NoStableNoncuspidalClass p Y.ρ Y.x := CrossedProductTowers.TowerReduction₂.noStableNoncuspidalClass_of_ext Y.hyp ⟨A.G1_open, A.cont, A.mem, A.res, A.marked⟩
      (SmoothCurveNoNode.smoothCurveGroupNoNode_holds p (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p) hp A.G1 Y.F A.ρ1 Y.g Y.n Y.x A.G1_open (by omega) (by omega) k4)
    obtain ⟨v1, v2⟩ := (u2 gT o1).2.2.2.1 w' hw' gT o2 (-1)
    rw [show gT + algebraMap (Qb p) T.KK (-1) * gT = 0 by simp] at v2
    have := W83.differentialInjective_holds p Y A c0 T k1 (by omega) hns hF _ v1 v2 (π γ)
    simp only [map_neg, map_one, e1, f1] at this
    linear_combination this
  · intro e
    obtain rfl : w = w' := funext fun v => by
      obtain ⟨γ, rfl⟩ := hπ.2.1 v
      rw [e1, f1, e]
    obtain rfl := u1.unique o1 o2
    exact (algebraMap M _).injective (e2.symm.trans f2)

end ProPGrothendieck.MetabelianQuotients
