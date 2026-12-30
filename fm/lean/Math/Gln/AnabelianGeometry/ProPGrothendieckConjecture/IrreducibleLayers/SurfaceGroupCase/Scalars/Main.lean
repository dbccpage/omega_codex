import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Scalars.CommutatorGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Scalars.ScalarModuloLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.TestFunctions.MetabelianJet
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries ProPGrothendieck.SurfaceGroupOuterActions.M
open ProPGrothendieck.SurfaceGroupOuterActions (mu IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
theorem s1_mid : SurfaceGroupOuterActions.M.ForAllGroupsWithGenerators fun p _ V _ _ g z => ∀ ch d (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p]) (k k' : Fin ((2 * g - 2) ^ 2) → V →* V) (t : Matrix _ _ (SurfaceGroupOuterActions.PS p (Fin g ⊕ Fin g))), IsUniversalKoszulData z ch d →
    cf T ch = 0 → cf T (1 : V → SurfaceGroupOuterActions.PS p (Fin g ⊕ Fin g)) = 0 → (∀ c ∈ ContinuousTwistedCocycles ch, cf T c ∈ ContinuousTwistedCocycles ch) → (∀ w, mu X w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles ch, c ∘ z = w) →
    (∀ i, Continuous (k i) ∧ Continuous (k' i) ∧ ∀ y, ch (k i y) = ch y ∧ ch (k' i y) = ch y ∧ k' i (k i y) = y) → t.det ≠ 0 →
    (∀ i j, ∃ J m, (∀ c ∈ ContinuousTwistedCocycles ch, J *ᵥ (c ∘ z) = c ∘ k i ∘ k j ∘ z) ∧ (∀ w, mu X (J *ᵥ w) = m * mu X w) ∧ t i j = J.trace - 1 - m) →
    (∀ i j, ∀ c ∈ ContinuousTwistedCocycles ch, ∀ v, ch v = 1 → cf T (c ∘ k j) v - cf T c (k j v) - (cf T ((c ∘ k j) ∘ k i) (k' i v) - cf T (c ∘ k i) (k' i (k j v))) = 0) →
    ∀ m, ∃ l : V →₀ ℂ_[p], ∀ f, IsPolynomialOfDegreeLt m f → (∀ y, IsPolynomialInHoms fun v => f (v * y) - f v) → ∀ v, ch v = 1 → T f v = l.sum fun y x => x * (f (y * v) - f y) := by
  intro p _ V _ _ _ _ _ _ g a b hP sf ch d T k k' t u z z1 hT rg hk dt tj cm m
  have := NoZeroDivisors.to_isDomain (SurfaceGroupOuterActions.PS p (Fin g ⊕ Fin g))
  have := algebraRat.charZero (SurfaceGroupOuterActions.PS p (Fin g ⊕ Fin g))
  let o : Fin g := ⟨0, by have := sf.1; omega⟩
  let ev : ContinuousTwistedCocycles ch →ₗ[_] _ := LinearMap.funLeft _ _ (Sum.elim a b) ∘ₗ (ContinuousTwistedCocycles ch).subtype
  let β : ContinuousTwistedCocycles ch := ⟨fun v => ch v - 1, Submodule.subset_span ⟨(continuous_pi fun I => (u.2.1 I).1 : Continuous ch).sub continuous_const, fun x y => by simp only [map_mul]; ring⟩⟩
  have eb : ev β = X := funext fun i => show ch _ - 1 = _ by rw [u.1, add_sub_cancel_left]
  let P : ∀ k : V →* V, Continuous k → (∀ y, ch (k y) = ch y) → Module.End _ (ContinuousTwistedCocycles ch) := fun k c e => (LinearMap.funLeft _ _ k).restrict fun _ => comp_mem_continuousTwistedCocycles₂ c k.map_mul e
  have key := s1_core (FractionRing (SurfaceGroupOuterActions.PS p (Fin g ⊕ Fin g))) ev β o (eb ▸ mk_ne _) ((injective_iff_map_eq_zero ev).2 fun c e => Subtype.ext (mk_zero hP sf ch (continuous_and_cocycle_of_mem_Zc₂ c.2).2 (continuous_pi_iff.1 (continuous_and_cocycle_of_mem_Zc₂ c.2).1) (congrFun e)))
    (fun w => by rw [eb, rg, Subtype.exists]; exact exists_congr fun c => exists_prop.symm) ((mkL T).restrict hT) (fun i => P _ (hk i).1 fun y => ((hk i).2.2 y).1) (fun i => P _ (hk i).2.1 fun y => ((hk i).2.2 y).2.1) t
    (Subtype.ext (((mkL T).map_sub ch 1).trans (sub_eq_zero.2 (z.trans z1.symm))))
    (fun i => ⟨Subtype.ext (funext fun y => congrArg (· - 1) ((hk i).2.2 y).1), Subtype.ext (funext fun y => congrArg (· - 1) ((hk i).2.2 y).2.1),
      LinearMap.ext fun c => Subtype.ext (funext fun y => congrArg c.1 ((hk i).2.2 y).2.2)⟩) dt (fun i j => let ⟨J, m, j1, j2⟩ := tj i j; ⟨J, m, fun c => j1 c c.2, eb ▸ j2⟩) fun i j c => by
      generalize hD : _ - (_ - _ : ContinuousTwistedCocycles ch) = D
      replace hD : ∀ v, ch v = 1 → D.1 v = 0 := fun v e => hD ▸ cm i j c c.2 v e
      refine ⟨X (.inl o), D.1 (a o), mk_ne _, Subtype.ext (funext fun v => show _ * D.1 v = _ * (ch v - 1) from ?_)⟩
      have e : ch (a o * v * (v * a o)⁻¹) = 1 := by rw [map_mul, map_mul, mul_comm (ch _), ← map_mul, ← map_mul, mul_inv_cancel, map_one]
      have := (continuous_and_cocycle_of_mem_Zc₂ D.2).2 (a o * v * (v * a o)⁻¹) (v * a o)
      rw [hD _ e, e, inv_mul_cancel_right, (continuous_and_cocycle_of_mem_Zc₂ D.2).2, (continuous_and_cocycle_of_mem_Zc₂ D.2).2, show ch (a o) = _ from u.1 (.inl o)] at this
      linear_combination this
  obtain ⟨s, w, h⟩ := mk_alg sf.1 (.inl o) (d := fun v => ch v - 1) (N := fun i j => cf T (d i j)) (congrFun eb) (fun i j => (u.2.2 i j).2.2)
    (fun i j => let ⟨s, l, m, s0, e⟩ := key ⟨d i j, Submodule.subset_span ⟨continuous_pi fun I => ((u.2.2 i j).2.1 I).1, (u.2.2 i j).1⟩⟩; ⟨s, l, m, s0, congrFun (congrArg Subtype.val e)⟩)
    (fun j k => congrFun (mk_rel hP sf u _ j k)) fun j k v => by
      have := congrArg (mkL T) (mk_rel hP sf u (.inl o) j k)
      rw [map_sub, map_smul, map_smul, map_smul] at this
      exact congrFun this v
  obtain ⟨⟨l, hl⟩, -, sp⟩ := (linearUniqueness_main p V g a b hP sf ch d m u).imp_left (· s)
  refine ⟨l, fun f n q v e => ?_⟩
  have := Submodule.span_induction (p := fun f _ => T f v = l.sum fun y x => x * (f (y * v) - f y)) ?_ (by simp) (fun _ _ _ _ x y => ?_) (fun r _ _ x => ?_) ((sp _ n).2 q)
  · rw [show (fun v => f v - f 1) = f - f 1 • (ch · 0) from funext fun v => by simp [((u.2.1 0).2 v).2], map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
      show T (ch · 0) v = 0 from congrFun₂ z v 0] at this
    simpa [((u.2.1 0).2 _).2] using this
  · rintro _ ⟨i, j, I, x, rfl⟩
    have := h i j v
    rw [e, sub_self, zero_mul, add_zero] at this
    refine (congrFun this I).trans ((coeff_mul_congr_of_degree_le (fun J e => ((linearCombination_series_apply l ch J).trans (hl J (by omega))).symm) _).trans (.trans ?_ (linearCombination_series_apply l (fun y => d i j (y * v) - d i j y) I)))
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, (u.2.2 i j).1]
  · simp only [map_add, Pi.add_apply, add_sub_add_comm, mul_add, Finsupp.sum_add, x, y]
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_left_comm _ r, ← Finsupp.mul_sum, x]
theorem cocycle_coeff_polynomial_degree {p : ℕ} [Fact p.Prime] {V σ : Type} [Group V] [TopologicalSpace V] {ch : V →* SurfaceGroupOuterActions.PS p σ} (h : ∀ v, ch v 0 = 1) (o : σ) {c} (z : c ∈ ContinuousTwistedCocycles ch) (I : σ →₀ ℕ) : IsPolynomialOfDegreeLt (I.degree + 2) (c · I) := by
  refine ⟨continuous_pi_iff.1 (continuous_and_cocycle_of_mem_Zc₂ z).1 I, fun l e => funext fun y => ?_⟩
  obtain ⟨a, A, b, -, w⟩ := dl_cocycle_eq_coeff_add_prod_mul ch h (c := fun v => c v * X o) (k := fun v => c v * X o) (fun x y => by rw [(continuous_and_cocycle_of_mem_Zc₂ z).2]; ring) (fun v => mk_c0 (by simp)) l
  have d : ((I + .single o 1).degree : ℕ∞) < l.length := by simp [e]
  have := w (I + .single o 1) y
  rw [map_add, coeff_of_lt_order (d.trans_le b), coeff_of_lt_order (d.trans_le (a.trans (le_self_add.trans le_order_mul))), add_zero] at this
  refine .trans (congrArg (IteratedDifference₂ l · y) (funext fun v => ?_)) this
  exact ((coeff_add_mul_monomial _ _ _ _).trans (mul_one _)).symm
theorem s1_of (uv : UV) (fx : FX) (_jm : SurfaceCohomologyMatrixStatement) (gi : SurfaceIrreducibleIffGram) : S1 := by
  classical
  intro p _ Y G _ hj hk w ν T0 V c nt cm o0 k0 cr ir
  have o := cr.1
  have so := St_of_Cr cr
  obtain ⟨g, z, χ, ux⟩ := exists_Uv_of_UV_of_isOpen uv V o
  obtain ⟨k, t, kt, jt, dt⟩ := (layer_statement_on_frame gi hj hk cr ux).1 ir
  have kb := (layer_statement_on_frame (surfaceFoxMatrixProducts_of fx) hj hk cr ux).2.1
  let ev : SurfacePowerSeriesRing p g →+* SurfaceGroupOuterActions.PS p _ := MvPowerSeries.map (zC p)
  have ce : Continuous ev := continuous_pi fun I => ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (continuous_apply I)
  have ie : Function.Injective ev := fun x y e => MvPowerSeries.ext fun I => Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (congrFun e I))
  have eX : ev ∘ X = X := funext fun i => map_X _ i
  have rg := (layer_statement_on_frame fx hj hk cr ux).2.1 _ ev ce
  obtain ⟨T', o', -⟩ := SurfaceGroupOuterActions.inducedOperatorExists_holds p Y w ν nt
  have tt : ∀ (O : Subgroup Y.Q) m f, IsOpen (O : Set Y.Q) → SurfaceGroupOuterActions.IsKilledByAugmentationPower O m f → T0 f = T' f := fun O m f o n => by
    obtain ⟨k, r, φ, c, -, e, -⟩ := ((SurfaceGroupOuterActions.openImage_an_holds p Y).2 O m o).2.2
    obtain ⟨x, rfl⟩ := e _ n
    rw [o0 _ r φ c, o' _ r φ c]
  have k1 : K1 T' := fun O f o h => (tt O _ f o (SurfaceGroupOuterActions.C.polynomial_two_of_isOpen_of_isZeroExtendedHom o h)).symm.trans (k0 O f o h)
  have hP := proP_of_isOpen_subgroup₅ Y.pro o
  have := OpenImageReduction.compactSpace_open_subgroup o
  obtain ⟨ch, d, u⟩ := unipotent_matrix_property_of_filtration SurfaceGroupOuterActions.A.ring_filtration_property p V g _ _ hP ux.2.1
  obtain rfl : ch = ev.toMonoidHom.comp χ := MonoidHom.ext (mk_ind hP ux.2.1 (ch.eqLocusM _) (mk_cl (fun I => (u.2.1 I).1) (continuous_pi_iff.1 (ce.comp ux.2.2.1))) fun i => (u.1 i).trans (by
    rw [Sum.elim_comp_inl_inr]
    exact ((congrArg ev (ux.2.2.2 i)).trans (by simp [ev])).symm))
  have pa := universal_character_coeff_polynomial p V g _ _ hP ux.2.1 _ d u
  have mid := s1_mid p V g _ _ hP ux.2.1 (ev.toMonoidHom.comp χ) d
  rw [Sum.elim_comp_inl_inr] at u mid
  choose e eG ek using fun i => (as_to.1 (kt i)).1
  let κ : Y.E → V →* V := fun e => ((Y.κ e).toMonoidHom.comp V.subtype).codRestrict V fun y => so.2 e y y.2
  obtain rfl : k = fun i => ⇑(κ (e i)) := funext₂ fun i y => Subtype.ext (ek i y)
  have cκ : ∀ e, Continuous (κ e) := fun e => ((continuous_frame_action e).comp continuous_subtype_val).subtype_mk _
  have kχ : ∀ i y, χ (κ (e i) y * y⁻¹) = 1 := fun i y => (kb _).2.1.2 fun l c => by rw [map_mul, (kt i).2 l c, ← map_mul, mul_inv_cancel, map_one]
  have kc : ∀ i y, ev (χ (κ (e i) y)) = ev (χ y) := fun i y => by rw [← inv_mul_cancel_right (κ _ y) y, map_mul χ, kχ, one_mul]
  have sK : ∀ y : V, ev (χ y) = 1 ↔ y.1 ∈ sr_K V := fun y => (map_eq_one_iff ev ie).trans ((kb y).2.2.trans (and_iff_right y.2).symm)
  obtain ⟨E, hE⟩ : ∃ E : (V → ℂ_[p]) →ₗ[ℂ_[p]] Y.F, ∀ f q, E f q = if h : q ∈ V then f ⟨q, h⟩ else 0 :=
    ⟨⟨⟨fun f q => if h : q ∈ V then f ⟨q, h⟩ else 0, fun _ _ => funext fun q => by by_cases h : q ∈ V <;> simp [h]⟩, fun _ _ => funext fun q => by
      by_cases h : q ∈ V <;> simp [h]⟩, fun _ _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p], ∀ f v, T f v = T' (E f) v := ⟨LinearMap.funLeft _ _ Subtype.val ∘ₗ T' ∘ₗ E, fun _ _ => rfl⟩
  have e1 : ∀ f (v : V), E f v = f v := fun f v => by simp [hE]
  have e0 : ∀ f, ∀ v ∉ V, E f v = 0 := fun f v n => (hE f v).trans (dif_neg n)
  have e2 : ∀ (F : Y.F) f, (∀ v : V, F v = f v) → (∀ v ∉ V, F v = 0) → F = E f := fun F f a b => funext fun q => by rw [hE]; split_ifs with y; exacts [a ⟨q, y⟩, b q y]
  have p1 : ∀ m f, SurfaceGroupOuterActions.IsKilledByAugmentationPower V m f → IsPolynomialOfDegreeLt m fun v : V => f v := fun m f h => ⟨h.1.comp continuous_subtype_val, fun l e => funext fun y =>
    ((dl_map_coe_subgroup V f l).1 y).symm.trans (congrFun (h.2 _ (by simpa using e) (by simp +contextual)) _)⟩
  have p2 : ∀ m f, IsPolynomialOfDegreeLt m f → SurfaceGroupOuterActions.IsKilledByAugmentationPower V m (E f) := fun m f h => ⟨continuousOn_univ.1 (Set.union_compl_self (V : Set Y.Q) ▸ ContinuousOn.union_of_isOpen
      (continuousOn_iff_continuous_domRestrict.2 (h.1.congr fun v => (e1 f v).symm)) (continuousOn_const.congr (e0 f)) o
      (V.isClosed_of_isOpen o).isOpen_compl), fun l e u => funext fun y => by
    lift l to List V using u
    by_cases n : y ∈ V
    · exact ((dl_map_coe_subgroup V _ l).1 ⟨y, n⟩).trans (by simp only [e1]; exact congrFun (h.2 l (by simpa using e)) _)
    · exact (dl_map_coe_subgroup V _ l).2 (e0 f) y n⟩
  have zz : ∀ F ∈ polynomialCoeffFamilies p V (Fin g ⊕ Fin g), cf T F = 0 := fun F m => funext₂ fun v I => (hT _ v).trans (congrFun (sr_kill nt o' k1 o (by
    unfold SurfaceGroupOuterActions.IsPolynomialInHomsOn; simp only [e1]; exact m I) (e0 _)) _)
  have pl := fun c m I => p2 _ _ (cocycle_coeff_polynomial_degree (fun v => ((u.2.1 0).2 v).2) (.inl ⟨0, by have := ux.2.1.1; omega⟩) (c := c) m I)
  have eκ : ∀ e f, E f ∘ Y.κ e = E (f ∘ κ e) := fun e f => e2 _ _ (fun v => e1 f (κ e v)) fun v n => e0 _ _ fun b => n (by simpa using so.2 e⁻¹ _ b)
  have key := mid T (fun i => κ (e i)) (fun i => κ (e i)⁻¹) (t.map ev) u (zz _ pa) (zz _ (one_mem _)) (fun F m => Submodule.subset_span ⟨continuous_pi fun I =>
      ((sr_op nt o' o (pl F m I) (pl F m I)).1.1.comp continuous_subtype_val).congr fun v => (hT _ v).symm, fun x y => ?_⟩) (eX ▸ rg)
    (fun i => ⟨cκ _, cκ _, fun y => ⟨kc i y, (kc i _).symm.trans (congrArg (ev ∘ χ) (Subtype.ext (by simp [κ]))), Subtype.ext (by simp [κ])⟩⟩)
    (fun h => dt (ie ((ev.map_det t).trans (h.trans ev.map_zero.symm)))) (fun i j => ?_) (fun i j F m v h => funext fun I => ?_) c
  · obtain ⟨l, hl⟩ := key
    refine ⟨l.mapDomain (↑), fun y m => ?_, fun f n s q v h r => ?_⟩
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
      exact y.2
    rw [tt V c f o n, Finsupp.sum_mapDomain_index_inj Subtype.val_injective]
    refine .trans ?_ (hl _ (p1 _ _ n) (fun y => q y y.2) ⟨v, h⟩ ((sK _).2 ⟨h, r⟩))
    rw [hT, ← e2 f _ (fun _ => rfl) s]
  · have : cf T F (x * y) = mkL T (F + F y • ⇑(ev.toMonoidHom.comp χ)) x + mkL T (F x • 1 + ev (χ x) • F) y := funext fun I => by
      refine (hT _ _).trans (((SurfaceGroupOuterActions.C.cm_of SurfaceGroupOuterActions.openImage_an_holds SurfaceGroupOuterActions.C.layerCohomology_holds p Y w ν T' V _ _ nt o' o (pl F m I)).2 x y).trans (congrArg₂ (· + ·) (.trans ?_ (hT _ _).symm) (.trans ?_ (hT _ _).symm))) <;>
        refine congrArg (T' · _) (e2 _ _ (fun v => ?_) fun v n => e0 _ _ ?_)
      · exact (e1 _ (v * y)).trans (congrFun (((continuous_and_cocycle_of_mem_Zc₂ m).2 v y).trans (congrArg _ (mul_comm _ _))) I)
      · rwa [V.mul_mem_cancel_right y.2]
      · exact (e1 _ (x * v)).trans (congrFun (((continuous_and_cocycle_of_mem_Zc₂ m).2 x v).trans (congrArg (· + _) (mul_one _).symm)) I)
      · rwa [V.mul_mem_cancel_left x.2]
    rw [map_add, map_add, map_smul, map_smul, map_smul, show mkL T _ = 0 from zz _ pa, show mkL T _ = 0 from zz _ (one_mem _), smul_zero, smul_zero, add_zero, zero_add] at this
    exact this
  · obtain ⟨J, -, j1, -, m, -, j2, j3, -⟩ := jt i j
    exact ⟨J.map ev, ev m, fun F h => funext fun n => (j1 n _ ev ce F h).symm, eX ▸ s1_mu ev j2, by simp [j3, AddMonoidHom.map_trace]⟩
  · have := s1_comm nt cm o' so (eG i) (b := e j) (fun q h => (sK (κ (e j) ⟨q, h⟩ * (⟨q, h⟩ : V)⁻¹)).1 (by rw [kχ, map_one])) (pl F m I) (fun x a y b => by
      lift x to V using a.1
      lift y to V using b.1
      have := (continuous_and_cocycle_of_mem_Zc₂ m).2 (x * y * x⁻¹) x
      rw [inv_mul_cancel_right, (continuous_and_cocycle_of_mem_Zc₂ m).2 x, show ev.toMonoidHom.comp χ _ = 1 from (sK _).2 a, show ev.toMonoidHom.comp χ _ = 1 from (sK _).2 (mul_mem (mul_mem a b) (inv_mem a))] at this
      exact (e1 _ (x * y * x⁻¹)).trans ((congrFun (show F _ = F y by linear_combination -this) I).trans (e1 (F · I) y).symm)) ((sK v).1 h)
    rw [eκ, eκ, eκ] at this
    exact (congrArg₂ (· - ·) (congrArg₂ (· - ·) (hT _ v) (hT _ (κ (e j) v))) (congrArg₂ (· - ·) (hT _ (κ (e i)⁻¹ v)) (hT _ (κ (e i)⁻¹ (κ (e j) v))))).trans this
end ProPGrothendieck.IR
