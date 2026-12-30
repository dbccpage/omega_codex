import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseOverField
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseOverField.TwoSidesNodePoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.OnCover
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsInReading
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.MatricesOfFunctions

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lf
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.UltrafilterModuleSystem Classical
open JetModuleSystems.Vl hiding ex
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S (one)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open MumfordTateTateForms.LU MumfordTateTateForms.LG Cx Rc
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι M : ExponentialSizeIndexSets c.b} {e e' a a' r : BoxSides c.b c.V} {v : Win c.F}
section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily}
theorem TwoSidesRelated.wid {y : S.X (M.mul a.ix)} {y' : S.X (M.mul a'.ix)} (h : TwoSidesRelated S y y') : TwoSidesRelated S (wid S a y) (wid S a' y') := by
  rw [widen_eq₂, widen_eq₂]; exact ((related_kronecker_one_iff (HT c) quasiIso_swap).2 (h.wi (HT c) _)).wi (HT c) _
def exF (α β μ : Type) : ((α × Unit) × β) × μ ≃ (α × μ) × β := ⟨fun x => ((x.1.1.1, x.2), x.1.2), fun x => (((x.1.1, ()), x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩
theorem TwoSidesRelated.ex {y y'} (h : TwoSidesRelated S y y') : TwoSidesRelated S (Cx.ex S a M y) (Cx.ex S a' M y') := by
  have p := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (S := S) (ι := ((c.Fx.mul (one c.b)).mul c.β).mul M) (κ := (c.Fx.mul M).mul c.β) fun _ => exF _ _ _
  have z : ∀ (a : BoxSides c.b c.V) y, S.op (k1 _ a.ix) (WideningByCopies S 1 y) = Cx.ex S a M y := fun a y => ((lw S).op_mul _ _ (qi1 p _) quasiIso_swap₂ _).symm.trans
    (congrArg (S.op · _) (funext fun j => by simp only [k1, swM, matrixOfMap_kronecker_one, functionMatrix_mul₂]; rfl))
  rw [← z, ← z]; exact (related_kronecker_one_iff (HT c) p).2 (h.wi (HT c) _)
theorem side_condition_map {ρ : ∀ j, 𝓞 K →+* R j} {θ : c.ChartMatrixType ι ι} (s : a.HasLittleODegrees θ) : a.HasLittleODegrees (ι := ι.mul c.β) (κ := ι.mul c.β) fun j => (θ j).map (MvPolynomial.map (ρ j)) :=
  fun ε p => (s ε p).mono fun _ s y x u => le_trans (Nat.cast_le.2 (JetModuleSystems.S.deg_map _ _ _)) (s y x u)
theorem TwoSidesRelated.gt {ρ p} {t : Mat c.cov.S ι ι} {θ y y'} (h : TwoSidesRelated S y y') (T : Til a' a r) (o : RepresentsInCoordinates S ρ a p t θ) : TwoSidesRelated S (gt S ρ a p t y) (gt S ρ a' p t y') := by
  rw [gt_spec o, gt_spec (e := a') (θ := θ) ⟨smallness_lemma T o.1, smallness_lemma T o.2.1, admissible_matrix_of_tiling_of_small T (side_condition_map o.1) o.2.2.1, admissible_matrix_of_tiling_of_small T (side_condition_map o.2.1) o.2.2.2.1, o.2.2.2.2⟩]
  exact h.gate (HT c) T (side_condition_map o.1) (side_condition_map o.2.1) o.2.2.1 o.2.2.2.1
end
theorem exists_tiling_and_related_test_points {u : c.S.X ((ι.mul c.β).mul e.ix)} {u' : c.S.X ((ι.mul c.β).mul e'.ix)} (h : Up u u') : ∃ r, Til e' e r ∧ TwoSidesRelated c.S u u' :=
  let ⟨f, r, p, z⟩ := h; ⟨r, up_iff.1 p, (related_iff_modular_and_eq (HT c) (up_iff.1 p)).2 ⟨f.2.1, z.symm⟩⟩
theorem TwoSidesRelated.mv {t : Mat c.cov.S ι ι} {θ y y'} (h : TwoSidesRelated c.S y y') (T : Til a' a r) (o : Rep a t θ) (f : Fam a y) (f' : Fam a' y') : TwoSidesRelated c.S (mv a t y) (mv a' t y') := by
  have p := admissible_matrix_of_tiling_of_small T o.1 o.2.1
  rw [o.mv_eq f, Rep.mv_eq (θ := θ) ⟨smallness_lemma T o.1, p, o.2.2⟩ f']
  exact (related_operator_iff (HT c) o.1 o.2.1 p).2 h
theorem TwoSidesRelated.sw {y y'} (h : TwoSidesRelated (NodeModuleSystem v) y y') (i) : TwoSidesRelated (NodeModuleSystem v) (sw v a i y) (sw v a' i y') := by
  have u : ∀ j (s : Fin (c.J j)), IsUnit (mx (v j).k fun x : c.LevelRowIndex j => (x.1, x.2 + s))ᵀ := fun j s => .of_mul_eq_one _ (transpose_indexMatrix_mul_self fun x y z =>
    Prod.ext (Prod.ext_iff.1 z).1 (add_right_cancel (Prod.ext_iff.1 z).2))
  have p : (NodeModuleSystem v).AsymptoticMatrixCondition (ι := P v) (κ := P v) fun j => tq v j (.lin (mx (v j).k fun x : c.LevelRowIndex j => (x.1, x.2 + Fin.ofNat _ (i * card (c.V → Fin (2 * k)))))ᵀ) :=
    PeriodBoundConeSystems.IsQuasiIsomorphism₂.unit (.of_forall fun j => isUnit_affineActionMatrix ((u j _).map _))
  exact (related_kronecker_one_iff (a := a) (a' := a') (HT c) (qi1 (qi0 p c.Fx) c.β)).2 h
theorem TwoSidesRelated.st {y y'} (h : TwoSidesRelated (NodeModuleSystem v) y y') (T : Til a' a r) (G : c.cov.Good a) (s : St (ι := ι) (NodeModuleSystem v) (ρq v) a (fun _ => {1}) y) : St (NodeModuleSystem v) (ρq v) a' (fun _ => {1}) y' := by
  refine st_iff.2 ⟨h.mod (HT c) T, h.2 ▸ (kept_value (HT c) (uniformlySmall_kronecker fun ε p => (uq (v := v) G ε p).mono fun j s => ?_) (admissible_matrix_of_tiling T) h.1).1 (st_iff.1 s).2.1,
    Into.span (JetModuleSystems.S.Kv.le_one _) (.of_forall fun j _ ⟨_, m, e⟩ => Submodule.subset_span (by rw [e, m]; simp))⟩
  rintro _ ⟨i, rfl⟩; exact s _ ⟨_, rfl⟩
theorem rw_inj : ∀ᶠ j in c.UU, Function.Injective (rw (c := c) 0 j) := (c.J_top.eventually_ge_atTop (∏ _i : Fin (card c.V), 2 * k)).mono fun j J x y z => by
  have l : ∀ x : TaylorIndex₂ k c.V c.σU, lex x.2 % c.J j = lex x.2 := fun x => Nat.mod_eq_of_lt ((Fin.is_lt _).trans_le J)
  have := congrArg (·.2.1) z
  simp only [rw, zero_mul, zero_add, Fin.ofNat, l] at this
  exact Prod.ext (Subtype.ext (Prod.ext_iff.1 z).1) (lex_inj.1 this)
theorem good_a {q} (h : IsPowerMultipleOfSide v a e q) : c.cov.Good a := (hq h).2.mono ((hq h).1.tm.mono fun j z u => z u ▸ Nat.le_mul_of_pos_right _ (q.pos j u))

variable {N : c.PartialDegreeName c.V c.σU} {N' : ℕ → ℕ}
theorem exists_tiling_of_much_smaller_side {V : Type} [Fintype V] [DecidableEq V] {b : PeriodBoundConeSystems.Base} {a a' : BoxSides b V} (h : ∀ u, JetModuleSystems.S.IsSmallAgainst b.U (a.e · u) (a'.e · u)) : ∃ r, Til a' a r := by
  have p : ∀ u, Tendsto (fun j => a'.e j u / a.e j u) b.U atTop := fun u => tendsto_atTop.2 fun i => ((h u).le i).mono fun j l => (Nat.le_div_iff_mul_le (a.pos j u)).2 l
  refine ⟨⟨fun j u => max 1 (a'.e j u / a.e j u), fun _ _ => lt_max_of_lt_left one_pos, a'.small.imp fun _ s => s.mono fun j s => le_trans (Real.log_le_log
    (Nat.cast_pos.2 (card_pos_iff.2 ⟨fun _ => ⟨0, lt_max_of_lt_left one_pos⟩⟩)) (Nat.cast_le.2 (by
      simp only [card_pi, Fintype.card_fin]; exact Finset.prod_le_prod' fun u _ => max_le (a'.pos j u) (Nat.div_le_self _ _)))) s⟩, ?_⟩
  have q := (tendsto_finset_prod Finset.univ fun u _ => show Tendsto (fun j => (a'.e j u : ℝ) / (a.e j u * (a'.e j u / a.e j u) : ℕ)) b.U (𝓝 1) by
    have r := (tendsto_natCast_atTop_atTop (R := ℝ).comp (p u)).inv_tendsto_atTop.const_add 1
    rw [add_zero] at r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r ?_ ?_ <;> filter_upwards [(p u).eventually_gt_atTop 0] with j o <;>
      have w : (0 : ℝ) < (a.e j u * (a'.e j u / a.e j u) : ℕ) := Nat.cast_pos.2 (mul_pos (a.pos j u) o)
    · exact (one_le_div w).2 (Nat.cast_le.2 (Nat.mul_div_le _ _))
    · have : (a'.e j u : ℝ) ≤ (a.e j u * (a'.e j u / a.e j u + 1) : ℕ) := Nat.cast_le.2 (Nat.lt_mul_div_succ _ (a.pos j u)).le
      have o' : (0 : ℝ) < (a'.e j u / a.e j u : ℕ) := Nat.cast_pos.2 o
      rw [div_le_iff₀ w]; refine this.trans_eq ?_
      simp only [Pi.inv_apply, Function.comp, Nat.cast_mul, Nat.cast_succ]; field_simp).sub_const 1
  rw [Finset.prod_const_one, sub_self] at q
  unfold Til
  refine q.congr' ((eventually_all.2 fun u => (p u).eventually_gt_atTop 0).mono fun j o => ?_)
  have w : ((∏ u, a.e j u * (a'.e j u / a.e j u) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun u _ => (mul_pos (a.pos j u) (o u)).ne')
  simp only [fun u => max_eq_right (Nat.succ_le_of_lt (o u)), fun u => min_eq_left (Nat.mul_div_le (a'.e j u) (a.e j u)), Finset.prod_div_distrib, ← Nat.cast_prod]
  field_simp; ring
theorem E_ge (o : Nok N 8) : 64 ≤ c.E := let ⟨_, u, v⟩ := (o.2.and (c.κ_top.eventually_ge_atTop 2)).exists
  (Nat.pow_le_pow_iff_right v).1 (le_trans (by rw [show 64 = 8 * 8 from rfl, pow_mul]; exact Nat.pow_le_pow_left u.1 _) u.2)
theorem hi_le {q} (h : IsPowerMultipleOfSide v a e q) : ∀ᶠ j in c.UU, ∀ u, c.sc 1 j ≤ e.e j u ∧ e.e j u ≤ c.Q j :=
  (h.and c.τ_pos).mono fun _ h u => ⟨(h.1 u).2.2.1, (Nat.le_mul_of_pos_right _ h.2).trans (h.1 u).2.2.2⟩
theorem ex_g {h : HullContext c.toRc c.V} (M : h.Nms) (U : h.Hul) {q} (w : IsPowerMultipleOfSide v a e q) :
    ∃ r y, Til e h.e r ∧ IsG (dw k false) N.G e y ∧ TwoSidesRelated c.S (h.hp false (fun _ => 2 * k) N.G) y := by
  have p := c.E_pos
  obtain ⟨r, q⟩ := exists_tiling_of_much_smaller_side (a := h.e) (a' := e) fun u => (c.sc_sc 0 (r := 0) (i := 2) (i' := 1) (by omega) (by omega)).mono (h.e_eq.mono fun _ a => by simp [a u])
    ((hi_le w).mono fun _ a => (a u).1)
  have x := U.ex false (fun _ => 2 * k) _ (fun _ => le_rfl) (TE.gd_G M N)
  exact ⟨r, _, q, x.2 e r (up_iff (S := c.S).2 q) ((hi_le w).mono fun _ a u => (a u).2), (related_iff_modular_and_eq (HT c) q).2 ⟨x.1.2.1, rfl⟩⟩
theorem urL (R : c.Reg) (H : ∃ h : HullContext c.toRc c.V, h.Nms ∧ h.Hul) (o : Nok N 8) (T : Til e' e r) :
    ∀ᶠ v in c.most, ∀ (κ : ThinCarrierChartShear N' v) (t : κ.ThinCarrierOverSide e) (t' : κ.ThinCarrierOverSide e') i, TwoSidesRelated (NodeModuleSystem v) (t.L N i) (t'.L N i) := by
  by_cases w : ∃ v a q a' q', IsPowerMultipleOfSide v a e q ∧ IsPowerMultipleOfSide v a' e' q'
  swap
  · exact .of_forall fun v κ t t' => (w ⟨_, _, _, _, _, t.hi.1, t'.hi.1⟩).elim
  obtain ⟨h, M, U⟩ := H
  obtain ⟨_, _, _, _, _, w, w'⟩ := w
  obtain ⟨_, y, q, g, u⟩ := ex_g (N := N) M U w
  obtain ⟨_, y', -, g', u'⟩ := ex_g (N := N) M U w'
  replace u := u.two (HT c) u' q
  have d : ∀ᶠ j in c.UU, ∀ s, JetTheory.nm (c.μ s.1 j) (c.nc j s) ∉ N.I j := o.1.mono fun j d s m =>
    Finset.disjoint_left.1 d m (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
  filter_upwards [R.2, most_in, g.2.2, g'.2.2] with v R I b b' κ t t' i
  have j := (R _ _ 0 rw_inj NodeJetData.adm0).qi
  exact (NodeJetData.Pt.ur ⟨⟨I, t.hi.1, j⟩, M, rw_inj, d, fun f => R _ _ f rw_inj, NodeJetData.mod_red (c.g.r.D v) g.2.1, b⟩
    ⟨⟨I, t'.hi.1, j⟩, M, rw_inj, d, fun f => R _ _ f rw_inj, NodeJetData.mod_red (c.g.r.D v) g'.2.1, b'⟩ (u.red (HT c) (c.g.r.D v) T) T).wid.sw i
variable {κ : ThinCarrierChartShear N' v} (t : κ.ThinCarrierOverSide e) (t' : κ.ThinCarrierOverSide e')
theorem urV (T : Til t'.a t.a r) (i) : TwoSidesRelated (NodeModuleSystem v) (t.V i) (t'.V i) := by
  obtain ⟨_, q, u⟩ := exists_tiling_and_related_test_points t.hi.2
  obtain ⟨_, -, u'⟩ := exists_tiling_and_related_test_points t'.hi.2
  obtain ⟨_, o⟩ := t.ch.1.1
  obtain ⟨_, o'⟩ := t.ch.2.1
  exact ((((u.two (HT c) u' q).mv T o (up_fam t.hi.2 (good_a t.hi.1)) (up_fam t'.hi.2 (good_a t'.hi.1))).red (HT c) (c.g.r.D v) T).box (HT c)
    ((related_copy_two_sides (HT c) _).wid.gt T o') T).sw i
theorem q_eq : ∀ᶠ j in c.UU, ∀ u, t'.q.e j u = t.q.e j u := (t.hi.1.and t'.hi.1).mono fun _ z u => (z.2 u).1.trans (z.1 u).1.symm
theorem tiling_test_point_side (T : Til e' e r) : Til t'.a t.a r := side_relation_of_mul T (hq t.hi.1).1.tm (((hq t'.hi.1).1.tm.and (q_eq t t')).mono fun _ z v => z.2 v ▸ z.1 v)
theorem urF {s} (F : FiniteFieldLiftData (NodeModuleSystem v) (aq v) (nq v) s) {u : X₁ e} {u' : X₁ e'} (h : TwoSidesRelated c.S u u') (T : Til e' e r) : TwoSidesRelated (NodeModuleSystem v) (t.lf u) (t'.lf u') := by
  obtain ⟨H, G⟩ := hq t.hi.1
  rw [ThinCarrierChartShear.ThinCarrierOverSide.lf, ThinCarrierChartShear.ThinCarrierOverSide.lf, Cx.lf, Cx.lf, frobenius_eq_of_finiteFieldLiftData F t.hi.1, frobenius_eq_of_finiteFieldLiftData F t'.hi.1]
  exact ((h.red (HT c) (c.g.r.D v) T).ex.fr (HT c) T H.tm (hq t'.hi.1).1.tm (q_eq t t')).gate (HT c) (tiling_test_point_side t t' T) (small_oneKroneckerPolynomialMatrix (H.sm (uq G)).1 _) (small_oneKroneckerPolynomialMatrix (H.sm (uq G)).2.1 _)
    (F.q₁ H (uq G) _) (F.q₂ H (uq G) _)
theorem _root_.TranscendenceDegreeOne.E.test_points_at_two_sides_of (hc : ScaleDataExist) (rg : RegisterStatement) (nm : VariableNamesStatement) (hu : HullStatement) : TieOverFieldUpwardStatement := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [rg k A dg 𝒮 𝒮₁, nm k A dg 𝒮 𝒮₁, hu k A dg 𝒮 𝒮₁] with C rg nm hu K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ _ _ _ N e D o s _ N' e' u u' U
  obtain ⟨r, T, U⟩ := exists_tiling_and_related_test_points U
  filter_upwards [fq (c := c), urL (N' := N') (rg _ _ _ c.toRc e₁ e₂ e₃ e₄) (let ⟨h, _⟩ := hc _ _ _ _ _ c.toRc c.V D (le_trans (by norm_num) (E_ge o))
    have m := nm _ _ _ c.toRc e₁ e₂ e₃ e₄ _ h; ⟨h, m, (hu _ _ _ c.toRc e₁ e₂ e₃ e₄ _ h m).2⟩) o T] with v F L d κ t G t'
  obtain ⟨_, F⟩ := F d
  have T' := tiling_test_point_side t t' T
  exact ⟨_, up_iso T', ((related_iff_modular_and_eq (HT c) T').1 (urF t t' F U T)).2, fun i => have a := urV t t' T' i; have b := L κ t t' i
    ⟨((related_iff_modular_and_eq (HT c) T').1 a).2, ((related_iff_modular_and_eq (HT c) T').1 b).2, a.st T' (good_a t.hi.1) (G.1 i).1, b.st T' (good_a t.hi.1) (G.1 i).2⟩⟩

end TranscendenceDegreeOne.E.Lf
