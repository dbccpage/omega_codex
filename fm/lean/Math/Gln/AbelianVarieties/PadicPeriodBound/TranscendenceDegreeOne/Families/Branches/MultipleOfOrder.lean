import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.SumOfCopies
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
namespace X
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {V : Type} [Fintype V] [DecidableEq V] {N M o t : V → ℕ} {i : V}
def dd (t o : V → ℕ) : (ExponentBox₅ fun v => t v * o v) ≃ ExponentBox₅ o × ExponentBox₅ t :=
  ((Equiv.piCongrRight fun _ => finProdFinEquiv.symm).trans (Equiv.arrowProdEquivProdArrow _ _ _)).trans (.prodComm _ _)
def IsBoxDivision (d : ExponentBox₅ N ≃ ExponentBox₅ o × ExponentBox₅ t) : Prop := ∀ x v, (x v : ℕ) = (d x).1 v + o v * (d x).2 v
theorem isBoxDivision_boxDivMod : IsBoxDivision (dd t o) := fun x v => (Nat.mod_add_div _ _).symm
theorem le_num (z : ∀ v, 0 < N v) (f : ExponentBox₅ N → ExponentBox₅ M) (h : ∀ x v, (f x v : ℕ) = x v) (v) : N v ≤ M v := by
  have := (f (fun v => ⟨N v - 1, Nat.sub_lt (z v) one_pos⟩) v).2
  rw [h] at this; exact Nat.le_of_pred_lt this
theorem IsBoxDivision.eq {d : ExponentBox₅ N ≃ ExponentBox₅ o × ExponentBox₅ t} (h : IsBoxDivision d) (z : ∀ v, 0 < N v) (z' : ∀ v, 0 < t v * o v) (v) : N v = t v * o v :=
  (le_num z (fun x => (dd t o).symm (d x)) (fun x v => by rw [isBoxDivision_boxDivMod, Equiv.apply_symm_apply, ← h]) v).antisymm
    (le_num z' (fun x => d.symm (dd t o x)) (fun x v => by rw [h, Equiv.apply_symm_apply, ← isBoxDivision_boxDivMod]) v)
theorem exists_boxDivision_equiv (h : ∀ v, N v = t v * o v) : ∃ d : ExponentBox₅ N ≃ ExponentBox₅ o × ExponentBox₅ t, IsBoxDivision d := by obtain rfl := funext h; exact ⟨_, isBoxDivision_boxDivMod⟩
variable {d : ExponentBox₅ N ≃ ExponentBox₅ o × ExponentBox₅ t} (h : IsBoxDivision d) (u : ∀ v ≠ i, t v = 1)
include u
theorem zr (a : ExponentBox₅ t) {v} (w : v ≠ i) : (a v : ℕ) = 0 := Nat.lt_one_iff.1 ((a v).2.trans_eq (u v w))
theorem inj1 {a a' : ExponentBox₅ t} : a = a' ↔ (a i : ℕ) = a' i := ⟨fun w => by rw [w], fun w => funext fun v => Fin.ext (by
  by_cases z : v = i; exacts [z ▸ w, (zr u a z).trans (zr u a' z).symm])⟩
theorem lex1 {a a' : ExponentBox₅ t} : lex a ≤ lex a' ↔ (a i : ℕ) ≤ a' i := by
  have w : ∀ {a a' : ExponentBox₅ t}, (a i : ℕ) ≤ a' i → lex a ≤ lex a' := fun {a a'} w => Vl.lex_le fun v => by
    by_cases z : v = i; exacts [z ▸ w, (zr u a z).trans_le (Nat.zero_le _)]
  exact ⟨fun l => (le_total _ _).elim id fun z => ((inj1 u).1 (Vl.lex_inj.1 (l.antisymm (w z)))).le, w⟩
include h
theorem IsBoxDivision.md (x) : ((d x).1 i : ℕ) = x i % o i ∧ ((d x).2 i : ℕ) = x i / o i ∧ ∀ v ≠ i, ((d x).1 v : ℕ) = x v := ⟨by
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((d x).1 i).2], by
  rw [h x, Nat.add_mul_div_left _ _ ((d x).1 i).pos, Nat.div_eq_of_lt ((d x).1 i).2, zero_add], fun v w => by rw [h x, zr u _ w]; rfl⟩
theorem IsBoxDivision.mon (z : o i = 1) (x) : mon x = mon (d x).1 + .single i (x i) := Finsupp.ext fun v => by
  by_cases w : v = i
  · simp [w, (h.md u x).1, z, Nat.mod_one]
  · simp [w, (h.md u x).2.2 v w]
end
theorem jacquetMap_equivariant {S : Type} [CommRing S] (e : Fin n → ℕ) (F : MvPowerSeries (Fin n) S) (y x) :
    jm e F y x = if mon x ≤ mon y then MvPowerSeries.coeff (mon y - mon x) F else 0 := by simp [jm, MvPowerSeries.coeff_mul_monomial]
def s1 {b : Base} {V : Type} [Fintype V] [DecidableEq V] (e : BoxSides b V) (v : V) (i : Fin n) : BoxSides b (Fin n) where
  e j := Function.update 1 i (e.e j v)
  pos j a := by by_cases h : a = i <;> simp [h, e.pos]
  small := e.small.imp fun _ h => h.mono fun j h => le_trans (Real.log_le_log (by have := e.pos j v; simp [Finset.prod_update_of_mem, this]) (by
    simpa [Finset.prod_update_of_mem, -Nat.cast_prod] using Finset.single_le_prod' (fun a _ => e.pos j a) (Finset.mem_univ v))) h
theorem H_top : Tendsto c.b.H₀ c.UU atTop := tendsto_atTop_mono' _ c.H₀_ge ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp c.τ_top))

variable {π : c.Pt p} {e : BoxSides c.b c.V} {ι : ExponentialSizeIndexSets c.b} {i : Fin n} {Λ Λ' Λ₁ Λ₁' : π.Loc} {t : BoxSides c.b (Fin n)} {f : IndexEquiv₂ Λ'.B Λ.B} {d : IndexEquiv₂ Λ'.o.ix (Λ.o.ix.mul t.ix)}
  {u : c.S.X ((ι.mul c.β).mul e.ix)}
variable (ι i Λ) in
def ky : IndexLabelling (fun j => ι.ι j × (Fin n → ℕ) × (c.X j).G × (Ax → ℕ)) (Λ.I ι) :=
  fun j x => ((x.1.1, Function.update (x.1.2 ·) i 0, Λ.sh j x.2.1, (x.2.2 ·)), x.1.2 i)
theorem labelling_fst_eq_iff {j} {y x : (Λ.I ι).ι j} : (ky ι i Λ j y).1 = (ky ι i Λ j x).1 ↔ y.1.1 = x.1.1 ∧ y.2 = x.2 ∧ ∀ v ≠ i, y.1.2 v = x.1.2 v := by
  simp only [ky, Prod.mk.injEq, (Λ.sh j).apply_eq_iff_eq]
  exact ⟨fun h => ⟨h.1, Prod.ext h.2.2.1 (funext fun v => Fin.ext (congrFun h.2.2.2 v)), fun v w => Fin.ext (by simpa [w] using congrFun h.2.1 v)⟩,
    fun h => ⟨h.1, funext fun v => by by_cases w : v = i <;> simp [w, h.2.2], by rw [h.2.1], by rw [h.2.1]⟩⟩
theorem branch_index_map_injective (j) : Function.Injective (ky ι i Λ j) := fun y x h => have a := labelling_fst_eq_iff.1 (congrArg Prod.fst h)
  Prod.ext (Prod.ext a.1 (funext fun v => by by_cases w : v = i; exacts [w ▸ Fin.ext (congrArg Prod.snd h), a.2.2 v w])) a.2.1
variable (ι f d) in
def eE : IndexEquiv₂ (Λ'.I ι) ((Λ.I ι).mul t.ix) := fun j =>
  { toFun := fun x => (((x.1.1, (d j x.1.2).1), f j x.2), (d j x.1.2).2)
    invFun := fun y => ((y.1.1.1, (d j).symm (y.1.1.2, y.2)), (f j).symm y.1.2)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp }
variable (i f d) in
def OrderMultipleCondition : Prop := ∀ᶠ j in c.UU, (∀ q, Λ.sh j (f j q).1 = Λ'.sh j q.1 ∧ ∀ u, ((f j q).2 u : ℕ) = q.2 u) ∧ IsBoxDivision (d j) ∧ ∀ v ≠ i, t.e j v = 1
variable (i Λ) in
abbrev gi (z : π.w.S.X (Λ.I ι)) := π.w.S.gr (ι := Λ.I ι) (fun j a => (ky ι i Λ j a).2) 1 z
theorem OrderMultipleCondition.ad (h : OrderMultipleCondition i f d) {D} (a : ∀ᶠ j in c.UU, Λ.o.e j i = D j) : DividesNumberBy D (ky ι i Λ') (ky ι i Λ) (eE ι f d) := (h.and a).mono fun j ⟨h, a⟩ x => a ▸
  ⟨Prod.ext (Prod.ext rfl (Prod.ext (funext fun v => by by_cases w : v = i <;> simp [ky, eE, w, (h.2.1.md h.2.2 x.1.2).2.2]) (Prod.ext (h.1 _).1 (funext (h.1 _).2))))
    (h.2.1.md h.2.2 _).1, fun x' => (inj1 h.2.2).trans (by erw [(h.2.1.md h.2.2 _).2.1, (h.2.1.md h.2.2 _).2.1]; rfl)⟩
theorem OrderMultipleCondition.one (h : OrderMultipleCondition i f d) (a : ∀ᶠ j in c.UU, Λ.o.e j i = 1) (z) :
    π.w.S.gr (ι := (Λ.I ι).mul t.ix) (fun _ x => lex x.2) 1 (om _ (eE ι f d) z) = om _ (eE ι f d) (gi i Λ' z) :=
  grading_reindex_comm _ ((h.and a).mono fun j ⟨h, a⟩ x x' => (lex1 h.2.2).trans (by
    erw [(h.2.1.md h.2.2 _).2.1, (h.2.1.md h.2.2 _).2.1, a, Nat.div_one, Nat.div_one]; rfl)) z
variable (π e) in
structure Hy : Prop where
  ws : WholeJetLaws π e
  bar : ∀ Λ : π.Loc, WholeJets Λ e → Bar Λ e fun _ => {u | Fam e u}
theorem grd {z} (H : Hy π e) (G : Λ.Grd u z) (F : Fam e u) (w' : WholeJets Λ' e) (h : OrderMultipleCondition i f d) (w : WholeJets Λ e ∨ ∀ᶠ j in c.UU, ∀ i, e.e j (Sum.inl i) ≤ Λ.o.e j i → t.e j i = 1)
    (a : Λ'.w = Λ.w) : π.w.S.gr (ι := (Λ.I ι).mul t.ix) (fun _ x => lex x.2) 1 (om _ (eE ι f d) (Λ'.bar u)) = π.w.S.cp 1 z :=
  let ⟨e', u', x, y, z⟩ := (H.ws.ex Λ').2 ι u w' F
  G Λ' t f d e' u' _ x y z w (h.mono fun _ h => ⟨h.1, h.2.1, fun _ => by rw [a]⟩)
theorem reindex_graded_eq_copies (H : Hy π e) (F : Fam e u) (w : WholeJets Λ e) (w' : WholeJets Λ' e) (h : OrderMultipleCondition i f d) (a : Λ'.w = Λ.w) :
    om _ (eE ι f d) (gi i Λ' (Λ'.bar u)) = π.w.S.cp 1 (gi i Λ (Λ.bar u)) :=
  (h.ad (.of_forall fun _ => rfl)).gr (d := fun _ x => lex x) (h.mono fun j h x x' l => by
    have := (lt_iff_lt_of_le_iff_le (lex1 h.2.2)).1 l
    erw [(h.2.1.md h.2.2 _).2.1, (h.2.1.md h.2.2 _).2.1] at this
    exact Nat.lt_of_div_lt_div this) (grd H ((H.bar Λ w).val ι u F).1 F w' h (.inl w) a)
abbrev ext (H : Hy π e) (Λ : π.Loc) (t : BoxSides c.b (Fin n)) : π.Loc :=
  { Λ with o := t.mul Λ.o, ψ := (H.ws.loc Λ _).choose, eq := (H.ws.loc Λ _).choose_spec.choose }
theorem whole_extension (H : Hy π e) (w : WholeJets Λ e) : WholeJets (ext H Λ t) e := (H.ws.loc Λ _).choose_spec.choose_spec t ⟨w, .of_forall fun _ _ => rfl⟩
theorem orderMultipleCondition_extension (H : Hy π e) {V : Type} [Fintype V] [DecidableEq V] (r : BoxSides c.b V) (v : V) :
    OrderMultipleCondition (Λ' := ext H Λ (s1 r v i)) (Λ := Λ) (t := s1 r v i) i (fun _ => .refl _) fun _ => dd _ _ :=
  .of_forall fun _ => ⟨fun _ => ⟨rfl, fun _ => rfl⟩, isBoxDivision_boxDivMod, fun _ w => Function.update_of_ne w _ _⟩
variable (e i) in
abbrev t₁ := s1 e (Sum.inl i) i
abbrev up1 (H : Hy π e) (i : Fin n) (Λ : π.Loc) := ext H Λ (t₁ e i)
abbrev E₁ (H : Hy π e) (ι : ExponentialSizeIndexSets c.b) (i : Fin n) (Λ : π.Loc) := eE (Λ' := up1 H i Λ) (Λ := Λ) (t := t₁ e i) ι (fun _ => .refl _) fun _ => dd _ _
theorem o_one (x : Λ.SidesAgreeExceptOrderOne e (· = i)) : ∀ᶠ j in c.UU, Λ.o.e j i = 1 := x.2.mono fun _ a => (a.2 i).trans (if_pos rfl)
theorem up1_ex (H : Hy π e) (x : Λ.SidesAgreeExceptOrderOne e (· = i)) : (up1 H i Λ).SidesAgreeExceptOrderOne e fun _ => False := ⟨x.1, x.2.mono fun j a => ⟨a.1, fun v => by
  change (s1 e _ i).e j v * Λ.o.e j v = _
  rw [a.2]; by_cases w : v = i <;> simp [w, s1]⟩⟩
theorem whole_raise_one (H : Hy π e) (x : Λ.SidesAgreeExceptOrderOne e (· = i)) : WholeJets (up1 H i Λ) e := (H.ws.ex _).1 (up1_ex H x)
theorem exists_reindex_graded_eq_copies (H : Hy π e) (x : Λ.SidesAgreeExceptOrderOne e (· = i)) (F : Fam e u) : ∃ z, om _ (E₁ H ι i Λ) (gi i _ ((up1 H i Λ).bar u)) = π.w.S.cp 1 z := by
  obtain ⟨r, hr⟩ := UltrafilterModuleSystem.ex_long (V := Unit) (H_top (c := c))
  have w := whole_raise_one H x
  have w' := whole_extension (t := s1 r () i) H w
  have cd := orderMultipleCondition_extension (Λ := up1 H i Λ) (i := i) H r ()
  haveI : ∀ j v, NeZero ((t₁ e i).e j v) := fun j v => ⟨((t₁ e i).pos j v).ne'⟩
  refine (cd.ad (D := fun j => (t₁ e i).e j i) ((o_one x).mono fun j a => (congrArg _ a).trans (mul_one _))).ex (E₁ H ι i Λ) (fun _ m => m i) (k := fun j a => (ky ι i Λ j a).1) ?_
    (reindex_graded_eq_copies H F w w' cd rfl) (((lw _).gr_gr _ _ 1 1 (fb _) (fb _) (fun _ _ _ => id) _).trans (by rw [mul_one])) fun m => ?_
  · filter_upwards [o_one x, orderMultipleCondition_extension (Λ := Λ) (i := i) H e (Sum.inl i), (orderMultipleCondition_extension (i := i) H e (Sum.inl i)).ad (ι := ι) (o_one x)] with j a h k
    have z : ∀ y : (Λ.I ι).ι j, (y.1.2 i : ℕ) = 0 := fun y => Nat.lt_one_iff.1 ((y.1.2 i).2.trans_eq a)
    exact ⟨fun y y' l => branch_index_map_injective j (Prod.ext l ((z y).trans (z y').symm)), fun _ _ => (inj1 h.2.2).2, fun y => Prod.ext (congrArg Prod.fst (k y).1).symm
      ((h.2.1.md h.2.2 _).2.1.trans ((congrArg (_ / ·) a).trans (Nat.div_one _))).symm, fun _ _ => Fin.val_add _ _⟩
  set Λ₂ := ext H (up1 H i Λ) (s1 r () i)
  have q : π.w.S.AsymptoticMatrixCondition (ι := Λ₂.I ι) (κ := Λ₂.I ι) fun j => UltrafilterModuleSystem.sM _ ι Λ₂.o i (m · i) j ⊗ₖ (1 : Matrix (Λ.B.ι j) _ _) := (lw _).quasiIso_kronecker _ _ (by
    refine UltrafilterModuleSystem.quasiIso_mul_matrix (ν := Λ₂.o.ix) (ψ := fun j => Vl.CyclicPolynomialModule _ _) (fun ε z => (UltrafilterModuleSystem.inv_le hr ε z).mono fun j k a' a₀ v => ?_) (by
      simp only [Vl.atM_diag, MvPolynomial.X_pow_eq_monomial]; exact UltrafilterModuleSystem.quasiInvertible_cyclicMatrix _)
    rw [diagonal_apply]; split_ifs
    · refine (Nat.cast_le.2 (Vl.deg_X _ _ _)).trans ?_
      split_ifs with u
      · subst u
        refine (Nat.cast_le.2 ((m j _).2.le.trans (Nat.le_mul_of_pos_right _ (Λ.o.pos j i)))).trans ?_
        rw [show Λ₂.o.e j i = r.e j () * ((t₁ e i).e j i * Λ.o.e j i) from congrArg (· * _) (Function.update_self ..), Nat.cast_mul (r.e j ()), ← mul_assoc]
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by simpa using k ())
      · rw [Nat.cast_zero]; positivity
    · rw [MvPolynomial.degreeOf_zero, Nat.cast_zero]; positivity) .one
  have s : ∀ j (y x : (Λ₂.I ι).ι j), (UltrafilterModuleSystem.sM π.o.O ι Λ₂.o i (m · i) j ⊗ₖ (1 : Matrix (Λ.B.ι j) _ _)) y x =
      if y.1.1 = x.1.1 ∧ y.2 = x.2 ∧ mon y.1.2 = mon x.1.2 + .single i (m j i) then 1 else 0 := fun j y x => by
    by_cases a : y.1.1 = x.1.1 <;> by_cases a' : y.2 = x.2 <;>
      simp [truncatedMulMatrix, diagonal_apply, one_apply, a, a', MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, add_comm, eq_comm]
  have s' : ∀ j (y x : (Λ₂.I ι).ι j), (y.1.1 = x.1.1 ∧ y.2 = x.2 ∧ mon y.1.2 = mon x.1.2 + .single i (m j i)) ↔
      ky ι i Λ₂ j y = ((ky ι i Λ₂ j x).1, (ky ι i Λ₂ j x).2 + m j i) := fun j y x => by
    rw [Prod.ext_iff (x := ky _ _ _ _ _), labelling_fst_eq_iff, and_assoc, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨fun v w => Fin.ext (by simpa [w] using DFunLike.congr_fun h v), by simpa [ky] using DFunLike.congr_fun h i⟩,
      fun h => Finsupp.ext fun v => by by_cases w : v = i; exacts [by simpa [w, ky] using h.2, by simp [w, h.1 v w]]⟩
  refine ⟨_, q, ?_, .of_forall fun j y x => (s j y x).trans (by rw [ite_congr (propext (s' j y x)) (fun _ => rfl) fun _ => rfl]; congr)⟩
  rw [gi, grading_congr_of_le_iff (d' := fun j a => (ky ι i Λ₂ j a).2 + m j i) (.of_forall fun _ _ _ => by simp), ← graded_op_comm (d' := fun j a => (ky ι i Λ₂ j a).2) q
    (.of_forall fun j y x a => congrArg Prod.snd ((s' j y x).1 (by_contra fun z => a ((s j y x).trans (if_neg z))))), H.ws.mul Λ₂ ι u i _ _ w' F q s]
  exact congrFun (grading_congr_of_le_iff (.of_forall fun _ _ _ => by simp)) _
end X

end TranscendenceDegreeOne.E
