import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.LongMap
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.ColumnAddition
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.UpwardStep

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory.FiniteVariables
theorem end_abs {Y : Type*} [MetricSpace Y] [Hadamard Y] [HCone Y] {σ τ κ : Y → Y} {a x p : Y} {η : ℝ} (i : Iso σ) (i' : Iso τ) (i'' : Iso κ) (f : σ p = p)
    (d : dist p (a ⊞₂ x) ≤ η) (fa : τ a = a) (fx : τ x = x) (kx : κ x = x) (e : ∀ y, σ (κ (τ y)) = τ (σ y)) (q : Perp {x} {κ a, a}) : dist (κ a) a ≤ 4 * η := by
  have t : τ (a ⊞₂ x) = a ⊞₂ x := by rw [i'.box, fa, fx]
  have u := dist_triangle_left (σ (a ⊞₂ x)) (a ⊞₂ x) p
  have w := dist_triangle_right (τ (σ (a ⊞₂ x))) (σ (a ⊞₂ x)) (a ⊞₂ x)
  rw [← congrArg (dist · (σ _)) f, i.dist_eq] at u
  rw [← congrArg (dist (τ _)) t, i'.dist_eq, ← e, t, i.dist_eq, i''.box, kx, box_comm _ x, box_comm _ x, q.assoc.2.2.2, box_comm x] at w
  linarith
variable {v : Win c.F} {x j : ℕ} {R : Type} [CommRing R]
omit [Fact l.Prime] in
theorem pattern_zero_at (y : TensorCoordinates₂ g δ R) : (pat (c := c) true 0 0 x 0 j).at y = .lin (1 + ∑ α, single ((Uz δ).at _ α) (r0 _ x) (tn y α)) := by
  refine Aff.ext ?_ (by simp [Lp.at, pat, Aff.lin])
  change ∑ t, _ = _ + _
  rw [Fintype.sum_option]
  refine congrArg₂ _ (by simp [pat]) (Fintype.sum_bijective _ boundedSumIndex_bijective _ _ fun α => ?_).symm
  ext r' r
  simp only [pat, Option.elim, cond_true, Matrix.smul_apply, map_apply, arr, single_apply, tensorEntry_eq_apply_index, ← ite_and, has_zero_zero_iff_eq_trivial_row, smul_eq_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite,
    mul_one, mul_zero]
  refine if_congr ⟨?_, fun ⟨⟨a, b, p, q⟩, _, u⟩ => ⟨Prod.ext (congrArg Subtype.val (boundedSumIndex_bijective.1 (a₂ := ⟨_, a⟩) (funext fun s =>
    Option.some_injective _ ((u s).symm.trans ((boundedSumIndex_spec ⟨_, a⟩).1 s))))) p.symm, Prod.ext b.symm q.symm⟩⟩ rfl rfl
  rintro ⟨rfl, rfl⟩
  exact ⟨⟨α.2, rfl, rfl, rfl⟩, (boundedSumIndex_spec α).2, (boundedSumIndex_spec α).1⟩
omit [Fact l.Prime] in
theorem cov_pattern_zero (n : x ≠ 0) : Cx.Cov (c := c) (pat true 0 0 x 0) := ⟨0, (c.J_top.eventually_gt_atTop x).mono fun j q => ⟨fun t r => by
  cases t <;> simp only [pat, Option.elim, cond_true, Aff.one_a, Aff.one_b, one_apply, arr] <;> constructor <;> intro <;> (try split_ifs) <;> simp, fun S _ y => by
  simp only [pattern_zero_at]
  refine ⟨(IsNilpotent.isUnit_one_add ⟨2, ?_⟩).map _, fun t u => ((map_mul Aff.lin _ _).symm.trans (congrArg _ ?_)).trans (map_mul Aff.lin _ _)⟩
  · rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => single_mul_single_of_ne _ _ _ _ (fun e => n ((of_iff q _).1 (congrArg Prod.snd e).symm).symm) _
  · change (tens (C := Unit) t u).a * _ = _ * (tens (C := Unit) t u).a
    rw [mul_add, add_mul, mul_one, one_mul, tens_col, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun α _ => Matrix.ext fun r r' => ?_)
    by_cases e : r = (Uz δ).at _ α
    · rw [e, single_mul_apply_same, tens_base (x := x) (has_zero_zero_iff_eq_trivial_row.2 rfl)]; simp [single_apply, Pi.single_apply, eq_comm]
    · rw [single_mul_apply_of_ne _ _ _ _ _ e, single_apply_of_row_ne (Ne.symm e)]⟩⟩
variable {e : BoxSides c.b c.V} {s M m N : ℕ → ℕ} {o : BoxSides c.b (Fin n)} {ι ν : ExponentialSizeIndexSets c.b}
omit [Fact l.Prime] in
theorem inducedMatrix_congr₃ {h h'} (e : h j = h' j) : bA v R h j = bA v R h' j := by rw [bA, bA, e]
omit [Fact l.Prime] in
theorem value_unique₃ {Ψ : c.cov.CoverModuleFamily ν} {y z z'} (a : c.bk.Val (ι := ι) (e := e) Ψ y z) (b : c.bk.Val Ψ y z') : z = z' :=
  dist_le_zero.1 ((c.bk.lip Ψ y z y z' a b).1.trans_eq (dist_self y))
variable (v) in
def SmallColumnMultiplesKeepAtoms : Prop := ∀ N (y₀ : Lt) (b₀ : ∀ j, Matrix (c.LevelRowIndex j) (c.toRc.Co j) ℤ) (i B₀ : ℕ), (∀ j r q, (b₀ j r q).natAbs ≤ B₀ ∧ (q ≠ ((), Fin.ofNat _ i) → b₀ j r q = 0)) →
  IsPowerInCellRange (c := c) N → (∀ᶠ j in c.UU, c.μ () j ≤ N j * c.τ j ^ 2) → c.S.op (bA v K fun j => ⟨1, b₀ j⟩) (ind c.S (letterAtom v N y₀)) = ind c.S (letterAtom v N y₀)
variable (z : CarrierHypotheses v) (J : c.Jets) (S : Sds (c := c) v) (AT : SmallColumnMultiplesKeepAtoms v)
include z
omit [Fact l.Prime] in
theorem ord_of (L : L0 v e s M) (b : ScaleComparison c 4 s m) (b' : ScaleComparison c 4 m M) : (∀ᶠ j in c.UU, 1 ≤ m j ∧ m j ≤ c.Q j ^ c.lam) ∧ ScaleComparison c 2 (c.wt (Rc.pw v 1)) m :=
  ⟨((th_num z.I L.1).and ((powerGap_iff_eventually_mul_pow_le.1 b).and (lt' (i'' := 0) b' L.2.2))).mono fun j ⟨t, p, q⟩ =>
    ⟨(Nat.mul_pos t.2.2.2.1 (pow_pos t.1 _)).trans_le p, by rw [pow_zero, mul_one] at q; exact_mod_cast q⟩, lt' L.1.2.1 b⟩
omit [Fact l.Prime] in
theorem kronecker_one_of_powerInCellRange (d : IsPowerInCellRange (c := c) N) (i a x) : k1 v N N i a x True = letterAtom v N ⟨i, a, x⟩ := by
  have : cell₃ v N N ⟨i, a, x⟩ = 0 := ((pt_congr (s := ut c.toRc) sm_unit ((pos_N d).mono fun j p => ⟨fun _ _ _ => rfl, fun _ _ _ => funext fun α =>
    (Nat.div_eq_of_lt (Nat.mod_lt _ p)).trans (Nat.div_eq_of_lt (Nat.mod_lt _ p)).symm⟩)).symm.trans pt_unit)
  rw [← kap_eq z.H z.I, kap, this, zero_box]
include J S AT
theorem fixed_by_columnAddition (L : L0 v e s M) (d : IsPowerInCellRange (c := c) N) (q : ∀ᶠ j in c.UU, c.μ () j ≤ N j * c.τ j ^ 2) (r : c.NodeClassWithJet) (i y₀) {y : CarrierSpace v e} (a : Car s M (letterAtom v N y₀) y)
    {Ψ : c.cov.CoverModuleFamily ν} {w} (V : c.bk.Val Ψ y w) : o₁ c.S ν (r.bA v K (trA x i)) w = w := by
  have b : ScaleComparison c 4 s (s * c.τ ^ 4) := powerGap_iff_eventually_mul_pow_le.2 (.of_forall fun j => le_rfl)
  have b' : ScaleComparison c 4 (s * c.τ ^ 4) M := powerGap_iff_eventually_mul_pow_le.2 ((powerGap_iff_eventually_mul_pow_le.1 L.2.1).mono fun j q => le_of_eq_of_le (by simp only [Pi.mul_apply, Pi.pow_apply]; ring) q)
  have O := ord_of z L b b'
  obtain ⟨o, so⟩ := c.ex_sd (Fin n) O.1
  obtain ⟨D⟩ := J.ex _ r.mem 0
  obtain ⟨t, k, -⟩ := S.ex r _ o _ (cov_columnAddition x i) ((O.1.and so).mono fun j p => ⟨p.1.1, p.1.2, fun i => (p.2 i).le⟩) O.2
  have u : c.S.AsymptoticMatrixCondition (r.bA v K (trA x i)) := quasiInvertible_of_isUnit ((cov_columnAddition x i).choose_spec.mono fun j p => isUnit_inducedMatrix (p.2 _ _).1)
  have C := fun ν (Ψ : c.cov.CoverModuleFamily ν) => J.cst e Ψ _ y a.1.1.1 u
  obtain ⟨w₁, w₂, p₁, p₂, p⟩ := J.val _ r.mem 0 e o _ (J.jet D o).1 (fil_of z.I L.1 a.1.1 so (lt' b le0)) _ y ((C _ Ψ).1.2 a.1.1) a.1.1
  have := S.car r _ o _ _ _ e s M _ _ y y _ _ (cov_columnAddition x i) L.1 L.2.2 so (J.jet D o).1 b b' (flatFrame_columnAddition _ x i _ o (k.mono fun _ p => p.2.1)) a a p₂ p₂
  have f : c.S.op (r.bA v K (trA x i)) (ind c.S (letterAtom v N y₀)) = ind c.S (letterAtom v N y₀) := by
    simp only [NodeClassWithJet.bA, columnAddition_at]
    exact AT _ y₀ _ i 1 (fun j r q => ⟨by rw [single_apply]; split_ifs <;> simp, fun n => single_apply_of_col_ne _ _ n.symm _⟩) d q
  rw [f, dist_self] at this
  rw [value_unique₃ p₁ ((C _ _).2 _ p₂)] at p
  have g := (C _ Ψ).2 w V
  rw [dist_le_zero.1 (p.symm.trans_le this)] at g
  exact value_unique₃ g V
theorem highLow_end_condition (H : TwoLevelData v) (sj : H.IsJetSystem) : H.End := by
  have d : IsPowerInCellRange (c := c) H.N := (H.dvd.and (H.L.nn z.I le_rfl).1).mono fun _ a => a.1.1.trans a.2
  have q := H.dvd.mono fun _ a => a.2.2
  refine ⟨kronecker_one_of_powerInCellRange z d, fun x n y y' η i a f A p b => ?_⟩
  have L := H.L.l0
  have L' := H.L'.l0
  have O := ord_of z L' H.le.2.1 H.le.2.2
  have O' : Cx.Ord H.o H.m := (O.1.and H.jet.1).mono fun j p => ⟨p.1.1, p.1.2, fun i => (p.2 i).le⟩
  have V : ∀ y : CarrierSpace v H.e', Fam H.e' y → c.bk.Val H.Ψ y (H.r y) := fun y f =>
    let ⟨w, _, p, _⟩ := J.val _ H.s.mem 0 _ _ _ H.jet.2 (fil_of z.I L'.1 f H.jet.1 (lt' H.le.2.1 le0)) y y f f; epsilon_spec ⟨w, p⟩
  have m₁ : k1 v H.N H.N (2 * δ) δ 0 True ∈ CarrierDomain v H.e H.u H.M := ⟨rowCarrier_mem_hull z p1_inj, y, kronecker_one_of_powerInCellRange z d _ _ _ ▸ a⟩
  have e₁ : cr H.e H.u H.M (k1 v H.N H.N (2 * δ) δ 0 True) = y := carrier_unique z L (isCarrier_carrier m₁) (kronecker_one_of_powerInCellRange z d _ _ _ ▸ a)
  obtain ⟨m₂, e₂⟩ := mem_domain_and_reading_eq z L' (rowCarrier_mem_hull z p1_inj) (con_base (N := H.N) (μ := H.N) (x := x) (B := True) z.H z.I z.Mo)
  have r₁ := rl1 z L L'.1 H.le.1
  have f₁ := r₁.fam _ m₁
  have a₂ := isCarrier_carrier m₂
  have xb : ∀ y ∈ ({x} : Set ℕ), y < x + 1 := fun _ a => a ▸ x.lt_succ_self
  have g₁ := fun n' => r₁.off z p1_inj m₁ boundedMultiplier_one (spareCopy_notMem (a := n') xb) fun _ => n.symm
  have g₂ := (rl0 z L').free z p1_inj m₂ d xb fun _ => rfl
  rw [e₂, show kw v _ _ _ _ = _ from kronecker_one_of_powerInCellRange z d 0 0 x] at a₂ g₂
  simp only [e₁] at f₁ g₁
  generalize cn c.S H.e' (letterAtom v H.N ⟨0, 0, x⟩) = x₀ at *
  obtain ⟨-, w, u, e₃⟩ := (up_iff_eq_lift z L.1 L'.1 H.le.1 a.1.1 _).2 rfl
  have V₁ := (c.bk.up H.Ψ y _ a.1.1.1 f.1 u).2 (e₃ ▸ V _ f₁)
  rw [← e₃] at V₁
  obtain ⟨t, k, -⟩ := S.ex H.s _ _ _ (S.col i).1 O' O.2
  have k' := epsilon_spec ((S.ex H.s _ _ _ (cov_pattern_zero n) O' O.2).imp fun _ a => a.1)
  have k'' := flatFrame_columnAddition H.s.e x i _ _ (k.mono fun _ p => p.2.1)
  have Q : ∀ {T t}, IsConstantInFlatFrames v H.s.z H.o T t → c.S.AsymptoticMatrixCondition t := fun k => quasiInvertible_of_isUnit (k.mono fun _ p => p.1)
  have kx : c.S.op t (H.r x₀) = H.r x₀ := dist_le_zero.1 ((S.car H.s _ _ _ _ _ _ _ _ _ _ _ _ _ _ (S.col i).1 L'.1 L'.2.2 H.jet.1 H.jet.2 H.le.2.1 H.le.2.2 k a₂ a₂
      (V _ a₂.1.1) (V _ a₂.1.1)).trans_eq (dist_eq_zero.2 (by
    simp only [NodeClassWithJet.bA, col_at]
    refine AT _ _ _ i (∑ α, (tn H.s.e α).natAbs) (fun j r q => ⟨?_, fun n => ?_⟩) d q <;> rw [Matrix.sum_apply]
    · exact (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => by rw [single_apply]; split_ifs <;> simp)
    · exact Finset.sum_eq_zero fun α _ => single_apply_of_col_ne _ _ n.symm _)))
  have bx := fun y f y' f' => (sj.see.isoOn.2 y f y' f').2
  have io := c.K.S.op_iso _ (Q k)
  refine ⟨t, _, k, V₁, end_abs A.iso (c.K.S.op_iso _ (Q k'')) io A.sum ?_ (fixed_by_columnAddition z J S AT L d q _ i _ a V₁) (fixed_by_columnAddition z J S AT L' d q _ i _ a₂ (V _ a₂.1.1)) kx (fun y => ?_) ?_⟩
  · rwa [← bx _ f₁ _ f, ← bx _ f₁ _ a₂.1.1, sj.see.iso _ (sj.see.cn.box f₁ f) _ (sj.see.cn.box f₁ a₂.1.1), p.assoc.2.2.2]
  · refine (op_op_eq_of_mul_eq (Q k') (Q k) (Q (S.mul _ _ _ _ _ _ k' k)) q1 (.of_forall fun _ => (mul_one _).symm) _).trans
      ((congrArg _ (op_op_eq_of_mul_eq q1 (Q k'') (Q k'') q1 (.of_forall fun _ => by rw [one_mul, mul_one]) y)).trans
      ((op_op_eq_of_mul_eq (Q (S.mul _ _ _ _ _ _ k' k)) (Q k'') (Q k'') (Q k') (S.uniq _ _ _ _ _ _ (S.mul _ _ _ _ _ _ (S.mul _ _ _ _ _ _ k' k) k'') (S.mul _ _ _ _ _ _ k'' k') ?_) _).trans
        (congrArg _ (congrArg _ (c.K.S.op_one y)))))
    filter_upwards [(cov_pattern_zero (c := c) n).choose_spec, (S.col i).1.choose_spec, (cov_columnAddition (c := c) x i).choose_spec] with j u₁ u₂ u₃
    have u₁ := (u₁.2 _ H.s.e).1
    have u₂ := (u₂.2 _ H.s.e).1
    have u₃ := (u₃.2 _ H.s.e).1
    simp only [Pi.mul_apply]
    rw [← blockAction_mul _ _ _ u₂ u₁, ← blockAction_mul _ _ _ u₃ (u₂.mul u₁), ← blockAction_mul _ _ _ u₁ u₃]
    refine inducedMatrix_congr₃ ?_
    simp only [Pi.mul_apply, pattern_zero_at, col_at, columnAddition_at]
    exact Aff.ext (by simp [Aff.lin]) (by simp [Aff.lin, Matrix.add_mul, Matrix.sum_mul, add_comm])
  · have ce := fun n' => sh_cen (c := c) boundedMultiplier_one (spareCopy_notMem (a := n') xb)
    have kT := fun n' => S.cen _ H.s.mem H.o _ (ce n')
    have ov := fun n' y (f : Fam H.e' y) => J.cst H.e' H.Ψ _ y f.1 (q_both (v := v) (ce n').1)
    have ov' := fun n' y f => value_unique₃ (V _ ((ov n' y f).1.2 f)) ((ov n' y f).2 _ (V y f))
    have ch := (g₂.map sj.see fun n' => (ov n' _ a₂.1.1).1.2 a₂.1.1).2
    simp only [ov' _ _ a₂.1.1, sj.see.isoOn.zero sj.see.cn] at ch
    have fa := fun n' => (ov' n' _ f₁).symm.trans (congrArg H.r (g₁ n'))
    have z₀ : ip (H.r x₀) (H.r (lf H.e' y)) = 0 := (sj.see.ip a₂.1.1 f₁).trans (p.symm.ip0 (by simp) rfl)
    refine ch.perp (fun n' => c.K.S.op_iso _ (Q (kT n'))) ?_
    rintro _ (rfl | rfl)
    · refine ⟨fun n' => (op_op_eq_of_mul_eq (Q (kT n')) (Q k) (Q k) (Q (kT n')) (S.uniq _ _ _ _ _ _ (S.mul _ _ _ _ _ _ (kT n') k) (S.mul _ _ _ _ _ _ k (kT n')) ?_) _).trans (congrArg _ (fa n')),
        by rw [← kx]; exact ((io.cone_inner_map_map _ _).trans z₀).ge⟩
      filter_upwards [(S.col i).1.choose_spec, (ce n').1] with j u₂ u₁
      have u₂ := (u₂.2 _ H.s.e).1
      have u₁ : IsUnit (Aff.lin (sh c {x} (sp (x + 1) n') 1 true j) : c.LevelAffineMap j ℤ) := (u₁ true).1.map _
      simp only [Pi.mul_apply]
      rw [show both v ℂ (sh c {x} (sp (x + 1) n') 1) = _ from (inducedMatrix_linear (sh c {x} (sp (x + 1) n') 1 true)).symm, ← blockAction_mul _ _ _ u₂ u₁, ← blockAction_mul _ _ _ u₁ u₂]
      refine inducedMatrix_congr₃ ?_
      simp only [Pi.mul_apply, col_at]
      refine Aff.ext (by simp) ?_
      simp only [Aff.mul_b, Aff.lin, MonoidHom.coe_mk, OneHom.coe_mk, sh, Pi.one_apply, one_smul, Matrix.mul_sum, Matrix.mul_zero, add_zero, zero_add]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Matrix.add_mul, Matrix.one_mul, left_eq_add]
      ext r r'
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases e : (Uz δ).at _ α = s
      · exact mul_eq_zero_of_left (if_neg fun q => absurd ((le_spareCopy.trans_eq q.2.2.symm).trans_eq (show (s.2 : ℕ) = 0 by rw [← e]; exact Nat.zero_mod _)) (by omega)) _
      · exact mul_eq_zero_of_right _ (single_apply_of_row_ne e _ _ _)
    · exact ⟨fa, z₀.ge⟩

end TranscendenceDegreeOne.E.Ca
