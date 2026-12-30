import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.MultipleOfOrder
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsAtReading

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
theorem ite_congr_of_iff_of_eq {T : Type} {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} {a a' b b' : T} (h : P ↔ Q) (k : a = a') (l : b = b') : ite P a b = ite Q a' b' := if_congr h k l
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι ι' κ κ' μ ν ν' B B' : ExponentialSizeIndexSets b} {o t : BoxSides b (Fin n)} {i : Fin n}
theorem conjugation₂ (E : IndexEquiv₂ ι ι') (E' : IndexEquiv₂ κ κ') {θ : Mat R κ ι} {θ' : Mat R κ' ι'} (q : S.AsymptoticMatrixCondition θ') (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ y x, θ j y x = θ' j (E' j y) (E j x)) :
    S.AsymptoticMatrixCondition θ ∧ ∀ z, om S E' (S.op θ z) = S.op θ' (om S E z) :=
  have q' : S.AsymptoticMatrixCondition θ := (((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv fun j => (E' j).symm).mul q).mul (.equiv E)).nr (.of_eq (h.mono fun j h => by
    rw [MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]; ext y x; exact (h y x).symm))
  ⟨q', op_op_eq_of_mul_eq₂ (.equiv E') q' q (.equiv E) (h.mono fun j h => by rw [MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]; ext y x; simp [h])⟩
theorem asc (y : S.X ι) : om S (ι := (ι.mul ν).mul μ) (κ := ι.mul (ν.mul μ)) (fun _ => .prodAssoc _ _ _) (S.cp 1 (S.cp 1 y)) = S.cp 1 y :=
  ((lw S).cp_cp 1 1 y).trans (congrArg (S.cp · y) (funext₂ fun _ _ => mul_one _))
theorem graded_rename₂ (d : IndexDegree ι) (r y) : S.gr d 1 (S.ren r y) = S.ren r (S.gr d 1 y) := by
  rw [← renaming_one_apply₂ (S.gr d 1 (S.ren r y)), (lw S).grading_rename_compat d 1 1 r y (fb _), ← congrArg (fun y => S.ren r (S.gr d 1 y)) (renaming_one_apply₂ y), (lw S).grading_rename_compat d 1 r 1 y (fb _)]
  simp
theorem cpr (r) (y : S.X ι) : S.ren r (S.cp (ν := ν) 1 y) = S.cp 1 (S.ren r y) := by
  rw [← renaming_one_apply₂ (S.cp 1 (S.ren r y)), (lw S).rename_copies_rename₂, ← congrArg (fun y => S.ren r (S.cp 1 y)) (renaming_one_apply₂ y), (lw S).rename_copies_rename₂]
  simp
variable (ι o t) in
def eB : IndexEquiv₂ (ι.mul (t.mul o).ix) ((ι.mul o.ix).mul t.ix) := fun _ => ((Equiv.refl _).prodCongr (dd _ _)).trans (Equiv.prodAssoc _ _ _).symm
variable (ι ν μ) in
def swapIndexEquiv : IndexEquiv₂ ((ι.mul ν).mul μ) ((ι.mul μ).mul ν) := fun _ => ⟨fun a => ((a.1.1, a.2), a.1.2), fun a => ((a.1.1, a.2), a.1.2), fun _ => rfl, fun _ => rfl⟩
variable (ι o t B) in
def eA : IndexEquiv₂ ((ι.mul (t.mul o).ix).mul B) (((ι.mul o.ix).mul B).mul t.ix) := fun j => ((eB ι o t j).prodCongr (.refl _)).trans (swapIndexEquiv (ι.mul o.ix) B t.ix j)
variable (i)
def gm (y : S.X (ι.mul (t.mul o).ix)) := om S (eB ι o t) (S.gr (ι := ι.mul (t.mul o).ix) (fun _ a => a.2 i) 1 y)
def GradedReindexing (z : S.X ((ι.mul (t.mul o).ix).mul B)) := om S (eA ι B o t) (S.gr (ι := (ι.mul (t.mul o).ix).mul B) (fun _ a => a.1.2 i) 1 z)
variable {i}
theorem gm_le (y y' : S.X (ι.mul (t.mul o).ix)) : dist (gm i y) (gm i y') ≤ dist y y' :=
  ((reindex_isometry_surjective _).1.1.dist_eq _ _).trans_le (by simpa using ((lw S).gr_lip _ 1).1.dist_le_mul y y')
theorem qk {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (ν : ExponentialSizeIndexSets b) : S.AsymptoticMatrixCondition (ι := ι.mul ν) (κ := κ.mul ν) fun j => θ j ⊗ₖ (1 : Matrix (ν.ι j) _ _) := (lw S).quasiIso_kronecker _ _ q .one
theorem ne1 {I T : Type} [DecidableEq I] [Ring T] {a : T} {y x : I} (h : a * (1 : Matrix I I T) y x ≠ 0) : y = x := by_contra fun u => h (by simp [one_apply, u])
theorem gm_op {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (r) {y z} (h : gm i y = S.cp 1 z) :
    gm i (S.op (ι := ι.mul (t.mul o).ix) (κ := κ.mul (t.mul o).ix) (fun j => θ j ⊗ₖ (1 : Matrix ((t.mul o).ix.ι j) _ _)) (S.ren r y)) =
      S.cp 1 (S.op (ι := ι.mul o.ix) (κ := κ.mul o.ix) (fun j => θ j ⊗ₖ (1 : Matrix (o.ix.ι j) _ _)) (S.ren r z)) := by
  rw [gm, graded_op_comm (ι := ι.mul (t.mul o).ix) (d := fun _ a => a.2 i) (qk q _) (.of_forall fun j y x a => by rw [ne1 a]), (conjugation₂ (eB ι o t) (eB κ o t) (θ := fun j => θ j ⊗ₖ (1 : Matrix ((t.mul o).ix.ι j) _ _)) (qk (qk q o.ix) t.ix) (.of_forall fun j y x => by
    simp only [kroneckerMap, of_apply, one_apply, mul_ite, mul_one, mul_zero, ← ite_and]
    exact ite_congr_of_iff_of_eq (((dd _ _).apply_eq_iff_eq.symm.trans Prod.ext_iff).trans and_comm) rfl rfl)).2, graded_rename₂, om, ← (lw S).rename_operator_comm _ _ (.equiv _), ← om, ← gm, h, cpr, op_copies_left (qk q _)]
theorem gradedMap_rename_eq_copy (r) {y : S.X ((ι.mul (t.mul o).ix).mul B)} {z} (h : GradedReindexing i y = S.cp 1 z) : GradedReindexing i (S.ren r y) = S.cp 1 (S.ren r z) := by
  rw [GradedReindexing, graded_rename₂, om, ← (lw S).rename_operator_comm _ _ (.equiv _), ← om, ← GradedReindexing, h, cpr]
theorem gradedMap_jetMatrix_eq_copy (F : ∀ j, Matrix (κ.ι j × B'.ι j) (ι.ι j × B.ι j) (MvPowerSeries (Fin n) (R j))) {θ₁ : Mat R ((κ.mul (t.mul o).ix).mul B') ((ι.mul (t.mul o).ix).mul B)}
    {θ : Mat R ((κ.mul o.ix).mul B') ((ι.mul o.ix).mul B)} (q : S.AsymptoticMatrixCondition θ) (a : ∀ᶠ j in (b.U : Filter ℕ), o.e j i = 1 ∧ ∀ v ≠ i, t.e j v = 1)
    (h₁ : ∀ j y x, θ₁ j y x = jm _ (F j (y.1.1, y.2) (x.1.1, x.2)) y.1.2 x.1.2) (h : ∀ j y x, θ j y x = jm _ (F j (y.1.1, y.2) (x.1.1, x.2)) y.1.2 x.1.2)
    {y z} (w : GradedReindexing i y = S.cp 1 z) : GradedReindexing i (S.op θ₁ y) = S.cp 1 (S.op θ z) := by
  obtain ⟨q₀, u⟩ := conjugation₂ (eA ι B o t) (eA κ B' o t) (qk q t.ix) (.of_forall fun _ _ _ => rfl)
  rw [GradedReindexing, growth_bound (ι := (ι.mul (t.mul o).ix).mul B) (d := fun _ a => a.1.2 i) q₀ (a.mono fun j a y x => ⟨fun l => ?_, ?_⟩), u, ← GradedReindexing, w, op_copies_left q]
  · rw [h₁, jacquetMap_equivariant, if_neg fun z => l.not_ge (z i)]
  change θ j ((y.1.1, (dd _ _ y.1.2).1), y.2) ((x.1.1, (dd _ _ x.1.2).1), x.2) * (1 : Matrix _ _ _) (dd _ _ y.1.2).2 (dd _ _ x.1.2).2 = _
  have m := fun y : (t.mul o).ix.ι j => ((isBoxDivision_boxDivMod.md a.2 y).2.1.trans (congrArg (_ / ·) a.1)).trans (Nat.div_one _)
  rw [one_apply, mul_ite, mul_one, mul_zero]
  refine if_ctx_congr ((inj1 a.2).trans (by rw [m, m])) (fun z => ?_) fun _ => rfl
  rw [h, h₁, jacquetMap_equivariant, jacquetMap_equivariant, isBoxDivision_boxDivMod.mon a.2 a.1 y.1.2, isBoxDivision_boxDivMod.mon a.2 a.1 x.1.2, show (y.1.2 i : ℕ) = x.1.2 i from z, add_tsub_add_eq_tsub_right]
  exact ite_congr_of_iff_of_eq (add_le_add_iff_right _).symm rfl rfl
theorem gradedMap_copy (x : S.X ι) : GradedReindexing (o := o) (t := t) (B := B) i (S.cp 1 (S.cp 1 x)) = S.cp 1 (S.cp 1 (S.cp 1 x)) := by
  rw [GradedReindexing, graded_copy_left (ι := ι.mul (t.mul o).ix) (fun _ a => a.2 i), graded_copy_right (ν := (t.mul o).ix) fun _ a => a i]
  refine (reindex_isometry_surjective _).1.1.injective (.trans ?_ (asc _).symm)
  refine (reindex_isometry_surjective _).1.1.injective (.trans ?_ (asc _).symm)
  obtain ⟨y, h⟩ := (reindex_isometry_surjective (S := S) (ι := ι.mul ((t.mul o).ix.mul B)) (κ := (ι.mul (t.mul o).ix).mul B) fun _ => (Equiv.prodAssoc _ _ _).symm).2 (S.cp 1 (S.cp 1 x))
  have := asc (ν := (t.mul o).ix) (μ := B) x
  rw [← h, reindex_reindex_trans] at this
  simp only [Equiv.symm_trans_self, om, Equiv.coe_refl, MumfordTateTateForms.N.functionMatrix_id, (lw S).op_one] at this
  rw [← h, reindex_reindex_trans, reindex_reindex_trans, reindex_reindex_trans, this]
  refine op_copies_one_of_into (into1 x) (.equiv _) rfl (.of_forall fun j q' q => ⟨if q' = ((dd _ _ q.1).1, q.2, (dd _ _ q.1).2) then 1 else 0, 1, rfl, fun a' a => ?_⟩)
  simp only [one_apply, ite_mul, one_mul, zero_mul, ← ite_and, mx]
  exact ite_congr_of_iff_of_eq (Prod.ext_iff.trans and_comm) rfl rfl
theorem pcG {z : S.X ((ι.mul (t.mul o).ix).mul B)} {y} (h : S.IsDirectSumOfPieces z y) : S.IsDirectSumOfPieces (om S (swapIndexEquiv _ t.ix B) (GradedReindexing i z)) fun q => gm i (y q) := by
  have e : blockDiagonalFamily (R := R) (ν := B) (fun j _ => mx _ (eB ι o t j)) = fun j => mx _ ((eB ι o t j).prodCongr (.refl _)) := by
    funext j; ext y x
    simp only [blockDiagonal_apply, mx, ← ite_and]
    exact ite_congr_of_iff_of_eq ⟨fun h => Prod.ext h.2 h.1, fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩ rfl rfl
  have := (pl S).op (fun j _ => mx _ (eB ι o t j)) _ _ ((pl S).gr (ι := ι.mul (t.mul o).ix) (ν := B) (fun _ a => a.1.2 i) 1 z y (fb _) h) (e ▸ .equiv _)
  rwa [GradedReindexing, reindex_reindex_trans, om, show (fun j => mx (R j) ((eA ι B o t j).trans (swapIndexEquiv _ t.ix B j))) = _ from e.symm]
theorem pieces_of_graded_eq_copies {z₁ : S.X ((ι.mul (t.mul o).ix).mul B)} {y₁ z} (w : GradedReindexing i z₁ = S.cp 1 z) (h : S.IsDirectSumOfPieces z₁ y₁) :
    (∃ y, S.IsDirectSumOfPieces z y) ∧ ∀ y, S.IsDirectSumOfPieces z y → ∀ᶠ q in JetModuleSystems.most B, gm i (y₁ q) = S.cp 1 (y q) := by
  have g := w ▸ pcG (i := i) h
  have a : ∀ j, Function.Injective fun q : B.ι j => (equivFin _ q : ℕ) := fun j _ _ u => (equivFin _).injective (Fin.ext u)
  refine ⟨((pl S).ex z _ a).2 (moduleCopies_injective (ν := t.ix) ((reindex_isometry_surjective (swapIndexEquiv _ t.ix B)).1.1.injective ?_)), fun y k => ((pl S).congr _ _ _ g).1 ((pl S).swap 1 z y k)⟩
  rw [← graded_copy_left]
  exact (grading_reindex_comm (swapIndexEquiv _ t.ix B) (d' := fun _ a => equivFin _ a.2) (.of_forall fun _ _ _ => .rfl) _).symm.trans (((pl S).ex _ _ a).1 ⟨_, g⟩)
end

variable {π : c.Pt p} {e : BoxSides c.b c.V} {ι : ExponentialSizeIndexSets c.b} {i : Fin n} {Λ Λ' : π.Loc} {u : c.S.X ((ι.mul c.β).mul e.ix)}
theorem t_one (x : Λ.SidesAgreeExceptOrderOne e (· = i)) : ∀ᶠ j in c.UU, Λ.o.e j i = 1 ∧ ∀ v ≠ i, (t₁ e i).e j v = 1 := (o_one x).mono fun _ a => ⟨a, fun _ w => Function.update_of_ne w _ _⟩
theorem chg1 (H : Hy π e) (x : Λ.SidesAgreeExceptOrderOne e (· = i)) {Sh sh w ψ N s₁ s₂ s₃} : ∀ Λ' : π.Loc, Λ' = ⟨Sh, sh, Λ.o, Λ.a, w, ψ, N, s₁, s₂, s₃⟩ → (∀ j, Set.range (sh j) = Set.range (Λ.sh j)) →
    ∃ (t : Mat π.o.O (Λ.o.ix.mul (Sh.mul Λ.a.ix)) (Λ.o.ix.mul Λ.B)) (r : ∀ j, π.o.O j), π.w.S.AsymptoticMatrixCondition t ∧
      (∀ᶠ j in c.UU, ∀ y x, (t j y x ≠ 0 → sh j y.2.1 = Λ.sh j x.2.1 ∧ ∀ u, w j u = Λ.w j u → (y.2.2 u : ℕ) = x.2.2 u) ∧
        ((∀ u, jm (Λ.o.e j) (w j u) = jm _ (Λ.w j u)) → t j y x = if y.1 = x.1 ∧ sh j y.2.1 = Λ.sh j x.2.1 ∧ ∀ u, (y.2.2 u : ℕ) = x.2.2 u then r j else 0)) ∧
      ∀ (ι : ExponentialSizeIndexSets c.b) (θ : Mat π.o.O ((ι.mul Λ.o.ix).mul (Sh.mul Λ.a.ix)) (Λ.I ι)), (θ = fun j y x => if y.1.1 = x.1.1 then t j (y.1.2, y.2) (x.1.2, x.2) else 0) → π.w.S.AsymptoticMatrixCondition θ ∧
        ∀ u z, Fam (ι := ι) e u → GradedReindexing i ((up1 H i Λ).bar u) = π.w.S.cp 1 z →
          GradedReindexing i ((up1 H i ⟨Sh, sh, Λ.o, Λ.a, w, ψ, N, s₁, s₂, s₃⟩).bar u) = π.w.S.cp 1 (π.w.S.op θ z) := by
  rintro _ rfl g
  obtain ⟨T, r, h⟩ := H.ws.chg Λ ⟨Sh, sh, Λ.o, Λ.a, w, ψ, N, s₁, s₂, s₃⟩ rfl g
  obtain ⟨q, a, -⟩ := h Λ.o _ fun _ _ _ => rfl
  refine ⟨_, r, q, a, ?_⟩
  rintro ι _ rfl
  have q' := (conjugation₂ (ι := Λ.I ι) (ι' := ι.mul (Λ.o.ix.mul Λ.B)) (κ := (ι.mul Λ.o.ix).mul (Sh.mul Λ.a.ix)) (κ' := ι.mul (Λ.o.ix.mul (Sh.mul Λ.a.ix)))
    (fun _ => .prodAssoc _ _ _) (fun _ => .prodAssoc _ _ _) (θ := fun j y x => if y.1.1 = x.1.1 then jm _ (T j y.2 x.2) y.1.2 x.1.2 else 0)
    ((lw _).quasiIso_kronecker _ _ .one q) (.of_forall fun j y x => by simp [one_apply])).1
  have z : ∀ j (o : Fin n → ℕ) (P : Prop) [Decidable P] F (y x : ExponentBox₅ o), (if P then jm o F y x else 0 : π.o.O j) = jm o (if P then F else 0) y x := fun _ _ _ _ _ _ _ => by
    split_ifs <;> simp [jm]
  exact ⟨q', fun u _ F k => (congrArg (GradedReindexing i) ((h ((t₁ e i).mul Λ.o) _ fun _ _ _ => rfl).2.2 _ _ _ _ ι u (whole_raise_one H x) F)).trans
    (gradedMap_jetMatrix_eq_copy (fun j y x => if y.1 = x.1 then T j y.2 x.2 else 0) q' (t_one x) (fun _ _ _ => z _ _ _ _ _ _) (fun _ _ _ => z _ _ _ _ _ _) k)⟩
theorem ex_grd (H : Hy π e) (x : Λ.SidesAgreeExceptOrderOne e (· = i)) (F : Fam e u) : Λ.Grd u (Λ.bar u) := by
  by_cases W : WholeJets Λ e
  · exact ((H.bar Λ W).val ι u F).1
  obtain ⟨z, hz⟩ := exists_reindex_graded_eq_copies H x F
  refine @epsilon_spec _ (Λ.Grd u) ⟨z, fun Λ' t f d e' u' z' a₁ a₂ a₃ a₄ a₅ => ?_⟩
  obtain ⟨W', rfl⟩ := H.ws.val Λ' ι e' u u' z' a₁ a₂ a₃
  have cd : OrderMultipleCondition i f d := by
    filter_upwards [a₄.resolve_left W, a₅, x.2] with j a b k
    exact ⟨b.1, b.2.1, fun v w => a v ((k.2 v).trans (if_neg w)).ge⟩
  obtain ⟨ψ, s₂, s₃, -⟩ := H.ws.cen Λ Λ' (cd.mono fun j a => funext fun v =>
    (le_num (Λ'.a.pos j) (fun y => (f j (Classical.arbitrary _, y)).2) (fun y => (a.1 _).2) v).antisymm
      (le_num (Λ.a.pos j) (fun y => ((f j).symm (Classical.arbitrary _, y)).2) (fun y v => by rw [← (a.1 _).2, Equiv.apply_symm_apply]) v))
  obtain ⟨θ, r, -, k, k'⟩ := chg1 H x (s₁ := Λ.share) (s₂ := s₂) (s₃ := s₃) _ rfl fun _ => rfl
  obtain ⟨q, k'⟩ := k' ι _ rfl
  set Λ₀ : π.Loc := ⟨Λ.Sh, Λ.sh, Λ.o, Λ.a, Λ'.w, ψ, Λ'.N, Λ.share, s₂, s₃⟩
  have x₀ : Λ₀.SidesAgreeExceptOrderOne e (· = i) := x
  have g := k' u z F hz
  have m : ∀ᶠ j in c.UU, Eq (α := Matrix ((Λ.I ι).ι j) ((Λ.I ι).ι j) (π.o.O j)) (fun y x => if y.1.1 = x.1.1 then θ j (y.1.2, y.2) (x.1.2, x.2) else 0) (r j • 1) :=
    (k.and a₅).mono fun j a => Matrix.ext fun y x => by
      have := fun y x => (a.1 y x).2 a.2.2.2
      simp only [this, ← ite_and, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, (Λ.sh j).apply_eq_iff_eq]
      refine ite_congr_of_iff_of_eq ?_ rfl rfl
      exact ⟨fun h => Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 (funext fun v => Fin.ext (h.2.2.2 v))), by rintro rfl; simp⟩
  rw [← opc q m, ((lw _).op_smul r _ (q.nr (.of_eq m))).2, (lw _).op_one] at g
  have : ∀ j, ∃ d' : (up1 H i Λ').o.ix.ι j ≃ (up1 H i Λ₀).o.ix.ι j × t.ix.ι j, IsBoxDivision (d j) → IsBoxDivision d' := fun j => by
    by_cases v : IsBoxDivision (d j)
    · exact (exists_boxDivision_equiv fun y => (congrArg _ (v.eq (Λ'.o.pos j) ((t.mul Λ.o).pos j) y)).trans (mul_left_comm _ _ _)).imp fun _ h _ => h
    · exact ⟨(((dd _ _).trans ((d j).prodCongr (.refl _))).trans (swapIndexEquiv Λ.o.ix (t₁ e i).ix t.ix j)).trans ((dd _ _).symm.prodCongr (.refl _)), v.elim⟩
  choose d' h' using this
  have c' : OrderMultipleCondition (Λ' := up1 H i Λ') (Λ := up1 H i Λ₀) i f d' := cd.mono fun j a => ⟨a.1, h' j a.2.1, a.2.2⟩
  have c₁ := orderMultipleCondition_extension (Λ := Λ') (i := i) H e (Sum.inl i)
  obtain ⟨E, a, w⟩ := (c'.ad (ι := ι) (.of_forall fun _ => rfl)).comp (S := π.w.S) ((orderMultipleCondition_extension (i := i) H e (Sum.inl i)).ad (o_one x₀))
  exact (cd.one (o_one x) _).trans ((c₁.ad (.of_forall fun _ => rfl)).down a (cd.ad (o_one x)) branch_index_map_injective (reindex_graded_eq_copies H F W' (whole_extension H W') c₁ rfl)
    (w _ _ _ (reindex_graded_eq_copies H F (whole_raise_one H x₀) (whole_extension H W') c' rfl) g))
theorem key (H : Hy π e) (x : Λ.SidesAgreeExceptOrderOne e (· = i)) (F : Fam e u) : GradedReindexing i ((up1 H i Λ).bar u) = π.w.S.cp 1 (Λ.bar u) :=
  ((orderMultipleCondition_extension H e _).one (o_one x) _).symm.trans (grd H (ex_grd H x F) F (whole_raise_one H x) (orderMultipleCondition_extension H e _) (.inr ((t_one x).mono fun j a v l => by
    by_cases w : v = i
    · subst w; exact (Function.update_self ..).trans ((l.trans_eq a.1).antisymm (e.pos j _))
    · exact a.2 v w)) rfl)
theorem reduction_laws_on_family (H : Hy π e) (x : Λ.SidesAgreeExceptOrderOne e (· = i)) : Bar Λ e fun _ => {u | Fam e u} := by
  have B := H.bar _ (whole_raise_one H x)
  refine ⟨fun ι u F => ⟨ex_grd H x F, ?_, ?_, fun κ r t t' h => ?_⟩, fun ι y => moduleCopies_injective ((key H x ((H.ws.fam x.1 ι).1 y)).symm.trans ((congrArg _ (B.const ι y)).trans (gradedMap_copy _))),
    fun ι u F u' F' y y' a a' => ?_, ?_, ?_⟩
  · rw [← law_sum_of_copies (ν := (t₁ e i).ix), ← key H x F, GradedReindexing, law_op (.equiv _), law_gr]; exact (B.val ι u F).2.1
  · exact let ⟨_, h⟩ := (B.val ι u F).2.2.1; (pieces_of_graded_eq_copies (key H x F) h).1
  · have q : ∀ {R : ℕ → Type} [∀ j, CommRing (R j)] (S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily), S.AsymptoticMatrixCondition (ι := ι) (κ := κ) fun j => (t j).map (Int.cast : ℤ → R j) := fun {R} _ S =>
      (lw S).quasiIso_of_unit _ (fun j => (t' j).map (Int.castRingHom (R j))) (.of_forall fun j => by
        erw [← Matrix.map_mul (f := Int.castRingHom (R j)), ← Matrix.map_mul (f := Int.castRingHom (R j)), (h j).1, (h j).2]; simp)
    have z : ∀ j (o : Fin n → ℕ) (a a' : π.o.O j) (y x : ExponentBox₅ o), a * (1 : Matrix _ _ _) y x * a' = jm o (.C (a * a')) y x := fun _ o a a' _ _ => by
      rw [show jm o _ = _ from jetHom_C o (a * a'), Matrix.smul_apply, smul_eq_mul, mul_right_comm]
    exact moduleCopies_injective ((key H x ((H.ws.fam x.1 ι).2 κ r _ u (q _) F)).symm.trans ((congrArg _ ((B.val ι u F).2.2.2 κ r t t' h)).trans
      (gradedMap_jetMatrix_eq_copy (fun j y x => .C (t j y.1 x.1 * (1 : Matrix _ _ (π.o.O j)) y.2 x.2)) (qk (qk (q _) _) _) (t_one x) (fun _ _ _ => z _ _ _ _ _ _) (fun _ _ _ => z _ _ _ _ _ _)
        (gradedMap_rename_eq_copy r (key H x F)))))
  · obtain ⟨y₁, h⟩ := (B.val ι u F).2.2.1
    obtain ⟨y₁', h'⟩ := (B.val ι u' F').2.2.1
    filter_upwards [B.blk ι u F u' F' _ _ h h', (pieces_of_graded_eq_copies (key H x F) h).2 y a, (pieces_of_graded_eq_copies (key H x F') h').2 y' a'] with q k m m' r t
    rw [← ((lw _).cp_iso (ν := (t₁ e i).ix) 1).1.dist_eq, ← m, o₁, ← gm_op (.equiv t) r m']
    exact (gm_le _ _).trans (k r t)
  · rintro ⟨Sh, sh, o, a, w, ψ, N, s₁, s₂, s₃⟩ (rfl : o = _) (rfl : a = _) g
    obtain ⟨t, r, q, k, k'⟩ := chg1 H x (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) _ rfl g
    exact ⟨t, q, k.mono fun _ a y x => (a y x).1, fun ι u F => moduleCopies_injective ((key H (Λ := ⟨Sh, sh, _, _, w, ψ, N, s₁, s₂, s₃⟩) x F).symm.trans ((k' ι _ rfl).2 u _ F (key H x F)))⟩
  · rintro ⟨Sh, sh, o, a, w, ψ, N, s₁, s₂, s₃⟩ f (rfl : o = _) (rfl : a = _) (rfl : w = _) g ι u F y a
    let Λ' : π.Loc := ⟨Sh, sh, _, _, _, ψ, N, s₁, s₂, s₃⟩
    obtain ⟨y₁, h⟩ := (B.val ι u F).2.2.1
    obtain ⟨⟨y', a'⟩, k⟩ := pieces_of_graded_eq_copies (key H (Λ := Λ') x F) (B.sub (up1 H i Λ') f rfl rfl rfl g ι u F _ h)
    obtain ⟨C, s⟩ := id s₁
    refine ((pl _).congr _ _ _ a').2 ?_
    filter_upwards [k y' a', most_emb f C (s.mono fun j s => by
      rw [card_prod, card_prod, ← Nat.cast_mul, ← mul_assoc]
      exact Nat.cast_le.2 (Nat.mul_le_mul_right _ ((card_le_of_embedding (Λ.sh j)).trans s))) ((pieces_of_graded_eq_copies (key H x F) h).2 y a)] with q m m'
    exact moduleCopies_injective (m.symm.trans (show gm i (y₁ fun j => f j (q j)) = π.w.S.cp 1 (y fun j => f j (q j)) from m'))
end X

end TranscendenceDegreeOne.E
