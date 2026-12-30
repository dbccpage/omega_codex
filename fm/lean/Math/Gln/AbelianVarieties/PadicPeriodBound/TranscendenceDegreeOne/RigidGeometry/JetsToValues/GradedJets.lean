import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeToDisc
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.RemainingCentres

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MumfordTateTateForms.AS (hd)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
namespace Lg
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open X
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ o o' t B : ExponentialSizeIndexSets b}
abbrev gb (S : UltrafilterModuleSystem b R G) (ρ : Rg G B) : S.X (κ.mul B) → S.X (κ.mul B) := S.gr (ι := κ.mul B) (fun _ a => equivFin _ a.2) fun j a => ρ j a.2
theorem fbB (ρ : Rg G B) (f : ∀ j, κ.ι j → B.ι j) : IsConstantOnFibres (ι := κ) (fun j a => equivFin _ (f j a)) fun j a => ρ j (f j a) :=
  fun _ _ _ h => congrArg _ ((equivFin _).injective (Fin.ext h))
theorem gr_const (d : ℕ → ℕ) (r : ∀ j, G j) (y : S.X κ) : S.gr (fun j _ => d j) (fun j _ => r j) y = S.ren r y := by
  have := (lw S).grading_rename_compat 0 1 r 1 y (fb _)
  rw [renaming_one_apply₂, (lw S).gr_zero] at this
  rw [this]; exact congrFun ((lw S).gr_congr _ _ _ _ (.of_forall fun _ => ⟨fun _ _ => by simp, funext fun _ => by simp⟩) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl) y
theorem pieces_blockwiseRename (ρ : Rg G B) {x : S.X (κ.mul B)} {y} (h : S.IsDirectSumOfPieces x y) : S.IsDirectSumOfPieces (gb S ρ x) fun q => S.ren (fun j => ρ j (q j)) (y q) := by
  simpa only [gr_const] using (pl S).gr _ _ x y (fbB (κ := κ.mul B) ρ fun _ a => a.2) h
theorem grade_blockwiseRename (d : IndexDegree κ) (ρ : Rg G B) {x : S.X (κ.mul B)} {y} (h : S.IsDirectSumOfPieces x y) :
    S.gr (ι := κ.mul B) (fun j a => d j a.1) 1 (gb S ρ x) = gb S ρ (S.gr (ι := κ.mul B) (fun j a => d j a.1) 1 x) :=
  dist_le_zero.1 (((pl S).le _ _ _ _ 0 ((pl S).gr _ 1 _ _ (fb _) (pieces_blockwiseRename ρ h)) (pieces_blockwiseRename ρ ((pl S).gr _ 1 _ _ (fb _) h))).1
    (.of_forall fun q => dist_le_zero.2 (graded_rename₂ d _ (y q))))
variable (o) in
def pe (P : ∀ j, B.ι j → Equiv.Perm (ι.ι j)) : IndexEquiv₂ ((ι.mul o).mul B) ((ι.mul o).mul B) := fun j =>
  ⟨fun a => ((P j a.2 a.1.1, a.1.2), a.2), fun a => (((P j a.2).symm a.1.1, a.1.2), a.2), fun _ => by simp, fun _ => by simp⟩
variable (ι B) in
def ea (d : IndexEquiv₂ o' (o.mul t)) : IndexEquiv₂ ((ι.mul o').mul B) (((ι.mul o).mul B).mul t) := fun j =>
  ⟨fun x => (((x.1.1, (d j x.1.2).1), x.2), (d j x.1.2).2), fun y => ((y.1.1.1, (d j).symm (y.1.1.2, y.2)), y.1.2), fun _ => by simp, fun _ => by simp⟩
theorem down (d : IndexEquiv₂ o' (o.mul t)) (D : IndexDegree t) (P : ∀ j, B.ι j → Equiv.Perm (ι.ι j)) (ρ : Rg G B) {x y z} (h : S.IsDirectSumOfPieces x y)
    (e : S.gr (ι := ((ι.mul o).mul B).mul t) (fun j a => D j a.2) 1 (om S (ea ι B d) x) = S.cp 1 z) :
    dist (om S (pe o P) (gb S ρ z)) z ≤ dist (om S (pe o' P) (gb S ρ x)) x := by
  have a := fun x => grading_reindex_comm (S := S) (ea ι B d) (d' := fun j a => D j a.2) (d := fun j a => D j (d j a.1.2).2) (.of_forall fun _ _ _ => .rfl) x
  have u : S.gr (ι := ((ι.mul o).mul B).mul t) (fun j a => D j a.2) 1 (om S (ea ι B d) (om S (pe o' P) (gb S ρ x))) = S.cp 1 (om S (pe o P) (gb S ρ z)) := by
    rw [a, grading_reindex_comm (pe o' P) (d := fun j a => D j (d j a.1.2).2) (.of_forall fun _ _ _ => .rfl), grade_blockwiseRename (κ := ι.mul o') (fun j a => D j (d j a.2).2) ρ h, ← reindex_copy,
      gb, ← (lw S).grading_copies_compat (ι := (ι.mul o).mul B) (ν := t) _ (fun _ a => equivFin _ a.1.2) _ (fun j a => ρ j a.1.2) 1 1 (fbB ρ _) (fbB ρ _) (fun _ _ _ _ => .rfl) (fun _ _ _ => by simp), ← e, a,
      (lw S).gr_op (ι := (ι.mul o').mul B) (fun _ a => equivFin _ a.2) _ (fun j a => ρ j a.2) _ _ _ (fbB ρ _) (fbB ρ _) (.equiv (ea ι B d)) (.of_forall fun j => ?_), reindex_reindex_trans, reindex_reindex_trans]
    · rfl
    have w : ∀ y x, mx (R j) (ea ι B d j) y x ≠ 0 → y.1.2 = x.2 := fun y x n => by rw [show y = _ from by_contra fun u => n (if_neg u)]; rfl
    exact ⟨fun y x => ⟨fun l => by_contra fun n => l.ne (by simp only [w y x n]), by
      split_ifs with u; exacts [rfl, by_contra fun n => u (by simp only [w y x n])]⟩, fun y x n => by rw [w y x n]⟩
  rw [← ((lw S).cp_iso (ν := t) 1).dist_eq, ← u, ← e, ← (reindex_isometry_surjective (ea ι B d)).1.dist_eq]
  simpa using ((lw S).gr_lip _ 1).1.dist_le_mul _ _
end
variable {π : c.Pt p} {e : BoxSides c.b c.V} {Λ : π.Loc} {u : X₁ e} {N : c.PartialDegreeName c.V c.σU} {h : ∀ j, (c.X j).G → c.AffineMapsAtLevel j} {x : ℕ → JetTheory.NameSampleSpace → ℤ} {F : ℕ → c.σU → PolynomialsIn c.V}
variable (Λ h) in
def mP (j : ℕ) (q : Λ.B.ι j) : Equiv.Perm ((c.Fx.mul (one c.b)).ι j) := (((c.eF j).trans (.mulRight (PeriodBoundGradedLattices.unitOrOne₂ (h j (Λ.sh j q.1))))).trans (c.eF j).symm).prodCongr (.refl _)
variable (Λ N x F) in
def mR : Rg CoverAuxTypeFamily Λ.B := fun j q => N.add (fun j' ω α => x j' ω •
  MvPolynomial.aeval (fun u : c.V => (.X u - Sum.elim (fun _ : Fin n => (0 : PolynomialsIn c.V)) (fun u : Ax => ((q.2 u : ℕ) : PolynomialsIn c.V)) u : PolynomialsIn c.V)) (F j' α)) j
theorem mv_eq (y) : Λ.mv N h x F y = om _ (pe Λ.o.ix (mP Λ h)) (gb _ (mR Λ N x F) y) := rfl
theorem mv_ext (H : Hy π e) (t : BoxSides c.b (Fin n)) (G : Λ.Grd u (Λ.bar u)) (f : Fam e u) (w' : WholeJets (X.ext H Λ t) e)
    (w : WholeJets Λ e ∨ ∀ᶠ j in c.UU, ∀ i, e.e j (Sum.inl i) ≤ Λ.o.e j i → t.e j i = 1) :
    dist (Λ.mv N h x F (Λ.bar u)) (Λ.bar u) ≤ dist ((X.ext H Λ t).mv N h x F ((X.ext H Λ t).bar u)) ((X.ext H Λ t).bar u) := by
  obtain ⟨e', u', a, a', v⟩ := (H.ws.ex _).2 _ u w' f
  obtain ⟨y, q⟩ := ((H.bar _ w').val _ u f).2.2.1
  have := G (X.ext H Λ t) t (fun _ => .refl _) (fun _ => dd _ _) e' u' _ a a' v w (.of_forall fun _ => ⟨fun _ => ⟨rfl, fun _ => rfl⟩, isBoxDivision_boxDivMod, fun _ => rfl⟩)
  rw [mv_eq, mv_eq]
  generalize (X.ext H Λ t).bar u = z at q this
  exact down (ι := c.Fx.mul (one c.b)) (B := Λ.B) (o' := (t.mul Λ.o).ix) (o := Λ.o.ix) (t := t.ix) (fun _ => dd _ _) (fun _ => lex) (mP Λ h) (mR Λ N x F) q this
def tl (o : BoxSides c.b (Fin n)) (m : ℕ → ℕ) : BoxSides c.b (Fin n) where
  e j i := max 1 (o.e j i / m j)
  pos _ _ := lt_max_of_lt_left one_pos
  small := o.small.imp fun _ h => h.mono fun j h => le_trans (Real.log_le_log (by simp [Finset.prod_pos]) (by
    simpa [-Nat.cast_prod] using Finset.prod_le_prod' fun i _ => max_le (o.pos j i) (Nat.div_le_self _ _))) h
theorem mv_le (H : Hy π e) {i} (a : Λ.SidesAgreeExceptOrderOne e (· = i)) (f : Fam e u) (t : BoxSides c.b (Fin n)) : ∃ Λ' : π.Loc, WholeJets Λ' e ∧ Λ'.a = Λ.a ∧ Λ'.w = Λ.w ∧
    ((∀ j, Function.Surjective (Λ.sh j)) → ∀ j, Function.Surjective (Λ'.sh j)) ∧ (∀ᶠ j in c.UU, ∀ v, Λ'.o.e j v = t.e j v * e.e j (Sum.inl v)) ∧
    dist (Λ.mv N h x F (Λ.bar u)) (Λ.bar u) ≤ dist (Λ'.mv N h x F (Λ'.bar u)) (Λ'.bar u) :=
  have w := whole_raise_one H a
  ⟨X.ext H (up1 H i Λ) t, whole_extension H w, rfl, rfl, id, (up1_ex H a).2.mono fun j b v => congrArg (t.e j v * ·) ((b.2 v).trans (if_neg id)),
    (mv_ext H _ (ex_grd H a f) f w (.inr ((t_one a).mono fun j a v l => by
      by_cases w : v = i
      · subst w; exact (Function.update_self ..).trans ((l.trans_eq a.1).antisymm (e.pos j _))
      · exact a.2 v w))).trans (mv_ext H t ((H.bar _ w).val _ u f).1 f (whole_extension H w) (.inl w))⟩
end Lg

end TranscendenceDegreeOne.E
