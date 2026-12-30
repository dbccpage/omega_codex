import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ValuesAtPoint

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
variable (π : c.Pt p) (e : BoxSides c.b c.V)
abbrev WholeJets {π : c.Pt p} (Λ : π.Loc) (e : BoxSides c.b c.V) := Λ.Fit e fun _ => False
def trI {b : Base} {V : Type} [Fintype V] [DecidableEq V] {R : ℕ → Type} [∀ j, CommRing (R j)] (ι : ExponentialSizeIndexSets b) (e : BoxSides b V) (i : V) (x : ∀ j, R j) : Mat R (ι.mul e.ix) (ι.mul e.ix) :=
  fun j y z => if y.1 = z.1 ∧ ∀ v ≠ i, y.2 v = z.2 v then ((z.2 i : ℕ).choose (y.2 i) : R j) * x j ^ (z.2 i - y.2 i : ℕ) else 0
structure WholeJetLaws : Prop where
  loc : ∀ (Λ : π.Loc) (o : BoxSides c.b (Fin n)), ∃ ψ h, ∀ t : BoxSides c.b (Fin n), (WholeJets Λ e ∧ ∀ᶠ j in c.UU, ∀ i, o.e j i = t.e j i * Λ.o.e j i) → WholeJets ({ Λ with o := o, ψ := ψ, eq := h } : π.Loc) e
  cen : ∀ Λ Λ' : π.Loc, (∀ᶠ j in c.UU, Λ'.a.e j = Λ.a.e j) → ∃ ψ h h', WholeJets Λ e → WholeJets ({ Λ with w := Λ'.w, N := Λ'.N, ψ := ψ, tame := h, eq := h' } : π.Loc) e
  ex : ∀ Λ : π.Loc, (Λ.SidesAgreeExceptOrderOne e (fun _ => False) → WholeJets Λ e) ∧ ∀ ι u, WholeJets Λ e → Fam (ι := ι) e u →
    ∃ (e' : BoxSides c.b c.V) (u' : c.S.X ((ι.mul c.β).mul e'.ix)), Cx.Up u u' ∧ Λ.SidesAgreeExceptOrderOne e' (fun _ => False) ∧ Λ.Val u' (Λ.bar u)
  val : ∀ (Λ : π.Loc) (ι : ExponentialSizeIndexSets c.b) (e' : BoxSides c.b c.V) (u : c.S.X ((ι.mul c.β).mul e.ix)) (u' : c.S.X ((ι.mul c.β).mul e'.ix)) z, Cx.Up u u' → Λ.SidesAgreeExceptOrderOne e' (fun _ => False) →
    Λ.Val u' z → WholeJets Λ e ∧ z = Λ.bar u
  fam : c.cov.Good e → ∀ ι : ExponentialSizeIndexSets c.b, (∀ x : c.S.X ι, Fam e (c.S.cp 1 (c.S.cp 1 x))) ∧ ∀ κ r (t : Mat (fun _ => K) κ ι) u, c.S.AsymptoticMatrixCondition t → Fam (ι := ι) e u → Fam e (o₂ c.S e t (c.S.ren r u))
  mul : ∀ (Λ : π.Loc) (ι : ExponentialSizeIndexSets c.b) u (i : Fin n) (a : ℕ → ℕ) (s : Mat π.o.O (Λ.I ι) (Λ.I ι)), WholeJets Λ e → Fam (ι := ι) e u → π.w.S.AsymptoticMatrixCondition s →
    (∀ j y x, s j y x = if y.1.1 = x.1.1 ∧ y.2 = x.2 ∧ mon y.1.2 = mon x.1.2 + .single i (a j) then 1 else 0) → π.w.S.op s (Λ.bar u) = Λ.bar u
  chg : ∀ Λ Λ' : π.Loc, Λ'.a = Λ.a → (∀ j, Set.range (Λ'.sh j) = Set.range (Λ.sh j)) → ∃ (T : ∀ j, Matrix (Λ'.B.ι j) (Λ.B.ι j) (MvPowerSeries (Fin n) (π.o.O j))) (r : ∀ j, π.o.O j),
    ∀ (o : BoxSides c.b (Fin n)) (t : Mat π.o.O (o.ix.mul Λ'.B) (o.ix.mul Λ.B)), (∀ j y x, t j y x = jm (o.e j) (T j y.2 x.2) y.1 x.1) → π.w.S.AsymptoticMatrixCondition t ∧
      (∀ᶠ j in c.UU, ∀ y x, (t j y x ≠ 0 → Λ'.sh j y.2.1 = Λ.sh j x.2.1 ∧ ∀ u, Λ'.w j u = Λ.w j u → (y.2.2 u : ℕ) = x.2.2 u) ∧
        ((∀ u, jm (o.e j) (Λ'.w j u) = jm _ (Λ.w j u)) → t j y x = if y.1 = x.1 ∧ Λ'.sh j y.2.1 = Λ.sh j x.2.1 ∧ ∀ u, (y.2.2 u : ℕ) = x.2.2 u then r j else 0)) ∧
      ∀ ψ h ψ' h' (ι : ExponentialSizeIndexSets c.b) u, WholeJets ({ Λ with o := o, ψ := ψ, eq := h } : π.Loc) e → Fam (ι := ι) e u → Loc.bar ({ Λ' with o := o, ψ := ψ', eq := h' } : π.Loc) u =
        π.w.S.op (ι := (ι.mul o.ix).mul Λ.B) (κ := (ι.mul o.ix).mul Λ'.B) (fun j y x => if y.1.1 = x.1.1 then t j (y.1.2, y.2) (x.1.2, x.2) else 0)
          (Loc.bar ({ Λ with o := o, ψ := ψ, eq := h } : π.Loc) u)
  brn : ∀ (Λ : π.Loc) (ι : ExponentialSizeIndexSets c.b) (i : Fin n) (x : ℂ_[p]) (x' : ∀ j, π.o.O j), Λ.SidesAgreeExceptOrderOne e (fun _ => False) → (∀ f, f.1 = yy Φ i → π.φ₀ f = x) →
    (∀ᶠ j in c.UU, ∃ h, x' j = π.o.π j ⟨x, h⟩) → ∃ (ν : ExponentialSizeIndexSets c.b) (f : ∀ j, Λ.B.ι j ↪ ν.ι j) (C : ℝ) (Θ Θ₀ : Mat π.o.O ((ι.mul Λ.o.ix).mul ν) ((ι.mul c.β).mul e.ix))
      (y : _ → (∀ j, ν.ι j) → π.w.S.X (ι.mul Λ.o.ix)), π.w.S.AsymptoticMatrixCondition Θ₀ ∧ (∀ᶠ j in c.UU, (card (ν.ι j) : ℝ) ≤ C * card (Λ.B.ι j) ∧
        Tri (fun a => (a.1.2 i : ℕ)) (fun a => (a.2 (Sum.inl i) : ℕ)) (Θ j) (Θ₀ j)) ∧ ∀ u, Fam (ι := ι) e u →
      π.w.S.IsDirectSumOfPieces (π.w.S.op Θ (π.w.S.op (trI _ e (Sum.inl i) x') (π.w.D.red u))) (y u) ∧ π.w.S.IsDirectSumOfPieces (Λ.bar u) (fun q => y u fun j => f j (q j)) ∧
        ∀ u', Fam e u' → ∀ᶠ q in JetModuleSystems.most ν, dist (y u q) (y u' q) ≤ dist u u'
def BranchesFirstProperty : Prop := AllP fun {_ _ _ _ _ _ _ _ _ _ _ _ _ c _ _} π e => Le' (c := c) 4 1 (π.r ·) → WholeJetLaws π e
def BranchesSecondProperty : Prop := AllP fun {_ _ _ _ _ _ _ _ _ _ _ _ _ c _ _} π e => ∀ i (Λ : π.Loc), Λ.SidesAgreeExceptOrderOne e (· = i) → Le' (c := c) 4 1 (π.r ·) → Bar Λ e fun _ => {u | Fam e u}
def BranchesConclusion : Prop := AllP fun π e => ∀ i x H, π.Fre i x H → Algebra.trdeg ℚ π.Kx = 1 → π.One e i x H

end TranscendenceDegreeOne.E
