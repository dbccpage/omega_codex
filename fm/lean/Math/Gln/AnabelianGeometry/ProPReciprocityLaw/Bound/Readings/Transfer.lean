import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Window.Steps
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.TwoModulesDistance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Fintype Matrix
open scoped NNReal Kronecker

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Readings

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems TranscendenceDegreeOne TranscendenceDegreeOne.E
open TranscendenceDegreeOne.E.X (lw)

variable {b : PeriodBoundConeSystems.Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ}
  [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)} {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r}
  {w : FixedPlaceWindow m o} {H : ℕ → ℝ} {ι κ μ : PeriodBoundConeSystems.ExponentialSizeIndexSets b} {θ : PeriodBoundConeSystems.Mat o.O (ι.mul μ) κ}
  {B : PeriodBoundConeSystems.Mat o.O κ κ} {R : w.S.X κ → w.S.X κ → Prop} {x x' y y' : w.S.X ι}

theorem related_gr (hR : KeepsDistances w H R) (hB : w.S.AsymptoticMatrixCondition B) {d : ∀ j, κ.ι j → ℕ} {ρ : RenamingFamily κ}
    (f : JetModuleSystems.IsConstantOnFibres (G := CoverAuxTypeFamily) d ρ) (diag : ∀ j y x, B j y x ≠ 0 → d j y = d j x) {v v' : w.S.X κ}
    (h : R (w.S.op B v) (w.S.op B v')) :
    R (w.S.op B (w.S.gr d ρ v)) (w.S.op B (w.S.gr d ρ v')) := by
  have e := (lw w.S).gr_op d d ρ ρ B B f f hB (.of_forall fun j => ⟨fun y x =>
    ⟨fun l => by_contra fun n => l.ne (diag j y x n), by
      split_ifs with u
      exacts [rfl, by_contra fun n => u (diag j y x n)]⟩, fun y x n => f j y x (diag j y x n)⟩)
  rw [← e, ← e]
  exact hR.gr d ρ _ _ f h

theorem dist_red_op (hB : w.S.AsymptoticMatrixCondition B) (ch : Chain) (v v' : w.S.X κ) :
    dist ((w.g ch).D.red (w.S.op B v)) ((w.g ch).D.red (w.S.op B v')) =
      dist ((w.g ch).D.red v) ((w.g ch).D.red v') := by
  have q : (w.g ch).S'.AsymptoticMatrixCondition B := by simpa only [UltrafilterModuleSystem.AsymptoticMatrixCondition, (w.g ch).rk] using hB
  have e : ∀ x, (w.g ch).D.red (w.S.op B x) = (w.g ch).S'.op B ((w.g ch).D.red x) :=
    ((gradingProjectionStatement_holds (w.g ch).D).op _ _ B q).2
  rw [e, e, ((lw _).op_iso _ q).1.1.dist_eq]

variable (w θ B R) in
def Transfer (y y' : w.S.X ι) : Prop :=
  ∃ v v', w.S.op θ v = w.S.cp 1 y ∧ w.S.op θ v' = w.S.cp 1 y' ∧ R (w.S.op B v) (w.S.op B v')

namespace Transfer

variable (hR : KeepsDistances w H R) (hθ : w.S.AsymptoticMatrixCondition θ) (hB : w.S.AsymptoticMatrixCondition B)

include hR hθ hB

theorem box (h : Transfer w θ B R x x') (h' : Transfer w θ B R y y') (a : ℝ≥0) :
    Transfer w θ B R (a • (x ⊞₂ y)) (a • (x' ⊞₂ y')) := by
  obtain ⟨u, u', e, e', h⟩ := h
  obtain ⟨v, v', f, f', h'⟩ := h'
  have i := ((lw w.S).op_iso _ hθ).1.2
  have i' := ((lw w.S).cp_iso (ι := ι) (ν := μ) 1).2
  have iB := ((lw w.S).op_iso _ hB).1.2
  refine ⟨a • (u ⊞₂ v), a • (u' ⊞₂ v'), ?_, ?_, ?_⟩
  · rw [i.1, i.2, i'.1, i'.2, e, f]
  · rw [i.1, i.2, i'.1, i'.2, e', f']
  · rw [iB.1, iB.2, iB.1, iB.2]
    exact hR.box a _ _ _ _ h h'

theorem gr (h : Transfer w θ B R y y') {d : ∀ j, ι.ι j → ℕ} {ρ : RenamingFamily ι} (f : JetModuleSystems.IsConstantOnFibres (G := CoverAuxTypeFamily) d ρ)
    (t : ∀ j, κ.ι j → ι.ι j) (diagθ : ∀ j y x, θ j y x ≠ 0 → y.1 = t j x)
    (diagB : ∀ j y x, B j y x ≠ 0 → d j (t j y) = d j (t j x)) :
    Transfer w θ B R (w.S.gr d ρ y) (w.S.gr d ρ y') := by
  obtain ⟨v, v', e, e', h⟩ := h
  have f' : JetModuleSystems.IsConstantOnFibres (G := CoverAuxTypeFamily) (fun j x => d j (t j x)) fun j x => ρ j (t j x) :=
    fun j _ _ => f j _ _
  have k : ∀ᶠ j in (b.U : Filter ℕ), ∀ y x, θ j y x ≠ 0 →
      d j y.1 = d j (t j x) ∧ ρ j y.1 = ρ j (t j x) :=
    .of_forall fun j y x n => diagθ j y x n ▸ ⟨rfl, rfl⟩
  exact ⟨_, _, FP.op_gr hθ f f' k e, FP.op_gr hθ f f' k e', related_gr hR hB f' diagB h⟩

theorem dist_eq (h : Transfer w θ B R x x') (h' : Transfer w θ B R y y') :
    dist x y = dist x' y' := by
  obtain ⟨u, u', e, e', h⟩ := h
  obtain ⟨v, v', f, f', h'⟩ := h'
  have i := ((lw w.S).op_iso _ hB).1.1
  rw [(FP.two_eq (w.g FP.ch1) hθ e f).1, (FP.two_eq (w.g FP.ch1) hθ e' f').1, ← i.dist_eq u,
    ← i.dist_eq u']
  exact hR.dist_eq _ _ _ _ h h'

theorem dist_red_eq (h : Transfer w θ B R x x') (h' : Transfer w θ B R y y') (ch : Chain)
    (short : ∀ᶠ j in (b.U : Filter ℕ), ch.n j * b.H₀ j ≤ H j) :
    dist ((w.g ch).D.red x) ((w.g ch).D.red y) = dist ((w.g ch).D.red x') ((w.g ch).D.red y') := by
  obtain ⟨u, u', e, e', h⟩ := h
  obtain ⟨v, v', f, f', h'⟩ := h'
  rw [(FP.two_eq (w.g ch) hθ e f).2, (FP.two_eq (w.g ch) hθ e' f').2, ← dist_red_op hB ch u,
    ← dist_red_op hB ch u']
  exact hR.dist_red_eq _ _ _ _ h h' ch short

end Transfer

end MainClauses.AnabelianReciprocity.ProP.Bound.Readings
