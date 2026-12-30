import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.FullModulePullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.CappedDerivation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs

namespace AbsoluteGrothendieck.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights in
theorem exists_full_module_pullback₂_atEveryPrime (h : InAtEveryPrime p) {X Y : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime Y} {U : Subgroup X.F} {c : Fin X.n}
    {t y : X.F} {π : X.F → Y.F} (hy : Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U) (hc : CapAtEveryPrime A A' U y π) :
    ∃ (Mf : ModAtEveryPrime X) (M' : ModAtEveryPrime Y) (z' : PtAtEveryPrime M'), Mf.V = U ∧ M'.V = ⊤ ∧ M'.IsFull ∧ z'.Alg A' ∧
      ∀ v, Mf.ab v = 0 ↔ M'.ab (π v) = 0 := by
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨M', hM'V, hf'⟩ := (h.h.ex.2.2.2 Y).1 ⊤ isOpen_univ
  obtain ⟨z', hz'⟩ := ((h.h.ex.2.2.2 Y).2.2 M').2.2.1 A' hf'
  obtain ⟨act, cc, up, U', hP', hF', hB', -, -⟩ := (((h.h.ex.2.2.2 Y).2.2 M').2.2.2.2 z').2
  obtain ⟨q, f, b, hV, hb, -⟩ := h.h.bas X Y A A' U c t y π hy hc M'.V (AbsoluteGrothendieck.TowerFormsPoints.CU.capPreimageAtEveryPrime hc M'.V)
    M'.R M'.b M'.ex.1 (fun _ => Iff.rfl) M'.ex.2.1
  have hP := AbsoluteGrothendieck.TowerFormsPoints.KY.pair_capPreimage_atEveryPrime hc hP'
  obtain ⟨D, U1, hF, hGal⟩ := X.good _ _ hV _ 0 b Fin.elim0
    ⟨le_rfl, hb, fun k => k.elim0, fun _ a a' => (a' a).elim⟩ _ act _ hP hP.2.1
  obtain ⟨H1, T, n1, c', hS⟩ := h.h.o1 p hp _ _ act cc up hB'.1 _ _ U1 hGal
  have hB : Bare p M'.d M'.e (M'.R + (q + 1)) act cc up U1 T := ⟨hB'.1, act.G, H1, n1, c', hGal, hS⟩
  let Mf : ModAtEveryPrime X := ⟨AbsoluteGrothendieck.TowerFormsPoints.CU.capPreimageAtEveryPrime hc M'.V, M'.d, M'.e, M'.R + (q + 1), b, fun v => M'.ab (π v), D, T,
    hV, hb, act, cc, up, U1, hP, hF, hB⟩
  refine ⟨Mf, M', z', ?_, hM'V, hf', hz', fun v => Iff.rfl⟩
  ext v
  show v ∈ AbsoluteGrothendieck.TowerFormsPoints.CU.capPreimageAtEveryPrime hc M'.V ↔ v ∈ U
  rw [AbsoluteGrothendieck.TowerFormsPoints.CU.mem_capPreimage_atEveryPrime, hM'V]
  simp

end

end AbsoluteGrothendieck.W82.Md
