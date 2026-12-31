import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.TowerDefs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.VisiblePoints

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
export _root_.AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W77 (scAtEveryPrime scSAtEveryPrime cHAtEveryPrime cjAtEveryPrime glAtEveryPrime)

structure ScAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) where
  M : ℕ → ModAtEveryPrime X
  z : ∀ l, PtAtEveryPrime (M l)
  s : ∀ l, StepAtEveryPrime (z l) (z (l + 1))
  full : ∀ l, (M l).IsFull
  kpos : ∀ l, 1 ≤ (s l).k
  alg : ∀ l, (z l).Alg A
  lev0 : (z 0).Level
  E0 : Subgroup (ArithSemidirectProductAtEveryPrime A)
  U0 : Subgroup (padicAbsGaloisGroup p)
  U0_open : IsOpen (U0 : Set (padicAbsGaloisGroup p))
  mem0 : ∀ e : ArithSemidirectProductAtEveryPrime A, e ∈ E0 ↔ e.left ∈ (M 0).V ∧ glAtEveryPrime e ∈ U0
  N : ∀ l, ArithSemidirectProductAtEveryPrime A → Matrix (Fin ((M l).d + 1)) (Fin ((M l).d + 1)) ℂ_[p]
  N_int : ∀ l, ∀ e ∈ E0, ∀ i j, ‖N l e i j‖ ≤ 1
  N_eq : ∀ l, ∀ e ∈ E0, ∀ v ∈ (M l).V, cjAtEveryPrime e v ∈ (M l).V ∧ ∀ i, form ((z l).c i) ((M l).ab (cjAtEveryPrime e v)) =
    chi p (glAtEveryPrime e) * ∑ j, N l e i j * glAtEveryPrime e • form ((z l).c j) ((M l).ab v)
  N_zero : ∀ e ∈ E0, N 0 e = 1
  N_blk : ∀ l, ∀ e ∈ E0, (s l).Blk (s l) (N (l + 1) e)
  n3 : ∀ l, AnyGenusAbelChow.N3AtEveryPrime X (M l).V

namespace ScAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (S : ScAtEveryPrime A)

abbrev J (l : ℕ) : Type := Fin ((S.M l).d + 1)

abbrev C (l : ℕ) : Type := (S.z l).G.CC

end ScAtEveryPrime

structure ApAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) extends ScAtEveryPrime A where
  e : ℕ → ∀ l, Fin ((M l).d + 1) → ℕ
  e0 : ∀ t j, e t 0 j = 0
  eι : ∀ t l j, e t (l + 1) ((s l).ι j) = e t l j
  big : ∀ t l j, j ∉ Set.range (s l).ι → t ≤ e t (l + 1) j
  same : ∀ t l j j', j ∉ Set.range (s l).ι → j' ∉ Set.range (s l).ι → e t (l + 1) j = e t (l + 1) j'

namespace ApAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Ap
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : ApAtEveryPrime A)

abbrev zt (t l : ℕ) : PtAtEveryPrime (Φ.M l) := scAtEveryPrime (Φ.z l) (Φ.e t l)

abbrev st (t l : ℕ) : StepAtEveryPrime (Φ.zt t l) (Φ.zt t (l + 1)) := scSAtEveryPrime (Φ.s l) (Φ.e t l) (Φ.e t (l + 1)) (Φ.eι t l)

end ApAtEveryPrime

open Classical in
structure FamAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) extends ApAtEveryPrime A where
  lev : ∀ t l, (toApAtEveryPrime.zt t l).Level
  fine : ∀ t l : ℕ, ∃ μ C : ℝ, μ ≤ (p : ℝ) ^ (-(t : ℝ)) ∧ (toApAtEveryPrime.st t l).Fine μ C
  hi : ∀ t l x', (toApAtEveryPrime.zt t (l + 1)).Cl x' → ∀ i j,
    ‖(toApAtEveryPrime.zt t (l + 1)).eta x' i ((s l).ι j)‖ ≤ (p : ℝ) ^ (((s l).k : ℝ) + cHAtEveryPrime (M l))
  pair : ∀ t l (T : TrAtEveryPrime (toApAtEveryPrime.zt t l) (toApAtEveryPrime.zt t l)) (T' : TrAtEveryPrime (toApAtEveryPrime.zt t (l + 1)) (toApAtEveryPrime.zt t (l + 1))) (v : X.F),
    T'.y.Conj v → (toApAtEveryPrime.st t l).Compat (toApAtEveryPrime.st t l) T T' → ∀ x' κ, (toApAtEveryPrime.zt t (l + 1)).Cl x' →
      (toApAtEveryPrime.st t l).Clu x' κ → (toApAtEveryPrime.st t l).Clu (T'.map x') (T.map κ)
  n : ℕ → ℕ
  rep : ∀ l, Fin (n l) → ℕ → (z l).G.CC
  reps : ∀ l, ∀ᶠ t in NonprincipalUltrafilter, Function.Injective (fun x => rep l x t) ∧
    (toApAtEveryPrime.zt t l).Reps (Finset.univ.image fun x => rep l x t)
  rep0 : ∀ x t, rep 0 x t = rep 0 x 0
  m : ∀ l, Fin (n l) → ℕ
  hm : ∀ l x, ∀ᶠ t in NonprincipalUltrafilter, (toApAtEveryPrime.zt t l).m (rep l x t) = m l x
  par : ∀ l, Fin (n (l + 1)) → Fin (n l)
  clu : ∀ l, Fin (n (l + 1)) → (M l).B
  limitVector_eventually : ∀ l x', ∀ᶠ t in NonprincipalUltrafilter,
    (toApAtEveryPrime.st t l).Clu (rep (l + 1) x' t) (rep l (par l x') t + show (z l).G.CC from (toApAtEveryPrime.zt t l).β (clu l x'))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower

end
