import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.Pullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement


namespace AbsoluteGrothendieck.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_form_ab_eq_of_weightOne_atEveryPrime (h : InAtEveryPrime p) (hSp : AlgebraicFormsSpanAtEveryPrime p) (M : ModAtEveryPrime X) (hfull : M.IsFull) {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A M.V) : ∃ c : Fin M.h → ℂ_[p], ∀ v ∈ M.V, w v = form c (M.ab v) := by
  obtain ⟨z, hz⟩ := ((h.ex.2.2.2 X).2.2 M).2.2.1 A hfull
  obtain ⟨a, ha⟩ := (hSp X A M z hz).2 w hw (Or.inl hfull)
  refine ⟨fun i => ∑ j, algebraMap (Qb p) ℂ_[p] (a j) * z.c j i, fun v hv => ?_⟩
  rw [form_linearCombination, ha v hv]

theorem forall_isHom_ab_atEveryPrime (M : ModAtEveryPrime X) : ∀ i, IsHom p M.V fun v => M.ab v i := by
  obtain ⟨-, -, act, c, up, U, hpair, -⟩ := M.ex
  exact hpair.2.2.1

theorem pullback_mul_derivation_eq_of_same_class_atEveryPrime (h : InAtEveryPrime p) (hSp : AlgebraicFormsSpanAtEveryPrime p) (M : ModAtEveryPrime X) (hfull : M.IsFull) {n : ℕ} (G : GaussField₂ p n)
    (T T' : PreAtEveryPrime A) (io : T.KK →+* G.CC) (io' : T'.KK →+* G.CC) (q q' : G.De → X.F)
    (hP : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q) (hP' : IsPtAtEveryPrime T'.toPre0AtEveryPrime M.V G io' q')
    (hE : G.hy (fun δ => M.ab (q δ)) = G.hy (fun δ => M.ab (q' δ)))
    (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    (D : Fin n → G.CC → G.CC) (hx : io T.x ∈ L) (hx' : io' T'.x ∈ L) (hD : isLogDerivations (G.ext hL) D)
    {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A M.V) {g : T.KK} {g' : T'.KK} (hg : T.IsFormOfHomomorphism M.V w g)
    (hg' : T'.IsFormOfHomomorphism M.V w g') (k : Fin n) : io g * D k (io T.x) = io' g' * D k (io' T'.x) := by
  have hMV : IsOpen (M.V : Set X.F) := M.ex.1
  obtain ⟨c, hc⟩ := exists_form_ab_eq_of_weightOne_atEveryPrime h hSp M hfull hw
  haveI := (h.gal X A T.toPre0AtEveryPrime M.V hMV).1
  have d1 := (((h.om X A T M.V hMV).1 w hw).2 g hg).1 M.h c M.ab (forall_isHom_ab_atEveryPrime M) hc
    n G io q L x0 F hL D hP.1 hP.2.1 hx hD hP.2.2.2
  haveI := (h.gal X A T'.toPre0AtEveryPrime M.V hMV).1
  have d2 := (((h.om X A T' M.V hMV).1 w hw).2 g' hg').1 M.h c M.ab (forall_isHom_ab_atEveryPrime M) hc
    n G io' q' L x0 F hL D hP'.1 hP'.2.1 hx' hD hP'.2.2.2
  have e1 := d1.2 k
  have e2 := d2.2 k
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul] at e1 e2
  rw [← e1, ← e2, hE]

end

end AbsoluteGrothendieck.TowerFormsPoints.S8
