import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

theorem a_eq_act_inl₂ (T : Pre0 A) {d : X.F} (h : d ∈ T.D) (z : T.KK) : T.a d z = T.act ⟨ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl d, h⟩ z := by
  have h' : ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl d ∈ T.E := h
  simp only [Pre0.a, dif_pos h']

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.TowerFormsPoints.KY
end

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

theorem mem_WK_congr₃ {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₂ A V) (h : ∀ v ∈ V, w v = w' v) :
    w' ∈ WeightOneHoms₂ A V := by
  obtain ⟨h1, h2, U, hU, h3⟩ := hw
  refine ⟨h1.congr fun v hv => (h v hv).symm, fun v hv v' hv' => ?_, U, hU, fun u hu v hv => ⟨(h3 u hu v hv).1, ?_⟩⟩
  · rw [← h v hv, ← h v' hv', ← h _ (V.mul_mem hv hv'), h2 v hv v' hv']
  · rw [← h v hv, ← h _ (h3 u hu v hv).1, (h3 u hu v hv).2]

theorem Om_congr_on_subgroup (T : Pre0 A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} {g : T.KK} (hw : T.IsFormOfHom₂ V w g)
    (h : ∀ v ∈ V, w v = w' v) : T.IsFormOfHom₂ V w' g := by
  obtain ⟨n, c, P, h1, h2, h3⟩ := hw
  exact ⟨n, c, P, h1, fun v hv => (h v hv).symm.trans (h2 v hv), h3⟩

section
variable (hg : CrossedProductTowers.GaloisTheoryStatement p) (ho : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
include hg ho hV

theorem mem_M_of_Om {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₂ A V) {g : T.KK} (h : T.IsFormOfHom₂ V w g) : g ∈ T.M V := by
  haveI := (hg X A T.toPre0 V hV).1
  obtain ⟨g0, h0, -⟩ := (((ho X A T V hV).1 w hw).2 g h).2.1
  exact h0 ▸ g0.2

theorem Om_add_algebraMap_mul {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₂ A V) (hw' : w' ∈ WeightOneHoms₂ A V) {g g' : T.KK} (h : T.IsFormOfHom₂ V w g)
    (h' : T.IsFormOfHom₂ V w' g') (s : Qb p) : (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHoms₂ A V ∧
      T.IsFormOfHom₂ V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g') := by
  haveI := (hg X A T.toPre0 V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.2.1 w' hw' g' h' s

theorem Om_algebraMap_mul {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₂ A V) {g : T.KK} (h : T.IsFormOfHom₂ V w g) (s : Qb p) :
    (fun v => algebraMap (Qb p) ℂ_[p] s * w v) ∈ WeightOneHoms₂ A V ∧
      T.IsFormOfHom₂ V (fun v => algebraMap (Qb p) ℂ_[p] s * w v) (algebraMap (Qb p) T.KK s * g) := by
  obtain ⟨h1, h2⟩ := Om_add_algebraMap_mul hg ho T hV hw hw h h (s - 1)
  have e : ∀ v ∈ V, w v + algebraMap (Qb p) ℂ_[p] (s - 1) * w v = algebraMap (Qb p) ℂ_[p] s * w v := fun v _ => by
    rw [map_sub, map_one]; ring
  have e2 : g + algebraMap (Qb p) T.KK (s - 1) * g = algebraMap (Qb p) T.KK s * g := by rw [map_sub, map_one]; ring
  exact ⟨mem_WK_congr₃ h1 e, e2 ▸ Om_congr_on_subgroup _ h2 e⟩

theorem Om_sum_algebraMap_mul {n : ℕ} {w : Fin (n + 1) → X.F → ℂ_[p]} {g : Fin (n + 1) → T.KK} (hw : ∀ j, w j ∈ WeightOneHoms₂ A V)
    (h : ∀ j, T.IsFormOfHom₂ V (w j) (g j)) (a : Fin (n + 1) → Qb p) (S : Finset (Fin (n + 1))) :
    (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) ∈ WeightOneHoms₂ A V ∧
      T.IsFormOfHom₂ V (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v)
        (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Om_algebraMap_mul hg ho T hV (hw 0) (h 0) 0
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    obtain ⟨h1, h2⟩ := Om_add_algebraMap_mul hg ho T hV ih.1 (hw j) ih.2 (h j) (a j)
    exact ⟨mem_WK_congr₃ h1 fun v _ => add_comm _ _, add_comm (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) _ ▸
      Om_congr_on_subgroup _ h2 fun v _ => add_comm _ _⟩

end

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.TowerFormsPoints.KY
end

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase} {M : Mod X}

theorem frm_mul_theta_eq_mul_derivation (h : In p) (hsp : AlgebraicFormsSpan p) (T : Pre A) (z : Pt M) (hz : (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A)
    {g : Fin (M.d + 1) → T.KK} (hg : OmZ T.toPre0 z g) {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC} {q : G.De → X.F}
    (hq : IsPt T.toPre0 M.V G io q) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin n → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D) (hx : io T.x ∈ L)
    (j : Fin (M.d + 1)) (k : Fin n) :
    G.frm (z.c j) (fun i => G.hy (fun δ => M.ab (q δ)) i k) * G.θ k = io (g j) * D k (io T.x) := by
  haveI := (h.gal X A T.toPre0 M.V (exists_pair_foxDerivationMatrix M).1).1
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (exists_pair_foxDerivationMatrix M)
  have h1 := ((((h.om X A T M.V (exists_pair_foxDerivationMatrix M).1).1 _ ((hsp X A M z hz).1 j)).2 _ (hg j)).1 _ (z.c j) M.ab hP.2.2.1
    (fun _ _ => rfl) n G io q L x0 F hL D hq.1 hq.2.1 hx hD hq.2.2.2).2 k
  simpa using h1

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.TowerFormsPoints.KY
end
