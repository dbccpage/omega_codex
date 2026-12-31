import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.LimitHomomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs


namespace AbsoluteGrothendieck.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem embedding_coordinate_not_mem_constants_atEveryPrime (h : InAtEveryPrime p) (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io0 : T.KK →+* G.CC) (hov : IsEmbeddingOverAlgClosure₃AtEveryPrime T G io0)
    (f : Fin n → T.KK) (hf0 : f ≠ 0) (hz : ∑ j, G.θ j * io0 (f j) = 0) : io0 T.x ∉ G.C' := by
  intro hx
  have := G.C'_alg
  have hrat : ∀ r : RatFunc (Qb p), (io0.comp (algebraMap (RatFunc (Qb p)) T.KK)) r ∈ G.C' :=
    ratFunc_map_mem_subfield _ G.C' hx fun c => by
      change io0 (algebraMap (RatFunc (Qb p)) T.KK (algebraMap (Qb p) (RatFunc (Qb p)) c)) ∈ G.C'
      rw [← IsScalarTower.algebraMap_apply, hov c]
      exact (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
  have hall : ∀ a, io0 a ∈ G.C' := fun a => by
    have hT : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := by rw [Subgroup.coe_top]; exact isOpen_univ
    obtain ⟨W, hW, haW⟩ := (h.h.gal X A T ⊤ hT).2.2.2.2.1 a
    have := (h.h.gal X A T W hW).1
    obtain ⟨P, hPm, hP⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) (⟨a, haW⟩ : T.M W)
    have e1 := congrArg (algebraMap (T.M W) T.KK) hP
    rw [Polynomial.hom_eval₂, map_zero, ← IsScalarTower.algebraMap_eq] at e1
    have e2 := congrArg io0 e1
    rw [Polynomial.hom_eval₂, map_zero] at e2
    refine mem_subfield_of_algebraic_of_isAlgClosed G.C' ⟨P.map (io0.comp (algebraMap (RatFunc (Qb p)) T.KK)), (hPm.map _).ne_zero,
      fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hrat _
    · rw [Polynomial.eval_map]
      exact e2
  have h3 := eq_zero_of_sum_theta_mul_eq_zero G (fun j => io0 (f j)) (fun j => hall _) hz
  exact hf0 (funext fun j => (map_eq_zero io0).mp (h3 j))

end

end AbsoluteGrothendieck.W82.Ff
