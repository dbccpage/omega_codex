import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Persistence.WeightZeroForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.TowerDefs


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Xx
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem exists_basis_continuous_hom_expansion_atEveryPrime (X : CtxAtEveryPrime p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    ∃ (h : ℕ) (a : Fin h → V) (π : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => π v i) ∧
      ∀ ψ ∈ ContinuousPadicComplexHoms p V, ∀ v : V, ψ v = ∑ i, GaussFieldAbelConverse.zc p (π v i) * ψ (a i) := by
  obtain ⟨h, a, π, h1, h2⟩ := Hi.hc_rep X.hyp.1.2.2.1 X.hyp.1.2.2.2.1 hV
  exact ⟨h, a, fun v i => π i v, h1, h2⟩

theorem zc_comp_mem_homSpace_atEveryPrime {V : Subgroup X.F} {l : X.F → ℤ_[p]} (hl : IsHom p V l) : (fun v : V => GaussFieldAbelConverse.zc p (l v)) ∈ ContinuousPadicComplexHoms p V :=
  ⟨(SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp hl.1.domRestrict, fun v w => by
    simp only [Subgroup.coe_mul, hl.2 _ v.2 _ w.2, map_add]⟩

theorem isHom_eq_sum_basis_atEveryPrime {V : Subgroup X.F} {h : ℕ} {a : Fin h → V} {π : X.F → Fin h → ℤ_[p]}
    (hb : ∀ ψ ∈ ContinuousPadicComplexHoms p V, ∀ v : V, ψ v = ∑ i, GaussFieldAbelConverse.zc p (π v i) * ψ (a i)) {l : X.F → ℤ_[p]} (hl : IsHom p V l)
    {v : X.F} (hv : v ∈ V) : l v = ∑ i, l (a i) * π v i := by
  have hinj : Function.Injective (GaussFieldAbelConverse.zc p) :=
    (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  apply hinj
  rw [hb _ (zc_comp_mem_homSpace_atEveryPrime hl) ⟨v, hv⟩, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Xx

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Xx
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} {Φ : FamAtEveryPrime A} {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK}
  {τ : T.KK →+* Φ.C 0} {q : (Φ.z 0).G.De → X.F}

theorem homSpace_apply_conj_atEveryPrime {V : Subgroup X.F} {φ : V → ℂ_[p]} (hφ : φ ∈ ContinuousPadicComplexHoms p V) (v w : V) : φ (v * w * v⁻¹) = φ w := by
  have h1 : φ 1 = 0 := by simpa using hφ.2 1 1
  have h2 := hφ.2 v v⁻¹
  rw [mul_inv_cancel, h1] at h2
  rw [hφ.2, hφ.2, add_right_comm, ← h2, zero_add]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Xx

end
