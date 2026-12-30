import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.ConjugateStabiliser02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CocycleSubgroup02


namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def semidirectConjHomAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) : X.F →* X.F := (MulAut.conj e.left).toMonoidHom.comp (A.ρ1 e.right).toMonoidHom

theorem inl_semidirectConjHom₈_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) :
    (SemidirectProduct.inl (semidirectConjHomAtEveryPrime e v) : ArithSemidirectProduct₂AtEveryPrime A) = e * SemidirectProduct.inl v * e⁻¹ := by
  ext1 <;> simp [semidirectConjHomAtEveryPrime, mul_assoc]

theorem continuous_semidirectConjHom₉_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) : Continuous (semidirectConjHomAtEveryPrime e) := by
  have h : Continuous fun v : X.F => A.ρ1 e.right v := A.cont.comp (continuous_const.prodMk continuous_id)
  exact (continuous_const.mul h).mul continuous_const

theorem semidirectConjHom_apply_inv₇_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) : semidirectConjHomAtEveryPrime e (semidirectConjHomAtEveryPrime e⁻¹ v) = v :=
  SemidirectProduct.inl_injective (φ := A.ρ1) (by rw [inl_semidirectConjHom₈_atEveryPrime, inl_semidirectConjHom₈_atEveryPrime]; group)

theorem mv_semidirectConjHom_of_stabilises₂_atEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (e : T.E) (he : ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1)
    {d : X.F} (hd : T.MapsPlaceTo₃ d O O) : T.MapsPlaceTo₃ (semidirectConjHomAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) d) O O := by
  have hE : SemidirectProduct.inl d ∈ T.E := hd.1
  have hD : semidirectConjHomAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) d ∈ T.D := by
    change SemidirectProduct.inl _ ∈ T.E
    rw [inl_semidirectConjHom₈_atEveryPrime]; exact T.E.mul_mem (T.E.mul_mem e.2 hE) (T.E.inv_mem e.2)
  refine ⟨hD, fun z => ?_⟩
  have h1 : (⟨_, (hD : SemidirectProduct.inl _ ∈ T.E)⟩ : T.E) = e * ⟨_, hE⟩ * e⁻¹ := Subtype.ext (inl_semidirectConjHom₈_atEveryPrime _ _)
  rw [tw_a_mem_atEveryPrime hD, h1, map_mul, map_mul]
  change _ ↔ T.act e (T.act ⟨_, hE⟩ (T.act e⁻¹ z)) ∈ O.1
  rw [← he, ← tw_a_mem_atEveryPrime hd.1, ← hd.2, he (T.act e⁻¹ z), map_inv]
  simp

end

end AbsoluteGrothendieck.LevelTower.Tw
