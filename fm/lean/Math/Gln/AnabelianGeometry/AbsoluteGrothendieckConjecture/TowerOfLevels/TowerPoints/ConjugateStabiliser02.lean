import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.FixedPlace02

namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

def semidirectConjHom (e : ArithSemidirectProduct₂ A) : X.F →* X.F := (MulAut.conj e.left).toMonoidHom.comp (A.ρ1 e.right).toMonoidHom

theorem inl_semidirectConjHom₈ (e : ArithSemidirectProduct₂ A) (v : X.F) :
    (SemidirectProduct.inl (semidirectConjHom e v) : ArithSemidirectProduct₂ A) = e * SemidirectProduct.inl v * e⁻¹ := by
  ext1 <;> simp [semidirectConjHom, mul_assoc]

theorem continuous_semidirectConjHom₉ (e : ArithSemidirectProduct₂ A) : Continuous (semidirectConjHom e) := by
  have h : Continuous fun v : X.F => A.ρ1 e.right v := A.cont.comp (continuous_const.prodMk continuous_id)
  exact (continuous_const.mul h).mul continuous_const

theorem semidirectConjHom_apply_inv₇ (e : ArithSemidirectProduct₂ A) (v : X.F) : semidirectConjHom e (semidirectConjHom e⁻¹ v) = v :=
  SemidirectProduct.inl_injective (φ := A.ρ1) (by rw [inl_semidirectConjHom₈, inl_semidirectConjHom₈]; group)

theorem mv_semidirectConjHom_of_stabilises₂ (T : Pre0 A) (O : Place (Qb p) T.KK) (e : T.E) (he : ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1)
    {d : X.F} (hd : T.MapsPlaceTo₃ d O O) : T.MapsPlaceTo₃ (semidirectConjHom (e : ArithSemidirectProduct₂ A) d) O O := by
  have hE : SemidirectProduct.inl d ∈ T.E := hd.1
  have hD : semidirectConjHom (e : ArithSemidirectProduct₂ A) d ∈ T.D := by
    change SemidirectProduct.inl _ ∈ T.E
    rw [inl_semidirectConjHom₈]; exact T.E.mul_mem (T.E.mul_mem e.2 hE) (T.E.inv_mem e.2)
  refine ⟨hD, fun z => ?_⟩
  have h1 : (⟨_, (hD : SemidirectProduct.inl _ ∈ T.E)⟩ : T.E) = e * ⟨_, hE⟩ * e⁻¹ := Subtype.ext (inl_semidirectConjHom₈ _ _)
  rw [tw_a_mem hD, h1, map_mul, map_mul]
  change _ ↔ T.act e (T.act ⟨_, hE⟩ (T.act e⁻¹ z)) ∈ O.1
  rw [← he, ← tw_a_mem hd.1, ← hd.2, he (T.act e⁻¹ z), map_inv]
  simp

end
end AbsoluteGrothendieck.LevelTower.Tw
