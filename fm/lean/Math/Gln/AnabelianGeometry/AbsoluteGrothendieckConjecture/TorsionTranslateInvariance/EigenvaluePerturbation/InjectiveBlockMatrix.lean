import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.BoundedSeries

namespace AbsoluteGrothendieck.W72.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

open Matrix
variable {CC : Type} [Field CC] {ι : Type} [Fintype ι] [DecidableEq ι]

def extendByZeroFinset (B : Finset ι) : (B → CC) →ₗ[CC] (ι → CC) where
  toFun f j := if h : j ∈ B then f ⟨j, h⟩ else 0
  map_add' f g := by ext j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

def matrixBlockLin (M : Matrix ι ι CC) (A B : Finset ι) : (B → CC) →ₗ[CC] (A → CC) :=
  LinearMap.funLeft CC CC (Subtype.val : A → ι) ∘ₗ M.mulVecLin ∘ₗ extendByZeroFinset B

theorem mulVec_extendByZeroFinset_eq_zero (M : Matrix ι ι CC) (A B : Finset ι) (hs : ∀ i j, j ∈ B → M i j ≠ 0 → i ∈ A)
    (f : B → CC) (i : ι) (hi : i ∉ A) : (M *ᵥ extendByZeroFinset B f) i = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ B
  · have : M i j = 0 := by by_contra h; exact hi (hs i j hj h)
    simp [this]
  · simp [extendByZeroFinset, hj]

theorem matrixBlockLin_injective (M : Matrix ι ι CC) (hM : Function.Injective M.mulVec) (A B : Finset ι)
    (hs : ∀ i j, j ∈ B → M i j ≠ 0 → i ∈ A) : Function.Injective (matrixBlockLin M A B) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have h1 : M *ᵥ extendByZeroFinset B f = 0 := by
    funext i
    by_cases hi : i ∈ A
    · have := congrFun hf ⟨i, hi⟩
      simpa [matrixBlockLin, LinearMap.funLeft] using this
    · exact mulVec_extendByZeroFinset_eq_zero M A B hs f i hi
  have h2 : extendByZeroFinset B f = 0 := hM (by rw [h1, Matrix.mulVec_zero])
  funext j
  have := congrFun h2 j.1
  simpa [extendByZeroFinset, j.2] using this

theorem card_le_card_of_mulVec_injective (M : Matrix ι ι CC) (hM : Function.Injective M.mulVec) (A B : Finset ι)
    (hs : ∀ i j, j ∈ B → M i j ≠ 0 → i ∈ A) : B.card ≤ A.card := by
  have := LinearMap.finrank_le_finrank_of_injective (matrixBlockLin_injective M hM A B hs)
  simpa [Module.finrank_fintype_fun_eq_card] using this

theorem exists_supported_mulVec_eq_single (M : Matrix ι ι CC) (hM : Function.Injective M.mulVec) (A B : Finset ι)
    (hs : ∀ i j, j ∈ B → M i j ≠ 0 → i ∈ A) (hc : B.card = A.card) (i0 : ι) (hi0 : i0 ∈ A) :
    ∃ z : ι → CC, (∀ j, j ∉ B → z j = 0) ∧ M *ᵥ z = Pi.single i0 1 := by
  have hfr : Module.finrank CC (B → CC) = Module.finrank CC (A → CC) := by
    simp [Module.finrank_fintype_fun_eq_card, hc]
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp
    (matrixBlockLin_injective M hM A B hs) (Pi.single ⟨i0, hi0⟩ 1)
  refine ⟨extendByZeroFinset B f, fun j hj => by simp [extendByZeroFinset, hj], ?_⟩
  funext i
  by_cases hi : i ∈ A
  · have := congrFun hf ⟨i, hi⟩
    simp only [matrixBlockLin, LinearMap.funLeft, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_apply, Matrix.mulVecLin_apply] at this
    rw [this, Pi.single_apply, Pi.single_apply]
    simp [Subtype.ext_iff]
  · rw [mulVec_extendByZeroFinset_eq_zero M A B hs f i hi, Pi.single_apply, if_neg (fun h : i = i0 => hi (h ▸ hi0))]

end
end AbsoluteGrothendieck.W72.Core
