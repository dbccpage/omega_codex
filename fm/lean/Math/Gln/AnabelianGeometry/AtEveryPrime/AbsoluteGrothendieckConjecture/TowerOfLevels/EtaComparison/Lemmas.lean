import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Lemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chain_apply_iota0₃_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A) (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0)
    (hy : Φ.Chain a y) : ∀ (m : ℕ) (j : Φ.J 0), y m (Φ.ι0 m j) = y 0 j := by
  intro m
  induction m with
  | zero => intro j; rfl
  | succ m ih =>
    intro j
    change y (m + 1) ((Φ.s m).ι (Φ.ι0 m j)) = y 0 j
    rw [(hy m).2, ih]

theorem isHom_mod_ab_apply₂_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (r : Fin M.h) : IsHom p M.V fun v => M.ab v r := by
  obtain ⟨-, -, act, c, up, U, hpair, -⟩ := M.ex
  exact hpair.2.2.1 r

theorem gHom_ab_comp_of_isQ₃_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (hqw : TowerStabiliserGroupAtEveryPrime p) (hG : G0AtEveryPrime X) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) (hT : Φ.GeneratedWithMatrixAction T f)
    (hP : Φ.SendsGeneratorsToChain a T f τ) (hQ : Φ.IsLiftingSection T τ q) (i : ℕ) : (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => (Φ.M i).ab (q σ) := by
  obtain ⟨-, -, hW, -⟩ := hqw X A hG Φ a T f τ hT hP
  obtain ⟨W, -, -, -, -, hg⟩ := hW q hQ i
  exact hg _ (Φ.M i).ab fun r => isHom_mod_ab_apply₂_atEveryPrime _ r

theorem hy_coordinate_projection_atEveryPrime (hI : InAtEveryPrime p) {g h : ℕ} (G : GaussField₂ p g) (P : G.De → Fin h → ℤ_[p]) (hP : G.IsContinuousHomOnOpenSubgroup P) (r : Fin h)
    (b : Fin g) : G.hy (fun δ => ![P δ r]) 0 b = G.hy P r b := by
  let π : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 1 → ℤ_[p]) := LinearMap.pi fun _ => LinearMap.proj r
  have e : (fun δ => ![P δ r]) = fun δ => π (P δ) := by
    funext δ k
    rw [Fin.fin_one_eq_zero k]
    rfl
  rw [e, (((hI.hy g h G).2.1 P hP).2.2.2.1 1 π).2 0 b]
  rw [Finset.sum_eq_single r]
  · simp [π]
  · intro i' _ hi'
    simp [π, Ne.symm hi']
  · intro h'; exact absurd (Finset.mem_univ r) h'

theorem baseEtaMatrix_eq_mul_of_at_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (hb0 : AncestorLimitsBaseLevelAtEveryPrime p) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (u : Φ.I 0)
    (y : Φ.J 0 → Φ.C 0) (hat : Φ.PointTendsToClass 0 u y) (h1 : y a = 1) (j b : Φ.J 0) :
    Φ.EtaCoordinatesAtLevelZero u j b = Φ.EtaCoordinatesAtLevelZero u a b * y j := by
  obtain ⟨hA, -, -, -, -, -, h0⟩ := hb0 X A Φ
  have ht := ((hA 0 u).2.2.1 a y hat h1).2.1 j b
  have e : (fun t => Φ.Y 0 u t j b) = fun _ => Φ.EtaCoordinatesAtLevelZero u j b := funext fun t => (h0 u).2.1 t j b
  rw [e] at ht
  exact tendsto_const_nhds_iff.1 ht

theorem eq_zero_on_span_weightZero_atEveryPrime {X : CtxAtEveryPrime p} {V : Subgroup X.F} {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω]
    (𝒴 : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] Ω) (h0 : ∀ φ : ContinuousPadicComplexHoms p V, (φ : V → ℂ_[p]) ∈ HomsOfWeight₂ p X.ρ V 0 → 𝒴 φ = 0)
    (ψ : ContinuousPadicComplexHoms p V) (hψ : (ψ : V → ℂ_[p]) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ V 0)) : 𝒴 ψ = 0 := by
  have key : ∀ g ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ V 0), ∃ hh : g ∈ ContinuousPadicComplexHoms p V, 𝒴 ⟨g, hh⟩ = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨H, h1, h2, he⟩ := hg
      exact ⟨he.1, h0 ⟨g, he.1⟩ ⟨H, h1, h2, he⟩⟩
    | zero => exact ⟨(ContinuousPadicComplexHoms p V).zero_mem, 𝒴.map_zero⟩
    | add g1 g2 _ _ ih1 ih2 =>
      obtain ⟨k1, e1⟩ := ih1
      obtain ⟨k2, e2⟩ := ih2
      refine ⟨(ContinuousPadicComplexHoms p V).add_mem k1 k2, ?_⟩
      have : (⟨g1 + g2, (ContinuousPadicComplexHoms p V).add_mem k1 k2⟩ : ContinuousPadicComplexHoms p V) = ⟨g1, k1⟩ + ⟨g2, k2⟩ := rfl
      rw [this, map_add, e1, e2, add_zero]
    | smul c g _ ih =>
      obtain ⟨k, e⟩ := ih
      refine ⟨(ContinuousPadicComplexHoms p V).smul_mem c k, ?_⟩
      have : (⟨c • g, (ContinuousPadicComplexHoms p V).smul_mem c k⟩ : ContinuousPadicComplexHoms p V) = c • ⟨g, k⟩ := rfl
      rw [this, map_smul, e, smul_zero]
  obtain ⟨hh, e⟩ := key _ hψ
  exact e

end

end AbsoluteGrothendieck.LevelTower.Pp
