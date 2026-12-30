import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.BaseFunctionField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.Tower

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F}
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [IsGalois M Ω] {π : (Ω ≃ₐ[M] Ω) →* F}
  {s : G1 →* RingAut Ω} {S : Finset (Place (Qb p) M)}
  (hp : 2 ≤ p) (hF : ProP p F) (hA : CurveSurfaceGroup.Act p ρ1 ρ) (hs : CurveSurfaceGroup.Sec p M s) (hc : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1)
  (hG : CurveSurfaceGroup.Grp p S π)

theorem M_iff_atEveryPrime (z : kernelFixedField π) :
    z ∈ (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).M ⊤ ↔ ∃ m : M, algebraMap M (kernelFixedField π) m = z := by
  constructor
  · intro hz
    have h1 : (z : Ω) ∈ (⊥ : IntermediateField M Ω) := by
      rw [InfiniteGalois.mem_bot_iff_fixed]
      intro γ
      have := congrArg Subtype.val (hz (π γ) ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩)
      have e2 := kernelFieldTower_a_atEveryPrime hp hF hA hs hc hG (π γ) z
      rw [e2, inl_val hs hc hG] at this
      rw [← apply_eq_of_mem_kernelFixedField_of_map_eq π (kernelQuotientLift_pi hG.2.1 (π γ)) z.2]
      exact this
    obtain ⟨m, hm⟩ := IntermediateField.mem_bot.1 h1
    exact ⟨m, Subtype.ext hm⟩
  · rintro ⟨m, rfl⟩ d _
    rw [kernelFieldTower_a_atEveryPrime hp hF hA hs hc hG d]
    apply Subtype.ext
    exact (inl_val hs hc hG d (algebraMap M _ m)).trans (AlgEquiv.commutes _ m)

def kernelTowerBaseMapAtEveryPrime : M →ₗ[RatFunc (Qb p)] (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).M ⊤ where
  toFun m := ⟨algebraMap M (kernelFixedField π) m, (M_iff_atEveryPrime hp hF hA hs hc hG _).2 ⟨m, rfl⟩⟩
  map_add' a b := Subtype.ext (map_add _ a b)
  map_smul' c m := by
    apply Subtype.ext
    show algebraMap M (kernelFixedField π) (c • m) = algebraMap (RatFunc (Qb p)) (kernelFixedField π) c * algebraMap M (kernelFixedField π) m
    rw [Algebra.smul_def, map_mul]
    rfl

theorem finrank_kernelFieldTower_top_atEveryPrime : Module.finrank (RatFunc (Qb p)) ((kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).M ⊤) =
    Module.finrank (RatFunc (Qb p)) M := by
  have hb : Function.Bijective (kernelTowerBaseMapAtEveryPrime hp hF hA hs hc hG) := by
    refine ⟨fun a b h => (algebraMap M (kernelFixedField π)).injective (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨m, hm⟩ := (M_iff_atEveryPrime hp hF hA hs hc hG z.1).1 z.2
    exact ⟨m, Subtype.ext hm⟩
  exact (LinearEquiv.ofBijective _ hb).finrank_eq.symm

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
