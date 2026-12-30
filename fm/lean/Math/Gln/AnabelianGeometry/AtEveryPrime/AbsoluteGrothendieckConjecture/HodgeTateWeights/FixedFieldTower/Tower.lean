import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.Tower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.ArithmeticAction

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

def kernelFieldTowerAtEveryPrime (hp : 2 ≤ p) (hF : ProP p F) (hA : CurveSurfaceGroup.Act p ρ1 ρ) (hs : CurveSurfaceGroup.Sec p M s) (hc : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1)
    (hG : CurveSurfaceGroup.Grp p S π) : R.PreAtEveryPrime (contextArithActionAtEveryPrime hp hF hA) where
  KK := kernelFixedField π
  E := ⊤
  act := (semidirectFixedFieldAction hs.2.1 hc hG.2.1).comp (⊤ : Subgroup (F ⋊[ρ1] G1)).subtype
  faith := (semidirectFixedFieldAction_injective hs hc hG.2.1 hG.1).comp Subtype.val_injective
  semi := fun e c => semidirectFixedFieldAction_algebraMap_const hs hc hG.2.1 e.1 c
  cont := fun z => by
    obtain ⟨N, U, hN, hU, h⟩ := exists_open_semidirectFixedFieldAction_apply_eq hs hc hG.2.1 hG.1 z
    exact ⟨N, U, hN, hU, fun e h1 h2 => h e.1 h1 h2⟩
  img := fun N _ => ⟨G1, hA.1, fun σ hσ =>
    ⟨⟨SemidirectProduct.inr ⟨σ, hσ⟩, Subgroup.mem_top _⟩, by
      show (SemidirectProduct.inr ⟨σ, hσ⟩ : F ⋊[ρ1] G1).left ∈ N
      rw [SemidirectProduct.left_inr]
      exact N.one_mem, rfl⟩⟩
  D_closed := by
    convert isClosed_univ
    ext d
    simp
  fixX := fun e he r => semidirectFixedFieldAction_algebraMap_ratFunc hs hc hG.2.1 e.1 he r
  fin := by
    obtain ⟨B, hB⟩ := geometric_fixed_mem_span_finset hs hc hG.2.1
    exact ⟨B, fun z hz => hB z fun e he => hz ⟨e, Subgroup.mem_top e⟩ he⟩
  ram := by
    obtain ⟨SK, h⟩ := exists_finset_places_conj_of_nontrivial_stabiliser hs hc hG.2.1 hG
    refine ⟨SK, fun O e he he1 hO => ?_⟩
    obtain ⟨O0, h0, d, hd, hd'⟩ := h O e.1 he (fun k => he1 (Subtype.ext k)) hO
    exact ⟨O0, h0, ⟨d, Subgroup.mem_top d⟩, hd, hd'⟩
variable (hp : 2 ≤ p) (hF : ProP p F) (hA : CurveSurfaceGroup.Act p ρ1 ρ) (hs : CurveSurfaceGroup.Sec p M s) (hc : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1)
  (hG : CurveSurfaceGroup.Grp p S π)

theorem kernelFieldTower_a_atEveryPrime (d : (actionContextAtEveryPrime hp hF hA).F) (z : kernelFixedField π) :
    (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).a d z = semidirectFixedFieldAction hs.2.1 hc hG.2.1 (SemidirectProduct.inl d) z := by
  unfold R.Pre0AtEveryPrime.a
  have h : (SemidirectProduct.inl d : R.ArithmeticSemidirectProductAtEveryPrime (contextArithActionAtEveryPrime hp hF hA)) ∈ (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).E := Subgroup.mem_top _
  exact (dif_pos h).trans rfl

theorem kernelFieldTower_D_atEveryPrime : (kernelFieldTowerAtEveryPrime hp hF hA hs hc hG).D = ⊤ := by
  ext d
  exact iff_of_true (Subgroup.mem_top _) (Subgroup.mem_top d)

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
