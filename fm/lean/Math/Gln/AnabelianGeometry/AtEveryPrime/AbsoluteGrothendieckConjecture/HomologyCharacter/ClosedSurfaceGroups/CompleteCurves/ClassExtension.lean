import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.ClassExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Points

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime (F g x)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (ArithAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.L0 (Qb chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem differential_mem_fixedField_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) {g : T.KK} (h : T.IsSplitFormOfHom V w g) : g ∈ T.M V := by
  haveI := (hG X A T.toPre0AtEveryPrime V hV).1
  obtain ⟨g0, h0, -⟩ := (((hO X A T V hV).1 w hw).2 g h).2.1
  exact h0 ▸ g0.2

theorem exists_differential_of_weightOne_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) : ∃ g, T.IsSplitFormOfHom V w g := by
  haveI := (hG X A T.toPre0AtEveryPrime V hV).1
  exact ((hO X A T V hV).1 w hw).1.exists

theorem forms_subset_of_le_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V N : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : IsOpen (N : Set X.F)) (hle : N ≤ V) : T.Frm V ⊆ T.Frm N := by
  rintro g ⟨w, hw, h⟩
  haveI := (hG X A T.toPre0AtEveryPrime V hV).1
  exact ⟨w, (((hO X A T V hV).1 w hw).2 g h).2.2.1 N hN hle⟩

theorem ratioField_le_of_le_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V N : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : IsOpen (N : Set X.F)) (hle : N ≤ V) : T.SplitFormRatioField V ≤ T.SplitFormRatioField N := by
  refine IntermediateField.adjoin.mono _ _ _ ?_
  rintro z ⟨g, hg1, g', hg2, rfl⟩
  exact ⟨g, forms_subset_of_le_atEveryPrime hG hO T hV hN hle hg1, g', forms_subset_of_le_atEveryPrime hG hO T hV hN hle hg2, rfl⟩

theorem mem_fixedField_of_mem_ratioField_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (z : T.KK) (hz : z ∈ T.SplitFormRatioField V) : z ∈ T.M V := by
  have hle : T.SplitFormRatioField V ≤ (T.M V).restrictScalars (Qb p) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact (IntermediateField.mem_restrictScalars _).mpr
      ((T.M V).div_mem (differential_mem_fixedField_atEveryPrime hG hO T hV hw hg) (differential_mem_fixedField_atEveryPrime hG hO T hV hw' hg'))
  exact (IntermediateField.mem_restrictScalars _).mp (hle hz)

theorem mem_classStabiliser_of_fixes_differential_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (hI : DifferentialInjectiveAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : V.Normal) (hVD : V ≤ T.D) {m : X.F} (hm : m ∈ T.D)
    {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V) {g : T.KK} (hg : T.IsSplitFormOfHom V w g) (hfix : T.a m g = g) :
    m ∈ fxI V hN w := by
  haveI := (hG X A T.toPre0AtEveryPrime V hV).1
  obtain ⟨Dx, hDx, -⟩ := (hO X A T V hV).2
  have hm' : SemidirectProduct.inl m ∈ T.E := hm
  have hx : T.act ⟨_, hm'⟩ T.x = T.x := T.fixX ⟨_, hm'⟩ rfl _
  have h := (((hO X A T V hV).1 w hw).2 g hg).2.2.2.2 ⟨_, hm'⟩ V (fun y => w (m⁻¹ * y * m)) Dx hDx
    (fun v v' hv => by
      have e : v' = m * v * m⁻¹ := SemidirectProduct.inl_injective (φ := A.ρ1)
        (by rw [hv, map_mul, map_mul, map_inv])
      have e2 : m⁻¹ * v' * m = v := by rw [e]; group
      refine ⟨⟨fun h => e2 ▸ hN.conj_mem' v' h m, fun h => e ▸ hN.conj_mem v h m⟩, ?_⟩
      show w (m⁻¹ * v' * m) = chi p 1 * (1 : padicAbsGaloisGroup p) • w v
      rw [AbsoluteGrothendieck.CrossedProductTowers.E3.e3_chi_one, AbsoluteGrothendieck.CrossedProductTowers.E3.e3_smul_one, one_mul, e2])
  rw [hx, hDx, mul_one, ← towerAction_eq_act_of_inl_mem₂_atEveryPrime T.toPre0AtEveryPrime hm', hfix] at h
  have h2 := (((hO X A T V hV).1 w hw).2 g hg).2.2.2.1 _ h.1 g h.2 (-1)
  have e0 : g + algebraMap (Qb p) T.KK (-1) * g = 0 := by simp
  rw [e0] at h2
  intro v hv
  have h3 : w v + algebraMap (Qb p) ℂ_[p] (-1) * w (m⁻¹ * v * m) = 0 :=
    hI X A T V hV _ h2.1 h2.2 v ⟨hVD hv, hv⟩
  rw [map_neg, map_one] at h3
  linear_combination -h3

theorem invariant_class_extends_to_zpowers_sup_atEveryPrime {V : Subgroup X.F} (hN : V.Normal) {m : X.F} {w w0 : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHomsAtEveryPrime A V)
    (hm : m ∈ fxI V hN w) (hw0 : w0 ∈ SplitWeightOneHomsAtEveryPrime A (Subgroup.zpowers m ⊔ V)) :
    (fun y => (V.index : ℂ_[p])⁻¹ * w (y ^ V.index)) ∈ SplitWeightOneHomsAtEveryPrime A (Subgroup.zpowers m ⊔ V) := by
  obtain ⟨h1, h2, U, hU, h3⟩ := hw
  obtain ⟨-, -, U', hU', h3'⟩ := hw0
  refine ⟨?_, fun y hy y' hy' => ?_, U ⊓ U', hU.inter hU', fun u hu y hy => ⟨(h3' u hu.2 y hy).1, ?_⟩⟩
  · exact continuousOn_const.mul (h1.comp (continuous_pow V.index).continuousOn fun y _ => V.pow_index_mem y)
  · show _ * w _ = _ * w _ + _ * w _
    rw [additiveOn_pow_index_mul hN h2 hm hy hy', mul_add]
  · have hs := padicAbsGalois_smul_algebraMap (u : padicAbsGaloisGroup p) ((V.index : ℚ_[p])⁻¹)
    rw [map_inv₀, map_natCast] at hs
    show _ * w (A.ρ1 u y ^ V.index) = _ * (u : padicAbsGaloisGroup p) • (_ * w (y ^ V.index))
    rw [← map_pow, (h3 u hu.1 _ (V.pow_index_mem y)).2, AbsoluteGrothendieck.CrossedProductTowers.OM.absGalois_smul_mul, hs]
    ring

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
