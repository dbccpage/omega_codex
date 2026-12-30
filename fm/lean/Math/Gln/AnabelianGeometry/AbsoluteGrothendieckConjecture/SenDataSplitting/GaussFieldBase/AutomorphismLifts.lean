import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.KrullTopology
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.HodgeTateLatticeBase.Construction

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

theorem genOver_zero_X : GaussFieldAbelConverse.GenOver G.FF (Subfield.closure ((G.FF : Set G.CC) ∪ {0})) 0 Polynomial.X := by
  refine ⟨Polynomial.monic_X, fun n => ?_, by simp, fun q hq _ h0 => ?_, rfl⟩
  · rw [Polynomial.coeff_X]
    split_ifs
    · exact ⟨one_mem _, by simp⟩
    · exact ⟨zero_mem _, by simp⟩
  · rw [Polynomial.natDegree_X]
    by_contra h1
    have h2 : q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h2, Polynomial.eval_C] at h0
    apply hq
    rw [Polynomial.eq_C_of_natDegree_eq_zero h2, h0, map_zero]

abbrev gaussFieldSettingZero : gaussFieldSetting p G.CC := G.ext (genOver_zero_X G)

theorem gaussField_isClosed_FF : IsClosed (G.FF : Set G.CC) := by
  rw [G.FF_eq]; exact isClosed_closure

theorem mem_FF_of_mem_closure_union_range {z : G.CC} (hz : z ∈ Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ)) :
    z ∈ G.FF := by
  show z ∈ (G.FF : Set G.CC)
  rw [G.FF_eq]; exact subset_closure hz

abbrev fixedGaussSubfieldClosure (U : Subgroup (padicInertiaSubgroup p)) : Subfield G.CC :=
  (Subfield.closure (G.io '' GaussFieldAbelConverse.fixSet U ∪ Set.range G.θ)).topologicalClosure

theorem fixedGaussSubfieldClosure_le (U : Subgroup (padicInertiaSubgroup p)) : fixedGaussSubfieldClosure G U ≤ G.FF := by
  refine Subfield.topologicalClosure_minimal _ (Subfield.closure_le.2 ?_) (gaussField_isClosed_FF G)
  rintro _ (⟨z, -, rfl⟩ | ⟨k, rfl⟩)
  · exact mem_FF_of_mem_closure_union_range G (Subfield.subset_closure (Or.inl ((G.memIffMemRangeEmbedding _).2 ⟨z, rfl⟩)))
  · exact mem_FF_of_mem_closure_union_range G (Subfield.subset_closure (Or.inr ⟨k, rfl⟩))

def gaussArithmeticForm (U : Subgroup (padicInertiaSubgroup p)) (hU : IsOpen (U : Set (padicInertiaSubgroup p))) : GaussFieldAbelConverse.GaussFieldArithmeticForm (gaussFieldSettingZero G) where
  io := G.io
  io_norm := G.io_norm
  memIffMemRangeEmbedding := G.memIffMemRangeEmbedding
  U := U
  U_open := hU
  H0 := fixedGaussSubfieldClosure G U
  H0_eq := rfl
  x_alg := ⟨Polynomial.X, Polynomial.X_ne_zero, fun n => by
    rw [Polynomial.coeff_X]; split_ifs
    · exact one_mem _
    · exact zero_mem _, by simp only [Polynomial.eval_X]; rfl⟩
  H := Subfield.closure ((fixedGaussSubfieldClosure G U : Set G.CC) ∪ {(gaussFieldSettingZero G).x})
  H_eq := rfl
  H_le := Subfield.closure_le.2 fun z hz => by
    rcases hz with hz | hz
    · exact Subfield.subset_closure (Or.inl (fixedGaussSubfieldClosure_le G U hz))
    · rw [Set.mem_singleton_iff] at hz
      rw [hz]; exact zero_mem _

theorem exists_isometricAut_lift (U : Subgroup (padicInertiaSubgroup p)) (hU : IsOpen (U : Set (padicInertiaSubgroup p)))
    (res : isometricAutFixing (gaussArithmeticForm G U hU).H →* (gaussArithmeticForm G U hU).U) (hR : GaussFieldAbelConverse.IsRes (gaussArithmeticForm G U hU) res)
    (σ : RingAut G.CC) (u : padicInertiaSubgroup p) (hu : u ∈ U) (hσ : G.IsIsometricAutomorphismOver σ u) :
    ∃ γ : isometricAutFixing (gaussArithmeticForm G U hU).H, (res γ : padicInertiaSubgroup p) = u ∧ ∀ a, γ.1 a = σ a := by
  unfold GaussField₂.IsIsometricAutomorphismOver at hσ
  have hc : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hσ.1).continuous
  let T : Subfield G.CC := RingHom.eqLocusField σ.toRingHom (RingHom.id G.CC)
  have hT : IsClosed (T : Set G.CC) := isClosed_eq hc continuous_id
  have h0 : fixedGaussSubfieldClosure G U ≤ T := by
    refine Subfield.topologicalClosure_minimal _ (Subfield.closure_le.2 ?_) hT
    rintro _ (⟨z, hz, rfl⟩ | ⟨k, rfl⟩)
    · show σ (G.io z) = G.io z
      rw [hσ.2.1]
      exact congrArg G.io (hz u hu)
    · exact hσ.2.2 k
  have hH : ∀ a ∈ (gaussArithmeticForm G U hU).H, σ a = a := by
    have h1 : Subfield.closure ((fixedGaussSubfieldClosure G U : Set G.CC) ∪ {0}) ≤ T := Subfield.closure_le.2 fun z hz => by
      rcases hz with hz | hz
      · exact h0 hz
      · rw [Set.mem_singleton_iff] at hz
        rw [hz]; exact zero_mem _
    exact fun a ha => h1 ha
  let γ : isometricAutFixing (gaussArithmeticForm G U hU).H := ⟨σ, hσ.1, hH⟩
  refine ⟨γ, ?_, fun a => rfl⟩
  have hinj := (AddMonoidHomClass.isometry_of_norm G.io G.io_norm).injective
  have h2 : ∀ z : ℂ_[p], (((res γ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) • z = (u : padicAbsGaloisGroup p) • z := fun z => by
    apply hinj
    exact (hR γ z).symm.trans (hσ.2.1 z)
  have h3 : u⁻¹ * (res γ : padicInertiaSubgroup p) = 1 := by
    refine AbsoluteGrothendieck.MultivariableSenOperator.Base.padicInertia_eq_one_of_smul_eq _ fun z => ?_
    have e1 : ((u⁻¹ * (res γ : padicInertiaSubgroup p) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) =
        (u : padicAbsGaloisGroup p)⁻¹ * ((res γ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := by simp
    show ((u⁻¹ * (res γ : padicInertiaSubgroup p) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • z = z
    rw [e1]
    refine (mul_smul (u : padicAbsGaloisGroup p)⁻¹ ((res γ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) z).trans ?_
    exact (congrArg ((u : padicAbsGaloisGroup p)⁻¹ • ·) (h2 z)).trans (inv_smul_smul (u : padicAbsGaloisGroup p) z)
  exact (inv_mul_eq_one.1 h3).symm

end

end AbsoluteGrothendieck.W71.GaussFieldBase
