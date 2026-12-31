import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.LiftModOpenSubgroup

namespace AbsoluteGrothendieck.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem pt_fix_closure {CC : Type} [Field CC] (σ : RingAut CC) (s : Set CC) (hs : ∀ a ∈ s, σ a = a) :
    ∀ a ∈ Subfield.closure s, σ a = a := fun _ ha =>
  (Subfield.closure_le.mpr (show s ⊆ (σ.toRingHom.eqLocusField (RingHom.id CC) : Set CC) from hs)) ha

theorem pt_fix_H0 {n : ℕ} (G : GaussField₂ p n) (U : Subgroup (padicInertiaSubgroup p)) (σ : RingAut G.CC) (u : padicInertiaSubgroup p)
    (hu : u ∈ U) (hOv : G.IsIsometricAutomorphismOver σ (u : padicAbsGaloisGroup p)) : ∀ a ∈ fixedConstantsThetaField G U, σ a = a := by
  have hσc : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hOv.1).continuous
  let E : Subfield G.CC := σ.toRingHom.eqLocusField (RingHom.id G.CC)
  have hE : IsClosed (E : Set G.CC) := isClosed_eq hσc continuous_id
  have hK : Subfield.closure (G.io '' GaussFieldAbelConverse.fixSet U ∪ Set.range G.θ) ≤ E := by
    intro a ha
    refine pt_fix_closure σ _ ?_ a ha
    rintro _ (⟨c, hc, rfl⟩ | ⟨k, rfl⟩)
    · rw [hOv.2.1]
      exact congrArg G.io (hc u hu)
    · exact hOv.2.2 k
  exact fun a ha => Subfield.topologicalClosure_minimal _ hK hE ha

theorem pt_res_eq {CC : Type} [NontriviallyNormedField CC] {S : gaussFieldSetting p CC} (Ar : GaussFieldAbelConverse.GaussFieldArithmeticForm S)
    (res : isometricAutFixing Ar.H →* Ar.U) (hres : GaussFieldAbelConverse.IsRes Ar res) (σ : isometricAutFixing Ar.H) (u : padicInertiaSubgroup p)
    (hσ : ∀ a, σ.1 (Ar.io a) = Ar.io ((u : padicAbsGaloisGroup p) • a)) : (res σ : padicInertiaSubgroup p) = u := by
  apply Subtype.ext
  apply AlgEquiv.ext
  intro b
  have h1 := hres σ (algebraMap (Qb p) ℂ_[p] b)
  rw [hσ] at h1
  have h2 := Ar.io.injective h1
  have h3 : ((u : padicAbsGaloisGroup p) • algebraMap (Qb p) ℂ_[p] b) =
      ((((res σ : Ar.U) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • algebraMap (Qb p) ℂ_[p] b) := h2
  have h4 := (padicAbsGalois_smul_coe (u : padicAbsGaloisGroup p) b).symm.trans (h3.trans (padicAbsGalois_smul_coe _ b))
  exact ((algebraMap (Qb p) ℂ_[p]).injective h4).symm

end
end AbsoluteGrothendieck.TowerFormsPoints.PT
