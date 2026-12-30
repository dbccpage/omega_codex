import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.CentreAction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.Operators.CentralEigenfunctions.Eigenfunction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)

variable (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

variable (N) in
theorem exists_unit (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (χ : (Z2 p)ˣ →* (Z2 p)ˣ)
    (hχ : IsLocallyConstant χ) (h2 : χ ^ (p ^ 2 - 1) = 1) :
    ∃ f : GL (Fin N) K → E.𝔸 Λ, IsCc f ∧ (∀ z g, f (cen N F z * g) = (χ z : Z2 p) • f g) ∧
      (∃ α, IsUnit (E.twist η hη (mu F s S Λ f α))) ∧
      ∃ α, IsUnit (mu F s S Λ (fun g => (η (S.π g.det))⁻¹.val • E.twist η hη (f g)) α) := by
  obtain ⟨f₀, lc₀, hcs₀, supp₀, f₀_one, eig₀⟩ := ArtinAllFieldsProofs.CentralEigenfunction.exists_eig F (N := N) χ hχ
  have hdet : Continuous fun g : GL (Fin N) K => S.π g.det :=
    (map_continuous S.π).comp GeneralLinearGroup.continuous_det
  refine ⟨fun g => algebraMap Λ (E.𝔸 Λ) (algebraMap (Z2 p) Λ (f₀ g)), ?_, ?_, ?_, ?_⟩
  · exact ⟨lc₀.comp (fun a => algebraMap Λ (E.𝔸 Λ) (algebraMap (Z2 p) Λ a)), hcs₀.comp_left (g := fun a => algebraMap Λ (E.𝔸 Λ) (algebraMap (Z2 p) Λ a)) (by simp)⟩
  · intro z g
    show algebraMap Λ (E.𝔸 Λ) (algebraMap (Z2 p) Λ (f₀ (cen N F z * g))) =
      ((χ z : (Z2 p)ˣ) : Z2 p) • algebraMap Λ (E.𝔸 Λ) (algebraMap (Z2 p) Λ (f₀ g))
    rw [eig₀, map_mul, map_mul, Algebra.smul_def]
    rfl
  · have hc : IsCont (maximalIdeal Λ) fun g => algebraMap (Z2 p) Λ (f₀ g) :=
      ⟨hcs₀.comp_left (g := algebraMap (Z2 p) Λ) (map_zero _), fun e => lc₀.comp (fun a => Ideal.Quotient.mk (maximalIdeal Λ ^ e) (algebraMap (Z2 p) Λ a))⟩
    have hs : Function.support (fun g => algebraMap (Z2 p) Λ (f₀ g)) ⊆ cpt K N := by
      intro g hg
      refine supp₀ g fun h => hg ?_
      show algebraMap (Z2 p) Λ (f₀ g) = 0
      rw [h, map_zero]
    obtain ⟨α, hα⟩ := mu_unit F s S Λ hc hs (g := 1) (by rw [f₀_one, map_one]; exact isUnit_one)
    exact ⟨α, hα.map (E.twist η hη)⟩
  · have hc : IsCont (maximalIdeal Λ) fun g : GL (Fin N) K =>
        (((η (S.π g.det))⁻¹ : Λˣ) : Λ) * algebraMap (Z2 p) Λ (f₀ g) := by
      refine ⟨HasCompactSupport.mul_left (f := fun g : GL (Fin N) K => (((η (S.π g.det))⁻¹ : Λˣ) : Λ))
        (hcs₀.comp_left (g := algebraMap (Z2 p) Λ) (map_zero _)), fun e => ?_⟩
      have d : (Ideal.Quotient.mk (maximalIdeal Λ ^ e) ∘ fun g : GL (Fin N) K =>
            (((η (S.π g.det))⁻¹ : Λˣ) : Λ) * algebraMap (Z2 p) Λ (f₀ g)) =
          ((fun x : G => Ideal.Quotient.mk (maximalIdeal Λ ^ e) (((η x)⁻¹ : Λˣ) : Λ)) ∘
              fun g : GL (Fin N) K => S.π g.det) *
            ((fun a => Ideal.Quotient.mk (maximalIdeal Λ ^ e) (algebraMap (Z2 p) Λ a)) ∘ f₀) :=
        funext fun g => map_mul _ _ _
      rw [d]
      exact ((ArtinAllFieldsProofs.CentralEigenfunction.lc_inv η hη e).comp_continuous hdet).mul (lc₀.comp _)
    have hs : Function.support (fun g : GL (Fin N) K =>
        (((η (S.π g.det))⁻¹ : Λˣ) : Λ) * algebraMap (Z2 p) Λ (f₀ g)) ⊆ cpt K N := by
      intro g hg
      refine supp₀ g fun h => hg ?_
      show (((η (S.π g.det))⁻¹ : Λˣ) : Λ) * algebraMap (Z2 p) Λ (f₀ g) = 0
      rw [h, map_zero, mul_zero]
    obtain ⟨α, hα⟩ := mu_unit F s S Λ hc hs (g := 1)
      ((Units.isUnit _).mul (by rw [f₀_one, map_one]; exact isUnit_one))
    refine ⟨α, ?_⟩
    have e2 : (fun g : GL (Fin N) K => (η (S.π g.det))⁻¹.val •
          E.twist η hη (algebraMap Λ (E.𝔸 Λ) (algebraMap (Z2 p) Λ (f₀ g)))) =
        algebraMap Λ (E.𝔸 Λ) ∘ fun g : GL (Fin N) K => (((η (S.π g.det))⁻¹ : Λˣ) : Λ) * algebraMap (Z2 p) Λ (f₀ g) := by
      funext g
      rw [Function.comp_apply, ArtinSoluble.L.Rep.Shear.twist_const hη, Algebra.smul_def, map_mul]
    rw [e2]
    exact hα

end ArtinAllFieldsProofs.CentralActionTwist
