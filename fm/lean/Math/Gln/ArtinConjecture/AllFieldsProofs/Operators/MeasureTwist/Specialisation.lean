import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.Operators.TwistSpecialisation.ChangeOfSite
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
variable {Gu : Type} [CommGroup Gu] [TopologicalSpace Gu] [IsFiniteZpModule p Gu] {Eu : Edge p Gu} (Su : Site K Eu) (Λu : Type) [CommRing Λu]
  [IsLocalRing Λu] [IsNoetherianRing Λu] [IsAdicComplete (maximalIdeal Λu) Λu] [PComplete p Λu] [Algebra (Z2 p) Λu]

variable (N) in
theorem of_spec {φ : Gu →ₜ* G} (hφ : Eu.IsHom E φ) (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (Su.π z) = S.π z)
    (j : Λu →+* Λ) [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ Λu z) = algebraMap _ Λ z)
    (ηu : Gu →* Λuˣ) (hηu : ∀ g, (ηu g : Λu) - 1 ∈ maximalIdeal Λu) (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)
    (e : ∀ g, (η (φ g) : Λ) = j (ηu g)) (v : Set (Z2 p)ˣ → Eu.𝔸 Λu) (hv : IsUnitDist v)
    (h : ∀ U : Set (GL (Fin N) K), IsTest .univ U → (∀ g ∈ U, ‖(g.det : K)‖ = 1) → ∀ α,
      Eu.twist ηu hηu (mu F s Su Λu (fun y => if y ∈ U then (1 : Eu.𝔸 Λu) else 0) α) =
        adic (Eu.𝕀 Λu) v fun z => mu F s Su Λu (fun g => (ηu (Su.π (cen N F z * g).det))⁻¹.val •
          Eu.twist ηu hηu (if cen N F z * g ∈ U then (1 : Eu.𝔸 Λu) else 0)) α) :
    IsUnitDist (fun U => Edge.map hφ j (v U)) ∧ ∀ U : Set (GL (Fin N) K), IsTest .univ U → (∀ g ∈ U, ‖(g.det : K)‖ = 1) → ∀ α,
      E.twist η hη (mu F s S Λ (fun y => if y ∈ U then (1 : E.𝔸 Λ) else 0) α) =
        adic (E.𝕀 Λ) (fun U => Edge.map hφ j (v U)) fun z => mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val •
          E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0)) α := by
  have hle := ArtinAllFieldsProofs.AdicIntegralMap.map_I_le Λ Λu hφ j
  refine ⟨hv.map (Edge.map hφ j), fun U t hU α => ?_⟩
  have hU' : ∀ g ∈ U, φ (Su.π g.det) = S.π g.det := fun g hg => hS _ (hU g hg)
  have L : Edge.map hφ j (mu F s Su Λu (fun y => if y ∈ U then (1 : Eu.𝔸 Λu) else 0) α) =
      mu F s S Λ (fun y => if y ∈ U then (1 : E.𝔸 Λ) else 0) α := by
    unfold mu
    rw [adic_ite ((isMeas F s N Su Λu).dist α) t, adic_ite ((isMeas F s N S Λ).dist α) t, map_mul, map_one,
      meas_map F s Su Λu S hφ j hS hj hU' α]
  have H := h U t hU α
  simp only [ArtinAllFieldsProofs.AdicIntegralMap.fn_eq] at H ⊢
  rw [← L, ArtinSoluble.L.Rep.Shear.twist_map hφ j hηu hη e, H,
    ArtinAllFieldsProofs.AdicIntegralMap.map_adic _ hle hv.dist (ArtinAllFieldsProofs.AdicIntegralMap.isCont_Fz F s Λu Su ηu hηu t α)]
  congr 1
  funext z
  rw [ArtinAllFieldsProofs.AdicIntegralMap.map_mu F s S Λ Su Λu hφ hS j hj (ArtinAllFieldsProofs.AdicIntegralMap.isCont_fz F Λu Su ηu hηu t z)
    (ArtinAllFieldsProofs.AdicIntegralMap.fz_supp F S Su Λu hS ηu hU z) α]
  congr 1
  funext g
  exact ArtinAllFieldsProofs.AdicIntegralMap.map_fz F S Λ Su Λu hφ hS j ηu η e hU z g

end ArtinAllFieldsProofs.CentralActionTwist
