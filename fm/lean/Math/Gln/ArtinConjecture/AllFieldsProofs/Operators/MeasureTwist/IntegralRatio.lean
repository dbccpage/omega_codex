import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.FiniteOrderCharacter
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.SmoothCharacterShift
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwistedMapValue
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.DeterminantTwistValue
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


variable (N) in
theorem ratio_K (hS : S.IsUniv) (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
    [Algebra (Z2 p) O] [Module.Finite (Z2 p) O] (η : G →* Oˣ) (hη : ∀ g, (η g : O) - 1 ∈ maximalIdeal O)
    (hfin : ∃ n, 0 < n ∧ ∀ g, η g ^ n = 1) (ι : O →+* ℂ_[p]) (hi : Function.Injective ι) (hι : IsPoint ι)
    (hz : ∀ z : Z2 p, ι (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p])) (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (hZ' : (Z' : Subgroup (Z2 p)ˣ) ≤ χ.ker) :
    ∃ r : Pt K × Chars G ℂ_[p] → ℂ_[p], ∀ V : Set (GL (Fin N) K), IsTest .univ V → V ⊆ cpt K N → (∀ z ∈ Z', ∀ x, cen N F z * x ∈ V ↔ x ∈ V) → ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s (triv N) y.1.χ → ∀ α, ∑ᶠ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι (mT F s N S O η hη (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) α) y.2 = r y * ∑ᶠ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι (mE F s N S O η hη (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) α) y.2 := by
  obtain ⟨θ, hθ, hlc, hθ1⟩ := exists_theta O η hη hfin ι hι
  have hlc' : IsLocallyConstant (θ.comp S.π) := hlc.comp_continuous S.π.continuous
  obtain ⟨uT, hT⟩ := val_T F s N S hS O η hη hfin ι hi hι hz θ hθ hlc hθ1 Z' χ hZ'
  obtain ⟨uE, hE⟩ := val_E F s N S hS O η hη hfin ι hi hι hz θ hθ hlc hθ1 Z' χ hZ'
  refine ⟨fun y => uE y / uT y, fun V hV hVc hV' => ?_⟩
  filter_upwards [hT V hV hVc hV', hE V hV hVc hV'] with y h1 h2 hpos α
  obtain ⟨n1, e1⟩ := h1 hpos
  obtain ⟨-, e2⟩ := h2 hpos
  rw [smoothCharacter_shift F s y.1.χ (θ.comp S.π) hlc' (isotypicSum F N Z' χ V)] at e1
  have k := (e1 α).symm.trans (e2 α)
  rw [div_mul_eq_mul_div, eq_div_iff n1, mul_comm, k]

end ArtinAllFieldsProofs.CentralActionTwist
