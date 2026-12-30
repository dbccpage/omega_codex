import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.FirstStatement
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.BreakCriterion.UnramifiedQuotient
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.WeilDeligneExistence
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.Uniqueness
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
open scoped Pointwise NumberField Classical Topology TensorProduct Matrix
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime]

theorem exists_conj_exteriorPower {n : ℕ} (κ i : ℕ) {H : Subgroup (Γ p)} {U U' : LocalGaloisMatrixFunction p n}
    (hom : ∀ a ∈ H, ∀ b ∈ H, U (a * b) = U a * U b) (X : GL (Fin n) (PadicAlgClosure p)) (e : ∀ g ∈ H, U' g = X * U g * X⁻¹) :
    ∃ Y : GL (Fin (Fintype.card {I : Finset (Fin n) // I.card = i})) (PadicAlgClosure p),
      ∀ g ∈ H, TwistedExteriorPower κ i U' g = Y * TwistedExteriorPower κ i U g * Y⁻¹ := by
  have hl : ArtinGalois.AutomorphyLiftingGlobalData.lam i X.val * ArtinGalois.AutomorphyLiftingGlobalData.lam i (X⁻¹).val = 1 := by
    rw [← ArtinGaloisProofs.BreakOnComponent.lam_mul, Units.mul_inv, ArtinGaloisProofs.BreakOnComponent.lam_one]
  have hl' : ArtinGalois.AutomorphyLiftingGlobalData.lam i (X⁻¹).val * ArtinGalois.AutomorphyLiftingGlobalData.lam i X.val = 1 := by
    rw [← ArtinGaloisProofs.BreakOnComponent.lam_mul, Units.inv_mul, ArtinGaloisProofs.BreakOnComponent.lam_one]
  let Y : GL (Fin (Fintype.card {I : Finset (Fin n) // I.card = i})) (PadicAlgClosure p) := ⟨_, _, hl, hl'⟩
  have hom' : ∀ a ∈ H, ∀ b ∈ H, U' (a * b) = U' a * U' b := by
    intro a ha b hb; rw [e _ (H.mul_mem ha hb), e a ha, e b hb, hom a ha b hb]; group
  refine ⟨Y, fun g hg => ?_⟩
  ext1
  rw [Units.val_mul, Units.val_mul, ArtinGaloisProofs.BreakOnComponent.twistedExteriorPower_val_of_isUnit κ i U' g (ArtinGaloisProofs.BreakOnComponent.isUnit_MW κ i H U' hom' g hg),
    ArtinGaloisProofs.BreakOnComponent.twistedExteriorPower_val_of_isUnit κ i U g (ArtinGaloisProofs.BreakOnComponent.isUnit_MW κ i H U hom g hg)]
  unfold ArtinGaloisProofs.BreakOnComponent.TwistedExteriorPowerMatrix
  rw [e g hg, Units.val_mul, Units.val_mul, ArtinGaloisProofs.BreakOnComponent.lam_mul, ArtinGaloisProofs.BreakOnComponent.lam_mul]
  show _ = ArtinGalois.AutomorphyLiftingGlobalData.lam i X.val * _ * ArtinGalois.AutomorphyLiftingGlobalData.lam i (X⁻¹).val
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem break_iff_of_open_subgroup_conj (hSR : SlopesRes) {b κ : ℕ} (hκ : 0 < κ) {H H' Hc : Subgroup (Γ p)} (le : H' ≤ H)
    (o : IsOpen (H' : Set (Γ p))) {U U' : LocalGaloisMatrixFunction p (2 * b + 1)} (rep : IsContinuousRepOnOpenSubgroup H U) (hc : Hc ≤ H) (crys : IsCrystallineRep Hc U)
    (ht : ∀ γ, HasHodgeTateWeightMultiset Hc U γ (stepWeights b κ)) (X : GL (Fin (2 * b + 1)) (PadicAlgClosure p)) (e : ∀ g ∈ H', U' g = X * U g * X⁻¹)
    (i : ℕ) : Break H U κ i ↔ Break H' U' κ i := by
  unfold Break
  by_cases hi : 0 < i ∧ i < 2 * b + 1
  swap
  · constructor <;> rintro ⟨h1, h2, -⟩ <;> exact absurd ⟨h1, h2⟩ hi
  obtain ⟨hi0, hin⟩ := hi
  have hSU := ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds
  obtain ⟨hcW, -, -, -⟩ := ArtinGalois.AutomorphyLiftingGlobalData.exteriorTwistWeilDeligne_holds p b κ i Hc U hκ hi0 hin crys ht
  have homW := ArtinGaloisProofs.BreakOnComponent.twistedExteriorPower_map_mul κ i H U rep.2.1
  have repW : IsContinuousRepOnOpenSubgroup H (TwistedExteriorPower κ i U) := ⟨rep.1, homW,
    ArtinGaloisProofs.BreakOnComponent.contOn_of_open (fun g => (TwistedExteriorPower κ i U g).val) H Hc hcW.1.1 hc
      (fun a ha b hb => by simp only [homW a ha b hb, Units.val_mul]) hcW.1.2.2⟩
  obtain ⟨r, hr⟩ := ArtinGalois.AutomorphyLiftingGlobalData.potCrystallineHasWeilDeligne_holds p _ H Hc (TwistedExteriorPower κ i U) repW hc hcW
  obtain ⟨s, hs⟩ := (hSU p _ H (TwistedExteriorPower κ i U)).2.1 r 0 hr
  have hsH' : Slopes H' (TwistedExteriorPower κ i U) s := hSR p _ H H' (TwistedExteriorPower κ i U) s le o hs
  obtain ⟨Y, hY⟩ := exists_conj_exteriorPower κ i (fun a ha b hb => rep.2.1 a (le ha) b (le hb)) X e
  have hsW' : Slopes H' (TwistedExteriorPower κ i U') s := (hSU p _ H' (TwistedExteriorPower κ i U)).2.2.2 (TwistedExteriorPower κ i U') Y s hY hsH'
  constructor
  · rintro ⟨-, -, s1, hs1, h0⟩
    have : s1 = s := (hSU p _ H (TwistedExteriorPower κ i U)).2.2.1 s1 s hs1 hs
    exact ⟨hi0, hin, s, hsW', this ▸ h0⟩
  · rintro ⟨-, -, s1, hs1, h0⟩
    have : s1 = s := (hSU p _ H' (TwistedExteriorPower κ i U')).2.2.1 s1 s hs1 hsW'
    exact ⟨hi0, hin, s, hs, this ▸ h0⟩

end ArtinGaloisProofs.B3pre2
