import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.OrdinaryPath.UnbrokenRepresentations
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.ComponentExists
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.ComponentConnects
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.ConnectsMonotone
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResiduallyTrivialTowers
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem odd_p (C : Const p) : Odd p := (Fact.out : p.Prime).odd_of_ne_two C.B.odd

theorem one_le_n (C : Const p) : 1 ≤ 2 * C.b := by have := C.two_le; omega

theorem gap_h (C : Const p) : ∀ i j : Fin (2 * C.b + 1), j.val = i.val + 1 → C.h j + 2 ≤ C.h i := by
  intro i j hij
  have hk : 2 * (p ^ 2 - 1) ≤ C.κ := Nat.le_of_dvd C.κ_pos C.dvd_κ
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp2 : 4 ≤ p ^ 2 := by nlinarith
  have hκ : 2 ≤ C.κ := by omega
  unfold Const.h
  rw [hij]
  push_cast
  nlinarith

theorem k0_le_iff (C : Const p) (K : PField p) : ThetaMeasures.CrystallinePath.K0 p ≤ K ↔ UnramifiedQuadraticBase C ≤ K := by
  rw [show ThetaMeasures.CrystallinePath.K0 p = UnramifiedQuadraticBase C from
    (rfl : ThetaMeasures.CrystallinePath.K0 p = ArtinAllFieldsProofs.CrystallinePath.K0 p).trans (ArtinAllFieldsProofs.CrystallinePath.k0_eq (p := p) C)]

theorem unbroken_conj_over_larger_field {C : Const p} {w : ℕ} {Ka L E : PField p} [FiniteDimensional ℚ_[p] L]
    {a : Fin (2 * C.b + 1) → PadicAlgCl p} {V : PadicHodge.LRep p (2 * C.b + 1)}
    (hV : ThetaMeasures.CrystallinePath.IsCompanionCrystallineRep Ka E C.h w a V) (hE : ThetaMeasures.CrystallinePath.IsTotallyRamifiedCoefficientField₂ E) (ha : ThetaMeasures.CrystallinePath.IsDistinguishedParameter E a)
    (le : Ka ≤ L) (hK : UnramifiedQuadraticBase C ≤ L) (X : GL (Fin (2 * C.b + 1)) (PadicAlgCl p))
    (hc : IsCrys L (hodge C w) (fun g => X⁻¹ * V g * X)) :
    Unbroken C w L (fun g => X⁻¹ * V g * X) := by
  have hle : L.fixingSubgroup ≤ Ka.fixingSubgroup := IntermediateField.fixingSubgroup_antitone le
  obtain ⟨-, -, ⟨A₀, hA₀E, hA₀, hFm⟩, -⟩ := hV
  have hU := ThetaMeasures.CrystallinePath.unbrokenOfPoly (p := p) (2 * C.b) C.h w (one_le_n C) (gap_h C) L E a V A₀ inferInstance
    ((k0_le_iff C L).2 hK) hE ha hA₀E hA₀ (fun f hf => frobeniusMatrix_restrict₂ hle (hFm f (residueDegreeDvd_of_le hle hf)))
  obtain ⟨f, A, hRD, hF, hs⟩ := hU
  exact ⟨hK (root_mem C), hc, f, A, hRD, frobeniusMatrix_conj₂ X hF, hs⟩

end ArtinAllFieldsProofs.ResiduallyTrivialTowers
