import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.DualInvariants
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.InvariantsGrowth
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.SmithNormalFormCount
set_option autoImplicit false

open ArtinSoluble.P PadicHodge Module

namespace ArtinGaloisProofs.IntegralLimitGrowth
open ArtinGalois.TateEulerIntegralRep
noncomputable section

theorem exp_le {p : ℕ} (hp : 2 ≤ p) {a b C : ℕ} (h : ∀ k, p ^ (k * a) ≤ C * p ^ (k * b)) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have h1 := h C
  have h2 : C < p ^ C := Nat.lt_pow_self (by omega)
  have h3 : p ^ (C * b) * p ^ C ≤ p ^ (C * a) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h4 : 0 < p ^ (C * b) := by positivity
  nlinarith

theorem pow_split (p k I m d0 d1 : ℕ) :
    p ^ (k * (I * m + d0 + d1)) = p ^ (k * d0) * p ^ (k * d1) * ((p ^ k) ^ m) ^ I := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

variable (p : ℕ) [Fact p.Prime]

theorem integralRepEulerFormula_of_h1_card_bounds (hL : LevEq p) (hD : DualInv p) (h0g : H0Grow p) (hlo : H1CardLowerBound p) (hup : H1CardUpperBound p) :
    ArtinGalois.TateEulerLimit.IntegralRepEulerFormula p := by
  intro hF H m R hH h1R hmul hcont
  have hI : IntRep p H R := ⟨hH, h1R, hmul, hcont⟩
  obtain ⟨hID, hdeq⟩ := hD H m R hI
  obtain ⟨C0, hC0⟩ := h0g H m R hI
  obtain ⟨C1, hC1⟩ := h0g H m (tateDualMatrix p R) hID
  rw [← hdeq] at hC1
  have hlev := hL hF H m R hI
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set d0 := finrank ℚ_[p] (ArtinGalois.TateEulerLimit.galoisInvariantsSpan H (ArtinGalois.TateEulerLimit.integralMatrixRep p R))
  set d0' := finrank ℚ_[p] (ArtinGalois.TateEulerLimit.galoisInvariantsSpan H (ArtinGalois.TateEulerLimit.twistedDualRepOverField (ArtinGalois.TateEulerLimit.cyclotomicCharPadic₂ p) (ArtinGalois.TateEulerLimit.integralMatrixRep p R)))
  set e := H.index * m + d0 + d0' with he
  have hupb : ∀ k, h1 p k H R ≤ (C0 * C1) * p ^ (k * e) := by
    intro k
    rw [hlev k, he, pow_split]
    have a := (hC0 k).1
    have b := (hC1 k).1
    calc h0 p k H R * h0 p k H (tateDualMatrix p R) * ((p ^ k) ^ m) ^ H.index
        ≤ (C0 * p ^ (k * d0)) * (C1 * p ^ (k * d0')) * ((p ^ k) ^ m) ^ H.index :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)
      _ = C0 * C1 * (p ^ (k * d0) * p ^ (k * d0') * ((p ^ k) ^ m) ^ H.index) := by ring
  have hlowb : ∀ k, p ^ (k * e) ≤ (C0 * C1) * h1 p k H R := by
    intro k
    rw [hlev k, he, pow_split]
    have a := (hC0 k).2
    have b := (hC1 k).2
    calc p ^ (k * d0) * p ^ (k * d0') * ((p ^ k) ^ m) ^ H.index
        ≤ (C0 * h0 p k H R) * (C1 * h0 p k H (tateDualMatrix p R)) * ((p ^ k) ^ m) ^ H.index :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)
      _ = C0 * C1 * (h0 p k H R * h0 p k H (tateDualMatrix p R) * ((p ^ k) ^ m) ^ H.index) := by ring
  have hfd : FiniteDimensional ℚ_[p] (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)) := by
    by_contra hnf
    let b := Module.Basis.ofVectorSpace ℚ_[p] (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R))
    have hinf : Infinite (Module.Basis.ofVectorSpaceIndex ℚ_[p] (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R))) := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      exact hnf (Module.Finite.of_basis b)
    let f : Fin (e + 1) → Module.Basis.ofVectorSpaceIndex ℚ_[p] (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R)) :=
      fun i => Infinite.natEmbedding _ i
    have hf : Function.Injective f := fun i j hij => Fin.ext ((Infinite.natEmbedding _).injective hij)
    obtain ⟨C2, hC2⟩ := hlo hF H m R hI (e + 1) (b ∘ f) (b.linearIndependent.comp f hf)
    have := exp_le hp2 (C := C2 * (C0 * C1)) (a := e + 1) (b := e) fun k =>
      (hC2 k).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hupb k))
    omega
  refine ⟨hfd, ?_⟩
  obtain ⟨C2, hC2⟩ := hlo hF H m R hI _ (Module.finBasis ℚ_[p] _) (Module.finBasis ℚ_[p] _).linearIndependent
  obtain ⟨C3, hC3⟩ := hup hF H m R hI hfd
  apply le_antisymm
  · exact exp_le hp2 (C := C2 * (C0 * C1)) fun k =>
      (hC2 k).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hupb k))
  · exact exp_le hp2 (C := C0 * C1 * C3) fun k =>
      (hlowb k).trans ((Nat.mul_le_mul_left (C0 * C1) (hC3 k)).trans_eq (by ring))

end

theorem integralLimitOfH1Bounds_aux : IntegralLimitOfH1Bounds := fun hlo hup q _ =>
  integralRepEulerFormula_of_h1_card_bounds q levEq_holds dualInv_holds (h0Grow_of linCount_holds) (hlo q) (hup q)

end ArtinGaloisProofs.IntegralLimitGrowth

theorem ArtinGalois.TateEulerIntegralRep.integralLimitOfH1Bounds_holds : ArtinGalois.TateEulerIntegralRep.IntegralLimitOfH1Bounds := ArtinGaloisProofs.IntegralLimitGrowth.integralLimitOfH1Bounds_aux
