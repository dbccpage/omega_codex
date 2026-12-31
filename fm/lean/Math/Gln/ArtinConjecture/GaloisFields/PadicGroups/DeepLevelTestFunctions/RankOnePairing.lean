import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PairingKirillovForms
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5_dc3
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QS G}
  {m : ℕ} {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)}

theorem ev_smul {x : LocalCorrespondence.LF} {n : ℕ} (c : ℂ) (W : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun g => c * W g) M = c * LocalCorrespondence.ev W M := by
  unfold LocalCorrespondence.ev; split_ifs <;> simp

theorem kirillovForm_const_mul_left (c : ℂ) (W W' : Q.x.G (m + 1) → ℂ) :
    kirD Q.D (fun g => c * W g) W' = c * kirD Q.D W W' := by
  unfold kirD
  simp only [ev_smul, mul_assoc]
  exact unipotentQuotientIntegral_const_mul_eq (Q := Q) c _

theorem bilinearValue_of_rankOne_pairing {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} {lam : ℝ} {Wb₁ Wb₂ : Q.x.G (m + 1) → ℂ}
    (h1 : Wb₁ ∈ σ₁.Wh Q.D.ψ) (h2 : Wb₂ ∈ σ₂.Wh Q.D.ψ⁻¹) (e1 : Wb₁ 1 * Wb₂ 1 = 1)
    (hid : ∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
      Q.haarIntegralModCenter (fun s => Φ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) = (lam : ℂ) * (kirD Q.D Wb₁ u₁ * kirD Q.D Wb₂ u₂)) :
    Q.Bv Φ σ₁ σ₂ (lam : ℂ) := by
  refine ⟨fun g => (lam : ℂ) * Wb₁ g, const_mul_mem_whittakerModel₂ h1 _, Wb₂, h2, fun u₁ hu₁ u₂ hu₂ => ?_, ?_⟩
  · rw [kirillovForm_const_mul_left, hid u₁ hu₁ u₂ hu₂, mul_assoc]
  · simp only [mul_assoc, e1, mul_one]

end ArtinGaloisProofs.a5_dc3
