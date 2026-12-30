import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.FunctionalsAgree
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments

theorem gen_rep {n : ℕ} (m : ℕ) :
    ((fun g : GG n => (g.val.val ^ m).trace) = fun g => evM (gm g) (MvPolynomial.X (m : ℤ))) ∧
    ((fun g : GG n => star (g.val.val ^ m).trace) = fun g => evM (gm g) (MvPolynomial.X (-(m : ℤ)))) := by
  constructor
  · ext g; simp [evM, tracePower, hm, gm]
  · ext g
    simp only [evM, MvPolynomial.aeval_X, tracePower, hm, gm]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [Matrix.trace_one]
    · rw [if_neg (by omega), show (-(-(m : ℤ))).toNat = m by omega, ← star_pow,
        show star (g.val.val ^ m) = Matrix.conjTranspose (g.val.val ^ m) from rfl, Matrix.trace_conjTranspose]

theorem exists_tracePolynomial_eq_of_mem {n : ℕ} (F : GG n → ℂ) (hF : F ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n True) : ∃ Q : TracePolynomial, F = fun g => evM (gm g) Q := by
  induction hF using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨m, hm | hm⟩ := hf
    · exact ⟨_, hm.trans (gen_rep m).1⟩
    · exact ⟨_, hm.trans (gen_rep m).2⟩
  | algebraMap c => exact ⟨MvPolynomial.C c, by ext g; simp [evM]⟩
  | add f g _ _ hf hg =>
    obtain ⟨P, rfl⟩ := hf; obtain ⟨Q, rfl⟩ := hg
    exact ⟨P + Q, by ext g; simp⟩
  | mul f g _ _ hf hg =>
    obtain ⟨P, rfl⟩ := hf; obtain ⟨Q, rfl⟩ := hg
    exact ⟨P * Q, by ext g; simp⟩
end ArtinGaloisProofs.SpecialUnitaryWeylMoments

theorem ArtinGalois.BaseChangeLemmaOfInputs.eWeylSU_holds : ArtinGalois.BaseChangeLemmaOfInputs.EWeylSU := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.EWeylSU ArtinGalois.BaseChangeLemmaOfInputs.WeylSU
  intro n sp hsp μ hμ hinv F hF
  obtain rfl : sp = True := eq_true hsp
  obtain ⟨Q, rfl⟩ := ArtinGaloisProofs.SpecialUnitaryWeylMoments.exists_tracePolynomial_eq_of_mem F hF
  have := ArtinGaloisProofs.SpecialUnitaryWeylMoments.groupIntegralFunctional_eq_constantTermFunctional μ Q
  unfold ArtinGaloisProofs.SpecialUnitaryWeylMoments.GroupIntegralFunctional ArtinGaloisProofs.SpecialUnitaryWeylMoments.ConstantTermFunctional at this
  rw [this, ← ArtinGaloisProofs.SpecialUnitaryWeylMoments.torusMean_bridge Q]
