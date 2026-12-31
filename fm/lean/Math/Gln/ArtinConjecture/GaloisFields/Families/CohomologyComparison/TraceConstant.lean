import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.TraceConstant
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.LocalHeckeTrace
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceConstantInCoefficients
open ArtinGalois.Fam ArtinGaloisProofs.HeckeTraceComparison
open DworkFamily.St (Ql)
open LocalCorrespondence (lf)

theorem trace_constant_of_inputs : MuZero → CmpHIn → ArtinGalois.CuspidalCohomologyInputs.GenIn → FormPartLocalFixedVectors → LocTrInE → ComplexTraceProperty := by
  intro hM hC hGen hL hT B D c W0 C hOK hS w hw hp hv ar ε r hIsL θ Φ m hθ hΦ hm
  obtain ⟨h0, κ, hh0, hκ, hκE, hloc⟩ := hT B D c hOK w hw hp hv ar ε r hIsL θ Φ m hθ hΦ hm
  obtain ⟨hh, hlift⟩ := exists_lift (W0 := W0) hw hp hh0
  refine ⟨hh, κ, hκ, hκE, fun n χ φ f hμ hform hev V U hpar hsum hU => ?_⟩
  obtain ⟨hN, hNe⟩ := hOK
  obtain ⟨σ, hσ, hiso⟩ := hpar
  have hsp : ArtinGalois.Aut.Sph φ := hσ.1
  have hmm := hM B D χ hμ
  obtain ⟨πU, hπ, c0, h1⟩ := hC B D c W0 C hNe hN hS n χ f φ hμ hmm hform.2.1 hform.1 hsp hev
  obtain ⟨c1, h2⟩ := hL B D c W0 hNe hN n χ f φ hμ hmm hform hsp hev πU hπ
  obtain ⟨o, ψ, hψ, ι, hin, hsur, hker, hop⟩ := h1 (c0 + c1) (by omega)
  obtain ⟨d, T, hTl, hdim, hst, htr⟩ := h2 (c0 + c1) (by omega) o ψ hψ w hw hp h0 hh0 hh hlift σ hσ
  obtain ⟨hd, hOn⟩ := trOn_of C f ι (UnitPartEigenspace o D.β) hin hsur hker hh (cohomologyEndomorphism D.β (cochainMapOfHom D (ψ hh))) hst (hop hh) (fun x hx => by
    refine ⟨?_, fun t => ⟨0, by rw [pow_zero, Matrix.one_mulVec]; exact hx⟩⟩
    exact ArtinGaloisProofs.HeckeTraceComparison.mem_cycles_of_mem_boundaries C f D.β x hx)
  rw [htr, hloc σ (hGen D.K D.N φ w σ hform.1 hσ) V U hiso hsum hU T hTl] at hOn
  convert hOn using 1
  rw [hd, hdim, Nat.cast_mul]
  ring

end ArtinGaloisProofs.TraceConstantInCoefficients

theorem ArtinGalois.Fam.trace_constant_holds : ArtinGalois.Fam.TracePropertyOfLocalTrace := by
  unfold ArtinGalois.Fam.TracePropertyOfLocalTrace
  exact ArtinGaloisProofs.TraceConstantInCoefficients.trace_constant_of_inputs
