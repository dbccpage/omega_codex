import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.SolubleRadical
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.SerreHilbertEigenforms
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FourierCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.TraceDualLattice
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.DualLattice
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.HeckeCosets
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.SolubleImageLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.DeligneSerreLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.UpperHalfPlaneAction
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.AutomorphyCocycles
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.WeightRaising
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.CentralCharacterSign
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
set_option linter.style.haveILetI false
namespace SolubleTowers
open H
theorem H.raise' : Raise := raise (raiseC fourierSeriesBasicProperties_holds (hkC fourierSeriesBasicProperties_holds sA hkE) levX (finD fourierSeriesBasicProperties_holds red) (mulC_thm fourierSeriesBasicProperties_holds)
  (thE thP (thA thP) (thK thP) cycS sA sqU fourierSeriesBasicProperties_holds) (in4 fourierSeriesBasicProperties_holds sA (hkC fourierSeriesBasicProperties_holds sA hkE) levX hkE) dS) in1 (in2 hkE levX) (in3 qExp fourierSeriesBasicProperties_holds)
  (out fourierSeriesBasicProperties_holds (finD fourierSeriesBasicProperties_holds red)) infH hkE fourierSeriesBasicProperties_holds
theorem serreSoluble : SerreSoluble := serre M.automorphicTransferInputs_holds towers (liftG soluble_image_lifting) (oddC M.I) H.raise'
theorem ex_red (p : ℕ) [hp : Fact p.Prime] : Nonempty (ComplexAlgebraicIntegers →+* AlgebraicClosure (ZMod p)) := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := ComplexAlgebraicIntegers) (Ideal.span {(p : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (algebraMap ℤ ComplexAlgebraicIntegers).injective_int]; exact bot_le)
  letI := Ideal.Quotient.field Q
  have h0 : ((p : ℕ) : ComplexAlgebraicIntegers ⧸ Q) = 0 := by
    have : ((p : ℤ) : ℤ) ∈ Q.comap (algebraMap ℤ ComplexAlgebraicIntegers) := e ▸ Ideal.mem_span_singleton_self _
    have h : ((p : ℕ) : ComplexAlgebraicIntegers) ∈ Q := by simpa using Ideal.mem_comap.1 this
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 h
  haveI : CharP (ComplexAlgebraicIntegers ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).2 h0
  letI : Algebra (ZMod p) (ComplexAlgebraicIntegers ⧸ Q) := ZMod.algebra _ p
  haveI : Algebra.IsIntegral ℤ (ComplexAlgebraicIntegers ⧸ Q) := .of_surjective (Ideal.Quotient.mkₐ ℤ Q) Ideal.Quotient.mk_surjective
  haveI : Algebra.IsIntegral (ZMod p) (ComplexAlgebraicIntegers ⧸ Q) := .tower_top ℤ
  exact ⟨(IsAlgClosed.lift : (ComplexAlgebraicIntegers ⧸ Q) →ₐ[ZMod p] AlgebraicClosure (ZMod p)).toRingHom.comp (Ideal.Quotient.mk Q)⟩
theorem serreSoluble_holds : SolubleSerreModularity.SerreSoluble := fun F _ _ _ p _ r ho hi hs hc => by
  obtain ⟨θ⟩ := ex_red p
  obtain ⟨f, w, a, b, c, d⟩ := serreSoluble F p _ θ r ho hi hs fun φ c h => hc c φ fun z => h.eq z
  refine ⟨w, f, θ, b, a, fun τ => ?_, d.mono fun v ⟨α, β, x, y, s, e₁, e₂, H⟩ => ⟨α, β, x, y, s, ?_, e₂, fun σ ⟨P, h₁, h₂, h₃⟩ => H P σ h₁ h₂ h₃⟩⟩
  · rw [show -(((w : ℂ) - 1) / 2) = (1 - w) / 2 by ring]; exact c τ
  · rw [e₁]
end SolubleTowers
