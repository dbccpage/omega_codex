import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.NumberFields.ClosureTransport.Transport
import Gln.AnabelianGeometry.Foundations.Statements.CanonicalModel.OpenStabilizerQuotients
noncomputable section
open Classical
namespace PadicSections.G.RationalClosureTransport

theorem tf (Ω : Type) [Field Ω] [Algebra ℚ Ω] : Module.IsTorsionFree ℚ Ω :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun h => (map_eq_zero_iff _ (algebraMap ℚ Ω).injective).mp h) id

theorem alg_eq {K : Type} [Field K] (a b : Algebra ℚ K) : a = b :=
  Algebra.algebra_ext a b fun r =>
    congrArg (fun f : ℚ →+* K => f r) (RingHom.ext_rat (@algebraMap ℚ K _ _ a) (@algebraMap ℚ K _ _ b))

theorem hA : Algebra.IsAlgebraic ℚ (PadicSections.G.HE.Cl ℚ) := by
  have h := AlgebraicClosure.isAlgebraic ℚ
  convert h
  all_goals first | exact alg_eq _ _ | rfl

theorem hQ : haveI := tf PadicSections.G.ShimuraCanonicalModel.Qb; IsAlgClosure ℚ PadicSections.G.ShimuraCanonicalModel.Qb := by
  have h := algebraicClosure.isAlgClosure (F := ℚ) (E := ℂ)
  convert h
  all_goals first | exact alg_eq _ _ | rfl

theorem main : PadicSections.G.ShimuraCanonicalModel.AlgebraicClosureTransfer₂ := fun l h => by
  have := tf PadicSections.G.ShimuraCanonicalModel.Qb
  have := tf (PadicSections.G.HE.Cl ℚ)
  have : IsAlgClosure ℚ (PadicSections.G.HE.Cl ℚ) := ⟨inferInstance, hA⟩
  have := hQ
  exact tr (IsAlgClosure.equiv ℚ PadicSections.G.ShimuraCanonicalModel.Qb (PadicSections.G.HE.Cl ℚ)) l h

end PadicSections.G.RationalClosureTransport
