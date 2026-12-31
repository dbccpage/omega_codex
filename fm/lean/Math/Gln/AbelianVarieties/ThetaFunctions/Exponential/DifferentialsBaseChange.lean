import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Differentials
import Gln.AbelianVarieties.ThetaFunctions.ComplexPoints.ChartDefs
import Gln.AbelianVarieties.ThetaFunctions.Reduction.ValuativeLift
import Gln.AbelianVarieties.ThetaFunctions.ComplexPoints.EtaleChart
import Gln.AbelianVarieties.ThetaFunctions.ComplexPoints.SpanningSet

namespace ThetaGeometricPoints.ExponentialDifferentials

open Five Filter Topology
section
open Polynomial ComplexPointConvergence
variable {F S : Type} [Field F] [CommRing S] [Algebra F S] [Algebra F ℂ] {n : ℕ}
  [Algebra (MvPolynomial (Fin n) F) S] [IsScalarTower F (MvPolynomial (Fin n) F) S]

end

section
open LocalLogarithm Metric

end

section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

open TensorProduct Algebra.TensorProduct in
theorem comb_tensor [Algebra F S] {Ω : Type} [Field Ω] [Algebra F Ω] (o : S →ₐ[F] F)
    (h : ∀ a, Comb o.toRingHom (algebraMap F S) t a 0 0) (a : S ⊗[F] Ω) :
    Comb (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom
      (includeRight (R := F) (A := S)).toRingHom (fun l => t l ⊗ₜ 1) a 0 0 := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  | add a b ha hb => simpa using ha.add hb
  | tmul r q =>
    obtain ⟨c, hc⟩ := h r
    have := Comb.mul (a := r ⊗ₜ[F] (1 : Ω)) (x := 0) (d := 0) (t := fun l => t l ⊗ₜ 1)
      (o := (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom)
      ⟨fun l => algebraMap F Ω (c l), fun e M _ _ D hD => by
        simpa using hc (e.comp (algebraMap F Ω)) M
          (D.comp (includeLeft (R := F) (S := F) (B := Ω)).toAddMonoidHom)
          ⟨fun a b => by simpa using hD.mul (a ⊗ₜ 1) (b ⊗ₜ 1), fun r => by
            simpa [Algebra.algebraMap_eq_smul_one, smul_tmul] using hD.const (algebraMap F Ω r)⟩⟩
      (Comb.const (i := (includeRight (R := F) (A := S)).toRingHom) q)
    simpa using this

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

end

end ThetaGeometricPoints.ExponentialDifferentials
