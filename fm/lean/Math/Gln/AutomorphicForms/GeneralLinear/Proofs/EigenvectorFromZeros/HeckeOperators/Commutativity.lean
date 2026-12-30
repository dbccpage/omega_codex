import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.Commutativity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeGeneratorCommutation₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.HeckeDoubleCosetCommutation

theorem main : AdelicBasicFactsHold → ConverseTheoremPreliminaries.LocalCartanDecomposition → DoubleCosetFiniteUnion → HeckeGeneratorCommutesWithAll := by
  intro K hcar hfin k _ _ n v ϖ i t φ hϖ hi hφ
  have hwl := K.wl
  have hw := hwl (v.adicCompletion k) n
  let τ : GL (Fin n) (v.adicCompletion k) →* GL (Fin n) (v.adicCompletion k) :=
    MonoidHom.mk' transposeInverse₃ fun a b => (hw.1 a b).1
  have hτ : ∀ x, τ x = transposeInverse₃ x := fun _ => rfl
  have hK : ∀ x ∈ KO v n, τ x ∈ KO v n := by
    rintro _ ⟨y, rfl⟩
    exact ⟨transposeInverse₃ y, ((hwl _ n).2.2.2.2.2 _ (v.adicCompletionIntegers k).subtype).2 y⟩
  have hc : ∀ z, ∃ a ∈ KO v n, ∃ b ∈ KO v n, τ z = a * z⁻¹ * b := by
    intro z
    obtain ⟨x, hx, x', hx', t, rfl⟩ := hcar k v n z
    refine ⟨τ x * x', (KO v n).mul_mem (hK x hx) hx', x * τ x', (KO v n).mul_mem hx (hK x' hx'), ?_⟩
    rw [map_mul, map_mul, hτ (dg t), invTranspose_diagonal₂]; group
  have hψ : ∀ g, ∀ y, ∀ x ∈ KO v n, (fun y => φ (g * finitePlaceEmbedding v y)) (y * x) = (fun y => φ (g * finitePlaceEmbedding v y)) y := by
    intro g y x hx
    show φ (g * finitePlaceEmbedding v (y * x)) = φ (g * finitePlaceEmbedding v y)
    rw [map_mul, ← mul_assoc, hφ x hx]
  refine ⟨fun x hx g => ?_, ?_⟩
  · have := inv_pure (KO v n) t (fun y => φ (g * finitePlaceEmbedding v y)) (hψ g) x hx
    simp only [hecke]
    simpa only [map_mul, mul_assoc] using this
  · funext g
    have := comm_pure (KO v n) τ (fun x => (hw.1 x x).2.1) hK hc (blockScalarDiagonal i ϖ) t (hfin k v n _)
      (hfin k v n t) (fun y => φ (g * finitePlaceEmbedding v y)) (hψ g)
    simp only [hecke]
    simpa only [map_mul, mul_assoc] using this

end GeneralLinearForms.Proofs₂.HeckeGeneratorCommutation₂
