import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InverseTranspose.HeckeCosetBijection
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FinitePlaceLemmas
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.InverseTransposeHeckeOrbits
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (transposeInv_mul₆ transposeInv_transposeInv₇ transposeInv_scalarBlock transposeInv_inv₄ scalarMatrix_mul_comm₃ dia_inv_mul_wl longestElement_mem_maximalCompact mem_maximalCompact_iff_transposeInv_mem)
open GeneralLinearForms.Proofs₂.ElementarySymmetricInverse (esymmInv esymm0)

theorem main : AdelicAnalysis.St_cmp → AdelicAnalysis.St_bas → ReductionTheory.St_mat → SymmetricFunctions.St_cos → DualSatakeParametersInverse := by
  intro hc _ _ _ k _ _ n u Φ a hS h0
  have C := hc k n
  obtain ⟨h1, h2, h3⟩ := hS
  refine ⟨by rw [Multiset.card_map, h1], fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show Φ (transposeInverse₃ (g * finitePlaceEmbedding u κ)) = Φ (transposeInverse₃ g)
    rw [transposeInv_mul₆, inverseTranspose_localEmbedding C]; exact h2 _ ((mem_maximalCompact_iff_transposeInv_mem C _).1 hκ) _
  · set g' := transposeInverse₃ g * finitePlaceEmbedding u (blockScalarDiagonal n ϖ)⁻¹ with hg'
    have e1 : hecke u (blockScalarDiagonal i ϖ) (Φ ∘ transposeInverse₃) g = hecke u (blockScalarDiagonal (n - i) ϖ) Φ g' := by
      unfold hecke
      refine finsum_mem_eq_of_bijOn (fq ϖ) (heckeCosetMap_bijOn_orbit C ϖ hi) fun q _ => ?_
      show Φ (transposeInverse₃ (g * finitePlaceEmbedding u q.out)) = Φ (g' * finitePlaceEmbedding u (fq ϖ q).out)
      obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO u n) (sg ϖ q.out)
      have : (fq ϖ q).out = sg ϖ q.out * κ := hκ
      rw [this, map_mul, ← mul_assoc, h2 _ κ.2, transposeInv_mul₆, inverseTranspose_localEmbedding C, hg', mul_assoc, ← map_mul]
      unfold sg; rw [inv_mul_cancel_left]
    have e2 : Φ (transposeInverse₃ g) = a.esymm n * Φ g' := by
      have h := h3 ϖ hϖ n le_rfl g'
      have ho : MulAction.orbit (KO u n) ((blockScalarDiagonal n ϖ : GL (Fin n) _) : GL (Fin n) _ ⧸ KO u n) = {((blockScalarDiagonal n ϖ : GL (Fin n) _) : GL (Fin n) _ ⧸ KO u n)} := by
        ext q; constructor
        · rintro ⟨κ, rfl⟩
          show ((κ.1 * blockScalarDiagonal n ϖ : GL (Fin n) _) : GL (Fin n) _ ⧸ KO u n) = _
          rw [QuotientGroup.eq, ← scalarMatrix_mul_comm₃, _root_.mul_inv_rev, mul_inv_cancel_left]
          exact (KO u n).inv_mem κ.2
        · rintro rfl; exact MulAction.mem_orbit_self _
      unfold hecke at h
      rw [ho, finsum_mem_singleton] at h
      obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO u n) (blockScalarDiagonal n ϖ)
      rw [hκ, map_mul, ← mul_assoc, h2 _ κ.2, hg', mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, ← hg', Nat.sub_self, mul_zero,
        pow_zero, one_mul] at h
      exact h
    have k1 := esymmInv a h0 i (h1 ▸ hi)
    have k0 := esymmInv a h0 0 (Nat.zero_le _)
    rw [h1] at k1 k0
    rw [esymm0, one_mul, Nat.sub_zero] at k0
    rw [e1, h3 ϖ hϖ (n - i) (Nat.sub_le _ _) g']
    show _ = _ * _ * Φ (transposeInverse₃ g)
    rw [e2, Nat.sub_sub_self hi, mul_comm (n - i) i, ← k1, ← k0]
    ring

end GeneralLinearForms.Proofs₂.InverseTransposeHeckeOrbits
