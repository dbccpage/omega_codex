import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.SmoothingProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.DoubleCosets
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.ElementarySymmetricInverse

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.InverseTransposeHeckeOrbits
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (transposeInv_mul₆ transposeInv_transposeInv₇ transposeInv_scalarBlock transposeInv_inv₄ scalarMatrix_mul_comm₃ dia_inv_mul_wl longestElement_mem_maximalCompact mem_maximalCompact_iff_transposeInv_mem)

theorem map_inverseTranspose {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S) (g : GL (Fin n) R) :
    GeneralLinearGroup.map f (transposeInverse₃ g) = transposeInverse₃ (GeneralLinearGroup.map f g) := Units.ext (by ext a b; rfl)

theorem inverseTranspose_one₆ {R : Type} [CommRing R] {n : ℕ} : transposeInverse₃ (1 : GL (Fin n) R) = 1 := Units.ext (by simp [transposeInverse₃])

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem inverseTranspose_localEmbedding (hc : AdelicGLComponentProperties k n) (u : Pl k) (y : GL (Fin n) (u.adicCompletion k)) : transposeInverse₃ (finitePlaceEmbedding u y : G k n) = finitePlaceEmbedding u (transposeInverse₃ y) := by
  refine hc.ext _ _ ?_ fun w => ?_
  · show GeneralLinearGroup.map pinf (transposeInverse₃ _) = _
    rw [map_inverseTranspose]
    show transposeInverse₃ (glInfiniteComponent (finitePlaceEmbedding u y)) = _
    rw [(hc.jF u _).1, (hc.jF u _).1, inverseTranspose_one₆]
  · show GeneralLinearGroup.map (pv w) (transposeInverse₃ _) = _
    rw [map_inverseTranspose]
    show transposeInverse₃ (gv w (finitePlaceEmbedding u y)) = _
    by_cases hw : w = u
    · subst hw; rw [(hc.jF w _).2.1, (hc.jF w _).2.1]
    · rw [(hc.jF u _).2.2 w hw, (hc.jF u _).2.2 w hw, inverseTranspose_one₆]

variable {u : Pl k}

def sg (ϖ : (u.adicCompletion k)ˣ) (h : GL (Fin n) (u.adicCompletion k)) : GL (Fin n) (u.adicCompletion k) := blockScalarDiagonal n ϖ * transposeInverse₃ h
def fq (ϖ : (u.adicCompletion k)ˣ) (q : GL (Fin n) (u.adicCompletion k) ⧸ KO u n) : GL (Fin n) (u.adicCompletion k) ⧸ KO u n := (sg ϖ q.out : GL (Fin n) _)

theorem sg_inv_mul_sg_eq_inverseTranspose (ϖ : (u.adicCompletion k)ˣ) (h h' : GL (Fin n) (u.adicCompletion k)) : (sg ϖ h)⁻¹ * sg ϖ h' = transposeInverse₃ (h⁻¹ * h') := by
  unfold sg; rw [transposeInv_mul₆, transposeInv_inv₄]; group

theorem heckeCosetMap_mk (C : AdelicGLComponentProperties k n) (ϖ : (u.adicCompletion k)ˣ) (h : GL (Fin n) (u.adicCompletion k)) :
    fq ϖ (h : GL (Fin n) _ ⧸ KO u n) = (sg ϖ h : GL (Fin n) _) := by
  unfold fq
  rw [QuotientGroup.eq, sg_inv_mul_sg_eq_inverseTranspose, ← mem_maximalCompact_iff_transposeInv_mem C]
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO u n) h
  rw [hκ, _root_.mul_inv_rev, inv_mul_cancel_right]
  exact (KO u n).inv_mem κ.2

theorem fq_injective (C : AdelicGLComponentProperties k n) (ϖ : (u.adicCompletion k)ˣ) : Function.Injective (fq (n := n) ϖ) := by
  intro q q' h
  induction q using QuotientGroup.induction_on with | H x => ?_
  induction q' using QuotientGroup.induction_on with | H x' => ?_
  rw [heckeCosetMap_mk C, heckeCosetMap_mk C, QuotientGroup.eq, sg_inv_mul_sg_eq_inverseTranspose, ← mem_maximalCompact_iff_transposeInv_mem C] at h
  exact QuotientGroup.eq.2 h

theorem fq_mul_dia_coset (C : AdelicGLComponentProperties k n) (ϖ : (u.adicCompletion k)ˣ) {i : ℕ} (hi : i ≤ n) (κ : GL (Fin n) (u.adicCompletion k)) :
    fq ϖ ((κ * blockScalarDiagonal i ϖ : GL (Fin n) _) : GL (Fin n) _ ⧸ KO u n) = ((transposeInverse₃ κ * wl n * blockScalarDiagonal (n - i) ϖ : GL (Fin n) _) : GL (Fin n) _ ⧸ KO u n) := by
  rw [heckeCosetMap_mk C, QuotientGroup.eq]
  have h1 : sg ϖ (κ * blockScalarDiagonal i ϖ) = transposeInverse₃ κ * wl n * blockScalarDiagonal (n - i) ϖ * (wl n)⁻¹ := by
    unfold sg
    rw [transposeInv_mul₆, transposeInv_scalarBlock]
    have := dia_inv_mul_wl (R := u.adicCompletion k) hi ϖ
    have e : (blockScalarDiagonal i ϖ : GL (Fin n) (u.adicCompletion k))⁻¹ = wl n * ((blockScalarDiagonal n ϖ)⁻¹ * blockScalarDiagonal (n - i) ϖ) * (wl n)⁻¹ := by rw [← this]; group
    rw [e, ← mul_assoc, scalarMatrix_mul_comm₃, mul_assoc (transposeInverse₃ κ), ← mul_assoc (blockScalarDiagonal n ϖ), ← mul_assoc (blockScalarDiagonal n ϖ), scalarMatrix_mul_comm₃ ϖ (wl n)]
    group
  rw [h1]
  have : (transposeInverse₃ κ * wl n * blockScalarDiagonal (n - i) ϖ * (wl n)⁻¹)⁻¹ * (transposeInverse₃ κ * wl n * blockScalarDiagonal (n - i) ϖ) = wl n := by group
  rw [this]; exact longestElement_mem_maximalCompact C

theorem heckeCosetMap_bijOn_orbit (C : AdelicGLComponentProperties k n) (ϖ : (u.adicCompletion k)ˣ) {i : ℕ} (hi : i ≤ n) :
    Set.BijOn (fq ϖ) (MulAction.orbit (KO u n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : GL (Fin n) _ ⧸ KO u n))
      (MulAction.orbit (KO u n) ((blockScalarDiagonal (n - i) ϖ : GL (Fin n) _) : GL (Fin n) _ ⧸ KO u n)) := by
  refine ⟨?_, (fq_injective C ϖ).injOn, ?_⟩
  · rintro _ ⟨κ, rfl⟩
    have : κ • ((blockScalarDiagonal i ϖ : GL (Fin n) _) : GL (Fin n) _ ⧸ KO u n) = ((κ.1 * blockScalarDiagonal i ϖ : GL (Fin n) _) : GL (Fin n) _ ⧸ KO u n) := rfl
    show fq ϖ (κ • _) ∈ _
    rw [this, fq_mul_dia_coset C ϖ hi]
    exact ⟨⟨transposeInverse₃ κ.1 * wl n, (KO u n).mul_mem ((mem_maximalCompact_iff_transposeInv_mem C _).1 κ.2) (longestElement_mem_maximalCompact C)⟩, rfl⟩
  · rintro _ ⟨κ, rfl⟩
    refine ⟨((transposeInverse₃ (κ.1 * (wl n)⁻¹) * blockScalarDiagonal i ϖ : GL (Fin n) _) : GL (Fin n) _ ⧸ KO u n),
      ⟨⟨transposeInverse₃ (κ.1 * (wl n)⁻¹), (mem_maximalCompact_iff_transposeInv_mem C _).1 ((KO u n).mul_mem κ.2 ((KO u n).inv_mem (longestElement_mem_maximalCompact C)))⟩, rfl⟩, ?_⟩
    rw [fq_mul_dia_coset C ϖ hi, transposeInv_transposeInv₇, inv_mul_cancel_right]
    rfl

end GeneralLinearForms.Proofs₂.InverseTransposeHeckeOrbits
