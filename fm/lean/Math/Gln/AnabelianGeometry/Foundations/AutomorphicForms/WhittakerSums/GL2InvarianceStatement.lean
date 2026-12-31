import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.RelationStatements
import Gln.AnabelianGeometry.Foundations.LocalFields.BallRelation.Composition
import Gln.AnabelianGeometry.Foundations.LocalFields.BallRelation.Translation
import Gln.AnabelianGeometry.Foundations.LocalFields.BallRelation.Part02
import Gln.AnabelianGeometry.Foundations.LocalFields.BallRelation.Inverse
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.BruhatDecomposition
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionDuality.Membership
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.IdeleRepresentative

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def weylStepSmallDefect (d : AD l ka K) : Prop :=
  ∀ (D E : B.HDiv ka K) (η : B.HPlace ka K → K), η ∈ PadicSections.K.RepartitionSpace ka K → η ∈ PadicSections.K.RrA (D + E) →
    0 ≤ E → (∀ V, E V ≤ 1) → E d.x0 = 0 →
    ∃ (x : Ide ka K) (Dx : B.HDiv ka K), IsIdDiv x Dx ∧ 0 ≤ -Dx - D ∧ -Dx - D ≤ E ∧
      η - ideleComponentFamily x ∈ PadicSections.K.RrA D ∧ Rel d swapMatrix₅ D η (Dx - (-Dx - D)) (ideleComponentFamily x⁻¹) ∧
      WhittakerSum d D η = WhittakerSum d (Dx - (-Dx - D)) (ideleComponentFamily x⁻¹)

def weylInvariantWhittakerSum (d : AD l ka K) : Prop :=
  ∀ (D D' : B.HDiv ka K) (ξ ξ' : B.HPlace ka K → K), ξ ∈ PadicSections.K.RepartitionSpace ka K →
    ξ' ∈ PadicSections.K.RepartitionSpace ka K → Rel d swapMatrix₅ D ξ D' ξ' → WhittakerSum d D ξ = WhittakerSum d D' ξ'

theorem wM_mul_self₂ : (swapMatrix₅ : Matrix (Fin 2) (Fin 2) K) * swapMatrix₅ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapMatrix₅, Matrix.mul_apply, Fin.sum_univ_two]

theorem whittakerSumInvariant_of_weylInvariant (d : AD l ka K) (hok : d.IsAdmissibleWhittakerData) (h0 : A0P d) (h1a : WeylRelatesIdeleBalls d)
    (hW : weylInvariantWhittakerSum d) : WhittakerSumInvariant d := by
  intro ga D D' ξ ξ' hdet hξ hξ' hR
  by_cases h10 : ga 1 0 = 0
  · exact h0 ga D D' ξ ξ' hdet h10 hξ hξ' hR
  obtain ⟨b, b', hb, hb10, hb', hb'10, rfl⟩ := bruhat_holds K ga hdet h10
  have hpi : ∀ V, B.IsUnif V (d.pi V : K) := hok.2.2.2.2.2.2.2.2.1
  have hB : FunctionFieldBasicProperties ka K := hok.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hdet' : b'.det = b' 0 0 * b' 1 1 := by rw [Matrix.det_fin_two, hb'10]; ring
  have hα : b' 0 0 ≠ 0 := fun h => hb' (by rw [hdet', h, zero_mul])
  have hδ : b' 1 1 ≠ 0 := fun h => hb' (by rw [hdet', h, mul_zero])
  obtain ⟨Da, hDa⟩ := hB.2.2.2.2.1 (b' 0 0 / b' 1 1) (div_ne_zero hα hδ)
  have r1 := (relDiag_holds l ka K d hpi) (b' 0 0) (b' 1 1) Da hα hδ hDa D ξ
  have r2 := (relTr_holds l ka K d hpi).1 (b' 0 1 / b' 1 1) (D - Da) ((b' 0 0 / b' 1 1) • ξ)
  have r3 := relComp_holds l ka K d _ _ _ _ _ _ _ _ r1 r2
  have hmat : !![1, b' 0 1 / b' 1 1; 0, 1] * !![b' 0 0, 0; 0, b' 1 1] = b' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hb'10, div_mul_cancel₀ _ hδ]
  rw [hmat] at r3
  set ξa := (b' 0 0 / b' 1 1) • ξ + PadicSections.K.PrincipalRepartition ka (b' 0 1 / b' 1 1) with hξa_def
  have hM := mem_holds ka K hB
  have hξa : ξa ∈ PadicSections.K.RepartitionSpace ka K :=
    add_mem (Submodule.smul_mem _ _ hξ) (hM.2.1 _)
  obtain ⟨x, Dx, hx, hMx, hxa⟩ := h1a.2 (D - Da) ξa hξa
  have r4 := relComp_holds l ka K d _ _ _ _ _ _ _ _
    ((relTr_holds l ka K d hpi).2 _ _ _ hxa) (h1a.1 (D - Da) Dx x hx hMx)
  rw [mul_one] at r4
  have r5 := relInv_holds l ka K d swapMatrix₅ swapMatrix₅ 1 _ _ _ _ one_ne_zero (by rw [wM_mul_self₂, one_smul]) r4
  have r6 := relInv_holds l ka K d b' (Matrix.adjugate b') b'.det _ _ _ _ hb'
    (Matrix.adjugate_mul b') r3
  have r7 := relComp_holds l ka K d _ _ _ _ _ _ _ _ (relComp_holds l ka K d _ _ _ _ _ _ _ _ r5 r6) hR
  have hm2 : b * swapMatrix₅ * b' * (Matrix.adjugate b' * swapMatrix₅) = b'.det • b := by
    rw [Matrix.mul_assoc (b * swapMatrix₅) b', ← Matrix.mul_assoc b', Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_assoc, wM_mul_self₂,
      Matrix.mul_one]
  rw [hm2] at r7
  have hxc : ideleComponentFamily x⁻¹ ∈ PadicSections.K.RepartitionSpace ka K := hM.1 _
  have e1 := h0 b' D (D - Da) ξ ξa hb' hb'10 hξ hξa r3
  have e2 := hW (D - Da) _ ξa _ hξa hxc r4
  have e3 := h0 (b'.det • b) _ D' (ideleComponentFamily x⁻¹) ξ' (by
      rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hb') hb)
    (by rw [Matrix.smul_apply, hb10, smul_zero]) hxc hξ' r7
  rw [e1, e2, e3]

end FunctionFieldLFunctionRoots
end G
end PadicSections
