import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.GL2InvarianceStatement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem neg_ideleDiv_sub_le_of_mem_RrA (d : AD l ka K) (hpi : ∀ V, B.IsUnif V (d.pi V : K)) {D E Dx : B.HDiv ka K}
    {η : B.HPlace ka K → K} {x : Ide ka K} (hx : IsIdDiv x Dx) (hxη : η - ideleComponentFamily x ∈ PadicSections.K.RrA D)
    (hηE : η ∈ PadicSections.K.RrA (D + E)) (hE0 : 0 ≤ E) : -Dx - D ≤ E := by
  have hDE : D ≤ D + E := le_add_of_nonneg_right hE0
  have hx' : ideleComponentFamily x ∈ PadicSections.K.RrA (D + E) := by
    have := (PadicSections.K.RrA (D + E)).sub_mem hηE (repartitionSpace_mono hDE hxη)
    rwa [sub_sub_cancel] at this
  intro V
  have h1 := hx' V _ (hpi V)
  have h2 := hx V _ (hpi V)
  have hπ0 : 0 < V.1.valuation (d.pi V : K) := zero_lt_iff.2 (B.Voc_unif_ne_zero V (hpi V))
  change V.1.valuation ((x : B.HPlace ka K → Kˣ) V : K) ≤ _ at h1
  rw [h2, zpow_le_zpow_iff_right_of_lt_one₀ hπ0 (hpi V).1] at h1
  simp only [Finsupp.coe_sub, Finsupp.coe_neg, Finsupp.coe_add, Pi.sub_apply, Pi.neg_apply,
    Pi.add_apply] at h1 ⊢
  omega

theorem weyl_step_of_small_defect (d : AD l ka K) (hok : d.IsAdmissibleWhittakerData) (h0 : A0P d) (h1a : WeylRelatesIdeleBalls d) (h1b : WeylInvariantOnSquarefreeBalls d) :
    weylStepSmallDefect d := by
  intro D E η hη hηE hE0 hE1 hEx0
  have hpi : ∀ V, B.IsUnif V (d.pi V : K) := hok.2.2.2.2.2.2.2.2.1
  have hB : FunctionFieldBasicProperties ka K := hok.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨x, Dx, hx, hM, hxη⟩ := h1a.2 D η hη
  have hME := neg_ideleDiv_sub_le_of_mem_RrA d hpi hx hxη hηE hE0
  have r0 := (relTr_holds l ka K d hpi).2 D η (ideleComponentFamily x) hxη
  have r := relComp_holds l ka K d _ _ _ _ _ _ _ _ r0 (h1a.1 D Dx x hx hM)
  rw [Matrix.mul_one] at r
  refine ⟨x, Dx, hx, hM, hME, hxη, r, ?_⟩
  have e0 := h0 1 D D η (ideleComponentFamily x) (by rw [Matrix.det_one]; exact one_ne_zero) (by simp) hη
    ((mem_holds ka K hB).1 x) r0
  have hsq : ∀ V, (-Dx - D) V ≤ 1 := fun V => (hME V).trans (hE1 V)
  have hx0 : (-Dx - D) d.x0 = 0 := by
    have a1 := hME d.x0
    have a2 := hM d.x0
    rw [hEx0] at a1
    simp only [Finsupp.coe_zero, Pi.zero_apply] at a2
    exact le_antisymm a1 a2
  rw [e0, h1b D Dx x hx hM hsq hx0]

end FunctionFieldLFunctionRoots
end G
end PadicSections
