import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.InjectiveOperator
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.SmallRoots
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
open Cv
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
theorem main (p : WhittakerTranslatePremises) : FiniteSpacesSmallRoots := by
  intro ka K Om _ _ _ _ F k ok _ _ x hx h0 A η hA
  have E : IsHeckeRootBoundFrame F := ⟨p, ok.1, ok.2.1, ok.2.2.2.2.2.2.2.1⟩
  simp only [AdditiveCharacterFrame.T, Finset.mem_insert, not_or] at hx
  obtain ⟨-, ψ', hF, -⟩ := E.loc x
  have := hF.1
  have xS : x ∈ ({F.v, x} : Finset _) := by simp
  let C := EigenformDataSubmodule E k {F.v, x} A η
  have hC : Tr x C := eigenformDataSubmodule_translate E xS hx.1 h0
  have hle : C ≤ E.CuspidalEigenspace k {F.v, x} A := fun φ h => (ec_and_cen_of_dat h).1
  have em : ∀ φ, IsLowerResidueVectorForm F x A η φ ↔ φ ∈ ResidueVectorFormsWithValuesIn x C := fun φ => and_congr (forall_ym_lc_iff_lYm φ) Iff.rfl
  have ep : ∀ φ, IsUpperResidueVectorForm F x A η φ ↔ φ ∈ RowEquivariantSubmodule x C := fun φ => and_congr (forall_yp_lc_iff_lYp φ) Iff.rfl
  obtain ⟨z, hz⟩ := ok.2.2.1
  have zS : z ∉ ({F.v, x} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => ok.2.2.2.2.1 (e ▸ hz), fun e => hx.2 (e ▸ hz)⟩
  have hl : 0 ≤ lvl F x := add_nonneg (by simp) (by simp)
  have fm : Module.Finite Om (ResidueVectorFormsWithValuesIn x C) := E.fin zS hl _ fun f hf y => ⟨hle (hf.2 y), dat_lvl E ok hx.1 (hf.2 y) fun g u r => by
    simpa [r] using hf.1.2 g u y⟩
  have fp : Module.Finite Om (RowEquivariantSubmodule x C) := E.fin zS hl _ fun f hf y => ⟨hle (hf.2 y), dat_lvl E ok hx.1 (hf.2 y) fun g u r => by
    simpa [r] using hf.1.2 g u y⟩
  have fd := finite_YP_dC_of_finite_YM (x := x) C
  obtain ⟨c1, Bp, n₁, p1, p2⟩ := E.plus xS (k0 hx.2 h0) hC hle
  obtain ⟨-, Bm, n₂, m1, m2⟩ := E.plus xS (k0 hx.2 h0) (tr_dC_of_tr hC) (E.dC_le_ES_inv ⟨x, xS⟩ hle)
  simp only [em, ep]
  refine ⟨?_, fun φ h => ⟨(jj E hC h).1, (jj E hC h).2, fourierTransform_mem_rowEquivariantSubmodule (C := C) hA h, fun n => ?_⟩,
    fun f h => ⟨ft_mem_YM_of_mem_YP (C := C) hA h, fun n => ⟨HQ_mem_YP (biinvariant_length _ n) (fin_len p.zm hF n) hC h, c1 f h n⟩⟩,
    Bp, Bm, max n₁ n₂, fun io b hb => (Multiset.mem_add.1 hb).elim (p1 io b) (m1 io b), fun n hn => ⟨p2 n (le_of_max_le_left hn), fun φ h => ?_⟩⟩
  · rw [show {φ : ResidueVectorForm Om x k | IsLowerResidueVectorForm F x A η φ} = (ResidueVectorFormsWithValuesIn x C : Set _) from Set.ext em, Submodule.span_eq]; exact fm
  · rw [Rm_eq_dY_heckeSumOnFamilies F n h.1]
    exact dY_mem_YM_of_mem_YP_dC (HQ_mem_YP (biinvariant_length _ n) (fin_len p.zm hF n) (tr_dC_of_tr hC) (dY_mem_YP_dC_of_mem_YM h))
  · ext1 g
    have := congrFun (m2 n (le_of_max_le_right hn) _ (dY_mem_YP_dC_of_mem_YM h)) (B2.dv g)
    simp only [Rm_eq_dY_heckeSumOnFamilies F _ h.1, Finset.sum_apply] at this ⊢
    exact this
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
namespace PadicSections.G.FunctionFieldLanglands.Cv
theorem finiteSpacesSmallRoots_of : CuspFormHypothesesConjunction → LocalAlgebraFacts → Cv.FiniteSpacesSmallRoots := by
  rintro ⟨-, -, -, -, g0, g1, -, -, -, dv, fs, fo, wu, -, -, -, sw, ln, -, tw, -, -, -, -, -, -, -, cj, e1, e2, ue, th, r0, r3, -⟩ ⟨iw, zm, pi, -, -, ch, -, -, -, se, -⟩
  exact HeckeRootBoundMain.main ⟨g0, g1, dv, fs, fo, wu, sw, ln, tw, cj, e1, e2, ue, th, r0, r3, iw, zm, pi, ch, se⟩
end PadicSections.G.FunctionFieldLanglands.Cv
