import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.PlaceOfEmbedding
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Part05
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedTraceFormula
open LocalCorrespondence CharactersWithLocalConditions

section
variable {x y : LF}

theorem weil_group_fixer_holds : EXc := LocalCorrespondence.Fin0.exc (WeilDeligneDictionary.ovFact LocalCorrespondence.resInj)

theorem exists_up (M : LocalFieldModel x) (e : Ext x y) : ∃ M' : LocalFieldModel y, M.pt.IsLocalExtension M'.pt ∧ ∀ z, e.b (M.ι z) = M'.ι z := by
  obtain ⟨M0⟩ := LocalCorrespondence.Fin0.modelNonempty_holds y
  obtain ⟨pt', s, σ, Fq, -, -, hpre⟩ := LocalCorrespondence.Fin0.mv y M0.pt M0.c M0.ι (e.up M.ι) M0.pre
  obtain ⟨z, c'', hle, -, -, hpre2, -⟩ := LocalCorrespondence.Fin0.finite_extension_statement_holds (WeilDeligneDictionary.ovFact LocalCorrespondence.resInj) x y e M.pt M.c M.ι pt' _ M.pre hpre
  exact ⟨hpre2.toModel₂ LocalCorrespondence.Fin0.dw3, hle, fun _ => rfl⟩

theorem exists_D (M : LocalFieldModel x) (c : x.Kb ≃ₐ[x.K] x.Kb) : ∃ s ∈ M.pt.D, ∀ z, M.ι (s z) = c (M.ι z) := by
  obtain ⟨res, hres, -, -⟩ := LocalCorrespondence.Fin0.dw1 x M.pt M.c M.ι M.pre
  exact ⟨res c, (res c).2, hres c⟩

theorem G_ext (M : LocalFieldModel x) {s t : G} (h : ∀ z, M.ι (s z) = M.ι (t z)) : s = t := by
  ext z
  exact M.ι.injective (h z)

theorem character_conj_decompositionGroup (M : LocalFieldModel x) {n : ℕ} (V : WD x n) {s : G} (hs : s ∈ M.pt.D) {h : G} (hh : h ∈ M.pt.W) :
    M.ch V.tr (s⁻¹ * h * s) = M.ch V.tr h := by
  have hF := (((WeilDeligneDictionary.flat x M).2 n).1 V).2.2.1
  rw [← hF]
  have o : WeilDeligneTheory.Ov M.pt M.pt s := ⟨le_rfl, hs.2, hs.1.symm⟩
  have o1 : WeilDeligneTheory.Ov M.pt M.pt 1 := ⟨le_rfl, one_mem _, by simp⟩
  have h1 := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over o (M.par V)
  rw [(WeilDeligneDictionary.indep.2.1 M.pt M.pt s 1 o o1).1, WeilDeligneDictionary.indep.2.2 M.pt (M.par V)] at h1
  conv_rhs => rw [h1, WeilDeligneTheory.restrictConjCharacter_of_mem hh]
end

section
variable {x y : LF}

theorem W_le_iff (M : LocalFieldModel x) (M' : LocalFieldModel y) (hle : M.pt.IsLocalExtension M'.pt) {g : G} (hg : g ∈ M.pt.W) :
    g ∈ M'.pt.W ↔ g ∈ Gal M'.pt.k := by
  have h := (WeilDeligneTheory.weil.sub M.pt M'.pt hle).1
  rw [h]
  constructor
  · exact fun m => m.2
  · intro m
    exact ⟨hg, m⟩

theorem im_iff (e : Ext x y) (M : LocalFieldModel x) (M' : LocalFieldModel y) (hle : M.pt.IsLocalExtension M'.pt) (hi : ∀ z, e.b (M.ι z) = M'.ι z)
    (w : x.W) : (∃ g', e.Im g' w) ↔ (M.θ w : G) ∈ M'.pt.W := by
  have H := (weil_group_fixer_holds x y e M M' hle hi).2.2.2
  constructor
  · rintro ⟨g', hg'⟩
    rw [(H g' w).1 hg']
    exact (M'.θ g').2
  · intro h
    refine ⟨M'.θ.symm ⟨_, h⟩, (H _ w).2 ?_⟩
    rw [MulEquiv.apply_symm_apply]

theorem W_of_fix (e : Ext x y) (M : LocalFieldModel x) (M' : LocalFieldModel y) (hle : M.pt.IsLocalExtension M'.pt) (hi : ∀ z, e.b (M.ι z) = M'.ι z)
    (w : x.W) (hfix : ∀ a : y.K, e.b (w.1.1 (e.b.symm (algebraMap y.K y.Kb a))) = algebraMap y.K y.Kb a) :
    (M.θ w : G) ∈ M'.pt.W := by
  let c : y.Kb ≃ₐ[y.K] y.Kb :=
    { e.b.symm.trans ((w.1.1.toRingEquiv).trans e.b) with
      commutes' := fun a => hfix a }
  obtain ⟨s, hs, hsz⟩ := exists_D M' c
  have hθ : (M.θ w : G) = s := by
    apply G_ext M'
    intro z
    rw [hsz, ← hi, ← hi, M.eq]
    show _ = e.b (w.1.1 (e.b.symm (e.b (M.ι z))))
    rw [RingEquiv.symm_apply_apply]
  rw [W_le_iff M M' hle (M.θ w).2, hθ]
  exact hs.2
end

end ArtinGaloisProofs.InducedTraceFormula
