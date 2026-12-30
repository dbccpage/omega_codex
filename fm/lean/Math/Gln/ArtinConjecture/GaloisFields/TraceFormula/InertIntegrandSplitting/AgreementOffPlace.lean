import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertIntegrandSplitting.CornerEmbedding
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace
open NumberField.InfinitePlace.Completion

section C
variable {k : Fld} [NumberField k] [IsCMField k]

def AdelesAgreeOffPlace (w0 : RamanujanSelberg.Pl k) (x x' : RamanujanSelberg.Ad k) : Prop := x.1 = x'.1 ∧ ∀ w, w ≠ w0 → x.2 w = x'.2 w

def GroupAgreeOffPlace (w0 : RamanujanSelberg.Pl k) {N : ℕ} (y y' : RamanujanSelberg.G k N) : Prop :=
  (∀ u : InfinitePlace k, cI u y = cI u y') ∧ ∀ w, w ≠ w0 → cpt w y = cpt w y'

variable {w0 : RamanujanSelberg.Pl k} {N : ℕ}

theorem GroupAgreeOffPlace.refl (y : RamanujanSelberg.G k N) : GroupAgreeOffPlace w0 y y := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem GroupAgreeOffPlace.symm {y y' : RamanujanSelberg.G k N} (h : GroupAgreeOffPlace w0 y y') : GroupAgreeOffPlace w0 y' y :=
  ⟨fun u => (h.1 u).symm, fun w hw => (h.2 w hw).symm⟩

theorem GroupAgreeOffPlace.trans {y y' y'' : RamanujanSelberg.G k N} (h : GroupAgreeOffPlace w0 y y') (h' : GroupAgreeOffPlace w0 y' y'') : GroupAgreeOffPlace w0 y y'' :=
  ⟨fun u => (h.1 u).trans (h'.1 u), fun w hw => (h.2 w hw).trans (h'.2 w hw)⟩

theorem GroupAgreeOffPlace.mul {y y' z z' : RamanujanSelberg.G k N} (h : GroupAgreeOffPlace w0 y y') (h' : GroupAgreeOffPlace w0 z z') : GroupAgreeOffPlace w0 (y * z) (y' * z') :=
  ⟨fun u => by rw [ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_mul, ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_mul, h.1 u, h'.1 u],
   fun w hw => by rw [map_mul, map_mul, h.2 w hw, h'.2 w hw]⟩

theorem GroupAgreeOffPlace.inv {y y' : RamanujanSelberg.G k N} (h : GroupAgreeOffPlace w0 y y') : GroupAgreeOffPlace w0 y⁻¹ y'⁻¹ :=
  ⟨fun u => by rw [ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_inv, ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_inv, h.1 u],
   fun w hw => by rw [map_inv, map_inv, h.2 w hw]⟩

theorem GroupAgreeOffPlace.bar (g : GlobalChoices k) (hw0 : conjOf w0 = w0) {y y' : RamanujanSelberg.G k N} (h : GroupAgreeOffPlace w0 y y') :
    GroupAgreeOffPlace w0 (g.bar y) (g.bar y') :=
  ⟨fun u => by rw [ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_bar_eq_map_star hC, ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_bar_eq_map_star hC, h.1 u],
   fun w hw => by
    refine cpt_bar_eq g w y y' (h.2 _ fun e => hw ?_)
    rw [← ArtinGaloisProofs.g1true.conjOf_conjOf w, e, hw0]⟩

theorem GroupAgreeOffPlace.act (g : GlobalChoices k) (hw0 : conjOf w0 = w0) (s : RamanujanSelberg.G k N) {y y' : RamanujanSelberg.G k N} (h : GroupAgreeOffPlace w0 y y') :
    GroupAgreeOffPlace w0 (g.act s y) (g.act s y') :=
  (h.inv.mul (GroupAgreeOffPlace.refl s)).mul (h.bar g hw0)

theorem GroupAgreeOffPlace.of_entries {y y' : RamanujanSelberg.G k N} (h : ∀ i j, AdelesAgreeOffPlace w0 (y.val i j) (y'.val i j)) : GroupAgreeOffPlace w0 y y' := by
  refine ⟨fun u => ?_, fun w hw => Matrix.GeneralLinearGroup.ext fun i j => (h i j).2 w hw⟩
  ext i j
  simp only [cI, Matrix.map_apply]
  rw [(h i j).1]

theorem GroupAgreeOffPlace.entries {y y' : RamanujanSelberg.G k N} (h : GroupAgreeOffPlace w0 y y') (i j : Fin N) : AdelesAgreeOffPlace w0 (y.val i j) (y'.val i j) := by
  refine ⟨funext fun u => ?_, fun w hw => ?_⟩
  · have := congrFun (congrFun (h.1 u) i) j
    simp only [cI, Matrix.map_apply] at this
    exact (ringEquivComplexOfIsComplex (NumberField.IsTotallyComplex.isComplex u)).injective this
  · have e := h.2 w hw
    have : (cpt w y).val i j = (cpt w y').val i j := by rw [e]
    exact this

theorem GroupAgreeOffPlace.un {M M' : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (hM : IsUnit M) (hM' : IsUnit M')
    (h : ∀ i j, AdelesAgreeOffPlace w0 (M i j) (M' i j)) : GroupAgreeOffPlace w0 (GlobalChoices.un M) (GlobalChoices.un M') := by
  refine GroupAgreeOffPlace.of_entries fun i j => ?_
  unfold GlobalChoices.un; rw [dif_pos hM, dif_pos hM']
  exact h i j

theorem AdelesAgreeOffPlace.refl (x : RamanujanSelberg.Ad k) : AdelesAgreeOffPlace w0 x x := ⟨rfl, fun _ _ => rfl⟩

end C
end ArtinGaloisProofs.InertIntegrandFactorisation
