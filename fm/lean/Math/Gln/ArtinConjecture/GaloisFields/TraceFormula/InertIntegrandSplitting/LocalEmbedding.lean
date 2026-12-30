import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertIntegrandSplitting.AgreementOffPlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

section D
variable {k : Fld} [NumberField k] [IsCMField k]

theorem Tv_eq_singleton_of_not_split (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) :
    ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v = {(g.Qi v h).w} := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄; rw [dif_neg h]

theorem adelesAgreeOffPlace_of_agreeAwayFromPlace (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {x x' : RamanujanSelberg.Ad k}
    (hx : AgreeAwayFromPlace g v x x') : AdelesAgreeOffPlace (g.Qi v h).w x x' :=
  ⟨hx.1, fun w hw => hx.2 w (by rw [Tv_eq_singleton_of_not_split g v h, Finset.mem_singleton]; exact hw)⟩

theorem groupAgreeOffPlace_adelicUnipotent (g : GlobalChoices k) {w0 : RamanujanSelberg.Pl k} {N r : ℕ} (b b' : KernelCoordinateDomain g N r)
    (h1 : ∀ p, AdelesAgreeOffPlace w0 (b.1 p).1 (b'.1 p).1) (h2 : ∀ p, AdelesAgreeOffPlace w0 (b.2 p) (b'.2 p)) :
    GroupAgreeOffPlace w0 (uH g N r b) (uH g N r b') := by
  rw [adelicUnipotent_eq_unit, adelicUnipotent_eq_unit]
  refine GroupAgreeOffPlace.un (uMat_unit g N r b) (uMat_unit g N r b') fun i j => ?_
  simp only [uMat, Matrix.of_apply]
  split_ifs
  · exact AdelesAgreeOffPlace.refl _
  · exact h1 _
  · exact h2 _
  · exact AdelesAgreeOffPlace.refl _

theorem groupAgreeOffPlace_adelicCorner {w0 : RamanujanSelberg.Pl k} {N r : ℕ} (hr : r ≤ N) {a a' : RamanujanSelberg.G k r} (h : GroupAgreeOffPlace w0 a a') :
    GroupAgreeOffPlace w0 (aH N r a) (aH N r a') := by
  rw [adelicCorner_eq_unit_cornerEmbed, adelicCorner_eq_unit_cornerEmbed]
  refine GroupAgreeOffPlace.un (isUnit_cornerEmbed hr a) (isUnit_cornerEmbed hr a') fun i j => ?_
  simp only [ulR, Matrix.of_apply]
  split_ifs
  · exact h.entries _ _
  · exact AdelesAgreeOffPlace.refl _
  · exact AdelesAgreeOffPlace.refl _

theorem adelesAgreeOffPlace_add_single (w0 : RamanujanSelberg.Pl k) (x : RamanujanSelberg.Ad k) (t : w0.adicCompletion k) : AdelesAgreeOffPlace w0 (x + sg w0 t) x := by
  refine ⟨?_, fun w hw => ?_⟩
  · show x.1 + 0 = x.1
    exact add_zero _
  · show x.2 w + (sg w0 t).2 w = x.2 w
    rw [singleAdele_apply_of_ne₂ hw, add_zero]

theorem groupAgreeOffPlace_finiteEmbedding_one {w0 : RamanujanSelberg.Pl k} {r : ℕ} (y : GL (Fin r) (w0.adicCompletion k)) :
    GroupAgreeOffPlace w0 (RamanujanSelberg.finitePlaceEmbedding w0 y) 1 := by
  refine GroupAgreeOffPlace.of_entries fun i j => ?_
  have e : (RamanujanSelberg.finitePlaceEmbedding w0 y : RamanujanSelberg.G k r).val i j = (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j +
      sg w0 (y.val i j - (1 : Matrix (Fin r) (Fin r) (w0.adicCompletion k)) i j) := rfl
  rw [e]
  exact adelesAgreeOffPlace_add_single w0 _ _

end D
end ArtinGaloisProofs.InertIntegrandFactorisation
