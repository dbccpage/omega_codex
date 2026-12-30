import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.CuspidalCohomology
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.HarmonicModule
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker InnerProductSpace Matrix.Norms.Operator
open ContinuousLinearMap (adjoint)
open NumberField MeasureTheory Filter
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArtinGalois.ArchimedeanStandardDatum
open AutomorphicCohomology (GfN cohomologyBottomDegree lz)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.HarmonicModuleWeight
open UnitaryBaseChange.FlathDecompositionLemmas UnitaryBaseChange.SP
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
theorem inf_twist_abs_ofReal {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ} (Pi : Cusp E (Fin N)) (t : ℝ) (τ : E →+* ℂ) :
    (Pi.twAbs (t : ℂ)).inf τ = (Pi.inf τ).map (· + (t : ℂ)) := by
  let w : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
  have a1 : ∀ τ', τ' = w.1.embedding → (Pi.twAbs (t : ℂ)).inf τ' = (Pi.inf τ').map (· + (t : ℂ)) := by
    rintro _ rfl
    rw [RankinSelbergTheory.UnitaryExponents.inf_emb, RankinSelbergTheory.UnitaryExponents.inf_emb, TotallyRealFunctoriality.complexParameter_twAbs]
    simp only [AutomorphicRepresentationsGL.pz, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
  have a2 : ∀ τ', τ' = ComplexEmbedding.conjugate w.1.embedding → (Pi.twAbs (t : ℂ)).inf τ' = (Pi.inf τ').map (· + (t : ℂ)) := by
    rintro _ rfl
    rw [RankinSelbergTheory.UnitaryExponents.inf_conj, RankinSelbergTheory.UnitaryExponents.inf_conj, TotallyRealFunctoriality.complexParameter_twAbs]
    simp only [AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
  rcases InfinitePlace.embedding_mk_eq τ with e | e
  · exact a1 τ e.symm
  · refine a2 τ ?_
    show τ = ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding
    rw [e]
    exact (star_star τ).symm
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem place (hP : AutomorphicCohomology.CuspFormPurity) (hL : AutomorphicCohomology.TemperedPrincipalSeriesCochains) (u : GeneralLinearDatum₂ l) (i : (A0 E n).I) {Y : SymplecticTransfer.URep (GL (Fin (n + 1)) ℂ)} {u₀ : Y.E} {φ}
    (u0 : u₀ ≠ 0) (hφ : AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ) (bd : ∀ p ∈ φ, |p.2.re| < 1 / 2)
    (hp : AutomorphicRepresentationsGL.pz φ = entryMultiset (fun j => -((l.a (AutomorphicRepresentationsGL.coE i) j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)))
    (hq : AutomorphicRepresentationsGL.antiholomorphicExponents φ = entryMultiset (fun j => -((l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ))) :
    (u.c i).RelativeLieCochains (LocalHarmonicAnalysis.ur Y) ≠ ⊥ ∧ (complexGLSymmetricSpace (n + 1)).CasimirActsByScalar (LocalHarmonicAnalysis.ur Y) (u.c i).cas ∧
      ∀ x ∈ (u.c i).RelativeLieCochains (LocalHarmonicAnalysis.ur Y), ∀ p, x p ≠ 0 → (n + 1) * (n + 1 - 1) / 2 ≤ p.1.card ∧ p.1.card ≤ (n + 1) * (n + 1 + 1) / 2 := by
  obtain ⟨h1, h2⟩ := hP (n + 1) Y u₀ φ _ _ (l.ex / 2) u0 (l.anti _) (l.anti _) hφ bd hp hq (Nat.succ_pos n)
  refine hL (n + 1) (dN l i) (dN' l i) _ _ (l.ξ i) (l.ξ' i) l.ex (u.c i) Y u₀ (l.anti _) (l.anti _) (l.hw i) (l.hw' i) (u.cW i)
    (fun j => ?_) u0 (h2 ▸ hφ)
  rw [h1 j]; ring
theorem vals (u : GeneralLinearDatum₂ l) {Zs Pi y} (cor : u.d.cor Zs Pi) (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Zs) {X} (o : IsArchComponent u.d.g X Zs)
    (i : (A0 E n).I) {Y} (oY : OccursAlongFactor₂ X i Y) {u₀ : Y.E} (u0 : u₀ ≠ 0) {φ} (hφ : AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ) :
    AutomorphicRepresentationsGL.pz φ = entryMultiset (fun j => -((l.a (AutomorphicRepresentationsGL.coE i) j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) ∧
    AutomorphicRepresentationsGL.antiholomorphicExponents φ = entryMultiset (fun j => -((l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) := by
  have hZ := (u.spectralCorrespondence₂.irr _ _ cor).1
  haveI := complexGL_haar_isMulRightInvariant (n + 1) (Measure.haar : Measure (GL (Fin (n + 1)) ℂ))
  obtain ⟨T, hT, T0⟩ := oY
  obtain ⟨c1, c2⟩ := UnitaryBaseChange.Sw.wt_gen (fun _ : (A0 E n).I => (Measure.haar : Measure (GL (Fin (n + 1)) ℂ)))
    (Measure.pi fun _ : (A0 E n).I => Measure.haar)
    (w := u.c) X (AutomorphicCohomology.HarmonicModuleWeights.cochains_archComponent_ne_bot u.harm u.groupStructure₃ hZ o y0 hy) (fun c hc sm => AutomorphicCohomology.HarmonicModuleWeights.closedH u.harm u.groupStructure₃ hZ o ⟨y, y0, hy⟩ hc sm) i Y hT T0
  have := AutomorphicCohomology.GelfandInvariantValues.w3N (l.hw i) (l.hw' i) (u.c i) (u.cW i) Y c1 c2 u₀ u0 φ hφ
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using this
end ArtinGaloisProofs.HarmonicModuleWeight
