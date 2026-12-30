import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.GelfandInvariants
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.CasimirKillsHarmonicCochain AutomorphicCohomology.ConvolutionKernelAdjoint AutomorphicCohomology.ClassInnerProductCutoff AutomorphicCohomology.RegularClassVectors AutomorphicCohomology.ConvolutionPairLinearity AutomorphicCohomology.GelfandInvariantCochain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open ArtinGalois.ArchimedeanStandardDatum ArtinGaloisProofs.WignerCasimirEigenvalue
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
theorem ArtinGalois.ArchimedeanStandardDatum.wignerLemmaHarmonicForms_holds : ArtinGalois.ArchimedeanStandardDatum.WignerLemmaHarmonicForms := by
  unfold ArtinGalois.ArchimedeanStandardDatum.WignerLemmaHarmonicForms
  intro hEP hCalc hSmoo E _ _ n _ _ l u L ψ hL hf h1 h2 hsq hΦ p τ
  have hcx : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
  have cy : ∀ y, Continuous fun x => ψ (x, y) := fun y => (hf.2 y).cont
  have cc : Continuous ψ := (hCalc _ _ _ _ _ _ (SymmetricSpaceGL₂ E n) u.w u.groupStructure₃ u.Γ L).2.2.1 hL ψ ⟨hf.1, cy⟩
  obtain ⟨x, hx, d0, s0, hX, hR⟩ := exists_x (g := u.d.g) u.w hf cc h1 h2 hsq hΦ
  have G : ∀ k : ℕ, TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH (if τ = (InfinitePlace.mk τ).embedding then -Complex.I else Complex.I)
      (AutomorphicRepresentationsGL.jC ⟨_, hcx⟩)) k (fun x => ψ (u.d.g.e x) p) =
      UnitaryWhittaker.pp (fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + (l.ex : ℂ) / 2) k • (fun x => ψ (u.d.g.e x) p) := by
    intro k
    obtain ⟨i, hi⟩ : ∃ i : (A0 E n).I, i = ⟨_, hcx⟩ := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ := AutomorphicCohomology.KroneckerCoefficientDerivative.exD (d := dN l i) (e := dN' l i) (l.hw i).1 (l.hw' i).1 l.ex
    have G := gelfand_invariants_eigenvalue u hX hR cy i D (fun Z => (AutomorphicCohomology.KroneckerCoefficientDerivative.dW_eq_dV (l.hw i).1 (l.hw' i).1 l.ex (u.c i) (u.cW i) Z).trans (hD _).symm)
      (AutomorphicCohomology.KroneckerCoefficientDerivative.lieD (l.hw i).1 (l.hw' i).1 l.ex hD) _ _ (AutomorphicCohomology.GelfandInvariantValues.gelfand_invariant_values (l.hw i) (l.hw' i) hD) hx d0 s0 p k
    have hj : AutomorphicRepresentationsGL.jC (K := E) (ι := Fin (n + 1)) i = AutomorphicRepresentationsGL.jC ⟨_, hcx⟩ := by rw [hi]
    rw [hj] at G
    by_cases ht : τ = (InfinitePlace.mk τ).embedding
    · rw [if_pos ht]
      have e : AutomorphicRepresentationsGL.coE i = τ := by rw [hi]; exact ht.symm
      rw [e] at G
      exact G.1
    · rw [if_neg ht]
      have e : ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) = τ := by
        rw [hi]
        rcases InfinitePlace.embedding_mk_eq τ with h | h
        · exact absurd h.symm ht
        · show ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding = τ
          rw [h]
          exact star_star τ
      rw [e] at G
      exact G.2
  have ae := TwistedTraceFormula.S.PerelomovPopovSeries.archEigen_of_gelfandTrace TwistedTraceFormula.S.opsRC TwistedTraceFormula.S.gtrPoly TwistedTraceFormula.S.prinNe (fun x => ψ (u.d.g.e x) p) τ hcx
    (AutomorphicRepresentationsGL.jC ⟨_, hcx⟩) _ (by split_ifs <;> simp) (fun a => smooth_at_complexPlace_of_smooth u.d hf.2 p ⟨_, hcx⟩ a) (fun k => rfl)
    (fun j => (-((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + (l.ex : ℂ) / 2) + (((n + 1 : ℕ) : ℂ) - 1) / 2)
    (fun k => by rw [G k, AutomorphicCohomology.WignerLemma.shiftedParameter_eq])
  convert ae using 2
  ring
