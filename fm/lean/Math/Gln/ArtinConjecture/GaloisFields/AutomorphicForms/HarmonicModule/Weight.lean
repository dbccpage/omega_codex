import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.CochainParameters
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
noncomputable section
namespace ArtinGaloisProofs.HarmonicModuleWeight
open UnitaryBaseChange.FlathDecompositionLemmas UnitaryBaseChange.SP
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem inf_val (u : GeneralLinearDatum₂ l) {Zs Pi y} (cor : u.d.cor Zs Pi) (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Zs) (τ : E →+* ℂ) :
    Pi.inf τ = entryMultiset (fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) := by
  have hZ := (u.spectralCorrespondence₂.irr _ _ cor).1
  obtain ⟨X, o⟩ := FlathDecompositionLemmas.exX u.d.g u.groupStructure₃ hZ
  let i : (A0 E n).I := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
  obtain ⟨Y, oY, u₀, u0, φ, hφ⟩ := u.spectralCorrespondence₂.occ _ _ cor X o i
  obtain ⟨b1, b2, -⟩ := u.spectralCorrespondence₂.inf _ _ cor X o i Y oY u₀ u0 φ hφ
  obtain ⟨v1, v2⟩ := vals u cor y0 hy o i oY u0 hφ
  have k1 : ∀ τ', τ' = AutomorphicRepresentationsGL.coE i → Pi.inf τ' = entryMultiset (fun j => -((l.a τ' j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) := by
    rintro _ rfl; exact b1.trans v1
  have k2 : ∀ τ', τ' = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) →
      Pi.inf τ' = entryMultiset (fun j => -((l.a τ' j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) := by
    rintro _ rfl; exact b2.trans v2
  rcases InfinitePlace.embedding_mk_eq τ with e | e
  · exact k1 τ e.symm
  · refine k2 τ ?_
    show τ = ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding
    rw [e]
    exact (star_star τ).symm
theorem wt_of (u : GeneralLinearDatum₂ l) {Zs Pi y} (cor : u.d.cor Zs Pi) (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Zs) :
    (Pi.twAbs (-l.ex / 2)).Wt l.a := fun τ => by
  refine ⟨l.anti τ, ?_⟩
  rw [show (-(l.ex : ℂ) / 2) = ((-l.ex / 2 : ℝ) : ℂ) by push_cast; ring, inf_twist_abs_ofReal, inf_val u cor y0 hy τ]
  simp only [entryMultiset, Multiset.map_map, Function.comp]
  exact Multiset.map_congr rfl fun j _ => by push_cast; ring
set_option maxHeartbeats 800000 in
theorem deg (hP : AutomorphicCohomology.CuspFormPurity) (hL : AutomorphicCohomology.TemperedPrincipalSeriesCochains) (u : GeneralLinearDatum₂ l) {Zs Pi y} (cor : u.d.cor Zs Pi) (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Zs) (p)
    (hp : u.i y p ≠ 0) : cohomologyBottomDegree E (n + 1) ≤ p.1.card ∧ p.1.card ≤ cohomologyBottomDegree E (n + 1) + lz E (n + 1) + 1 := by
  have hZ := (u.spectralCorrespondence₂.irr _ _ cor).1
  obtain ⟨X, o⟩ := FlathDecompositionLemmas.exX u.d.g u.groupStructure₃ hZ
  obtain ⟨P, e⟩ := p
  obtain ⟨T, hT⟩ := AutomorphicCohomology.HarmonicModuleWeights.adj_ne u.harm u.groupStructure₃ hZ o hy hp
  have hc := adj_co (w := u.w) hZ T (AutomorphicCohomology.HarmonicModuleWeights.co_of u.harm y)
  obtain ⟨c1, c2⟩ := AutomorphicCohomology.InfinityTypeDegree.deg_gen u.c X hc (P := P) (e := e) hT ((n + 1) * (n + 1 - 1) / 2) ((n + 1) * (n + 1 + 1) / 2)
    fun i => by
      obtain ⟨Y, oY, u₀, u0, φ, hφ⟩ := u.spectralCorrespondence₂.occ _ _ cor X o i
      obtain ⟨-, -, bd⟩ := u.spectralCorrespondence₂.inf _ _ cor X o i Y oY u₀ u0 φ hφ
      obtain ⟨v1, v2⟩ := vals u cor y0 hy o i oY u0 hφ
      exact ⟨Y, oY, (place hP hL u i u0 hφ bd v1 v2).2.2⟩
  have e2 : (n + 1) * (n + 1 + 1) / 2 = (n + 1) * (n + 1 - 1) / 2 + (n + 1) := by
    have : (n + 1) * (n + 1 + 1) = (n + 1) * (n + 1 - 1) + (n + 1) * 2 := by simp only [Nat.add_sub_cancel]; ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
  have ec : Fintype.card (A0 E n).I = Fintype.card (AutomorphicRepresentationsGL.CP E) := Fintype.card_congr (Equiv.refl _)
  rw [ec] at c1 c2
  rw [e2, mul_add] at c2
  simp only [cohomologyBottomDegree, lz]
  refine ⟨c1, ?_⟩
  show P.card ≤ _
  omega
end ArtinGaloisProofs.HarmonicModuleWeight
namespace ArtinGalois.ArchimedeanStandardDatum
theorem wtN_holds : ArtinGalois.ArchimedeanStandardDatum.WtN := fun hP hL E _ _ n _ _ l u Zs Pi y cor y0 hy =>
  ⟨ArtinGaloisProofs.HarmonicModuleWeight.wt_of u cor y0 hy, fun p hp => ArtinGaloisProofs.HarmonicModuleWeight.deg hP hL u cor y0 hy p hp⟩
end ArtinGalois.ArchimedeanStandardDatum
