import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.CuspidalCohomology
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.HarmonicModule
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker InnerProductSpace Matrix.Norms.Operator
open ContinuousLinearMap (adjoint)
open NumberField MeasureTheory Filter
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryBaseChange.FlathDecompositionLemmas UnitaryBaseChange.SP
open scoped ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanPlaceParameters
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E]
theorem sum_emb {M : Type} [AddCommMonoid M] (f : (E →+* ℂ) → M) :
    ∑ τ, f τ = ∑ w : AutomorphicRepresentationsGL.CP E, (f w.1.embedding + f (ComplexEmbedding.conjugate w.1.embedding)) := by
  let σ : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → (E →+* ℂ) := Sum.elim (fun w => w.1.embedding) (fun w => ComplexEmbedding.conjugate w.1.embedding)
  have key : ∀ w w' : AutomorphicRepresentationsGL.CP E, w.1.embedding ≠ ComplexEmbedding.conjugate w'.1.embedding := fun w w' e => by
    have h1 : w.1 = w'.1 := by
      have := congrArg InfinitePlace.mk e
      rwa [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding, InfinitePlace.mk_embedding] at this
    have h2 : w = w' := Subtype.ext h1
    subst h2
    exact InfinitePlace.not_isReal_iff_isComplex.2 w.2 (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e.symm))
  have bij : Function.Bijective σ := by
    refine ⟨?_, fun τ => ?_⟩
    · rintro (a | a) (b | b) e
      · exact congrArg _ (Subtype.ext (by simpa [σ] using congrArg InfinitePlace.mk e))
      · exact (key a b e).elim
      · exact (key b a e.symm).elim
      · have h := congrArg InfinitePlace.mk e
        simp only [σ, Sum.elim_inr, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding] at h
        exact congrArg _ (Subtype.ext h)
    · let w : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
      rcases InfinitePlace.embedding_mk_eq τ with e | e
      · exact ⟨Sum.inl w, e⟩
      · refine ⟨Sum.inr w, ?_⟩
        show ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding = τ
        rw [e]
        exact star_star τ
  rw [← (Equiv.ofBijective σ bij).sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl
theorem inf_twAbs_real₂ {N : ℕ} (Pi : Cusp E (Fin N)) (t : ℝ) (τ : E →+* ℂ) :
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
variable {n : ℕ} {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem inf_arch {Pi : Cusp E (Fin (n + 1))} (hw : Pi.Wt l.a) (τ : E →+* ℂ) :
    (Pi.twAbs ((l.ex : ℂ) / 2)).inf τ = entryMultiset (fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) := by
  rw [show ((l.ex : ℂ) / 2) = ((l.ex / 2 : ℝ) : ℂ) by push_cast; rfl, inf_twAbs_real₂, (hw τ).2]
  simp only [entryMultiset, Multiset.map_map, Function.comp]
theorem triv_arch {Pi : Cusp E (Fin (n + 1))} (hw : Pi.Wt l.a) : SimpleTraceFormula.Triv (Real.log 2) (Pi.twAbs ((l.ex : ℂ) / 2)) := by
  obtain ⟨s, hs⟩ := (Pi.twAbs ((l.ex : ℂ) / 2)).2.1
  have e := TwistedTraceFormula.S.IsobaricInfinityTypes.cen_sum _ hs
  haveI : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  have s1 : ∀ τ, ((Pi.twAbs ((l.ex : ℂ) / 2)).inf τ).sum = -∑ j, (l.a τ j : ℂ) + ((n + 1 : ℕ) : ℂ) * ((l.ex / 2 : ℝ) : ℂ) := fun τ => by
    rw [inf_arch hw]
    show ∑ j, (-((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) = _
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, AutomorphicCohomology.HalfSumEmbeddings.rho_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [s1, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Finset.sum_add_distrib, Finset.sum_neg_distrib] at e
  have e2 := sum_emb (E := E) fun τ => ∑ j, (l.a τ j : ℂ)
  have hc : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.CP E) := by
    haveI : Nonempty (AutomorphicRepresentationsGL.CP E) := by
      obtain ⟨v⟩ : Nonempty (InfinitePlace E) := inferInstance
      exact ⟨⟨v, IsTotallyComplex.isComplex v⟩⟩
    exact_mod_cast Fintype.card_pos
  have hR : (∑ τ, ∑ j, (l.a τ j : ℝ)) = l.ex * (((n + 1 : ℕ) : ℝ) * Fintype.card (AutomorphicRepresentationsGL.CP E)) := by
    rw [ArtinGalois.RCt.WeightWithModels.ex, div_mul_cancel₀]
    positivity
  have hR' : (∑ τ, ∑ j, (l.a τ j : ℂ)) = (l.ex : ℂ) * (((n + 1 : ℕ) : ℂ) * Fintype.card (AutomorphicRepresentationsGL.CP E)) := by
    have := congrArg (fun x : ℝ => (x : ℂ)) hR
    simpa using this
  have s0 : s = 0 := by
    rw [e]
    rw [Finset.sum_add_distrib] at e2
    rw [hR'] at e2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast at e2 ⊢
    linear_combination e2
  exact ⟨s, hs, by rw [s0]; simp⟩
variable [LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [LG (AutomorphicCohomology.GfN E n)]
theorem place (hP : AutomorphicCohomology.CuspFormPurity) (hL : AutomorphicCohomology.TemperedPrincipalSeriesCochains) (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) (i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I) {Y : SymplecticTransfer.URep (GL (Fin (n + 1)) ℂ)} {u₀ : Y.E} {φ} (u0 : u₀ ≠ 0)
    (hφ : AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ) (bd : ∀ p ∈ φ, |p.2.re| < 1 / 2)
    (hp : AutomorphicRepresentationsGL.pz φ = entryMultiset (fun j => -((l.a (AutomorphicRepresentationsGL.coE i) j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)))
    (hq : AutomorphicRepresentationsGL.antiholomorphicExponents φ = entryMultiset (fun j => -((l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ))) :
    (u.c i).RelativeLieCochains (LocalHarmonicAnalysis.ur Y) ≠ ⊥ ∧ (complexGLSymmetricSpace (n + 1)).CasimirActsByScalar (LocalHarmonicAnalysis.ur Y) (u.c i).cas := by
  obtain ⟨h1, h2⟩ := hP (n + 1) Y u₀ φ _ _ (l.ex / 2) u0 (l.anti _) (l.anti _) hφ bd hp hq (Nat.succ_pos n)
  have := hL (n + 1) (l.d i) (l.d' i) _ _ (l.ξ i) (l.ξ' i) l.ex (u.c i) Y u₀ (l.anti _) (l.anti _) (l.hw i) (l.hw' i) (u.cW i) (fun j => ?_) u0 (h2 ▸ hφ)
  · exact ⟨this.1, this.2.1⟩
  rw [h1 j]; ring
set_option maxHeartbeats 800000 in
theorem fac (hP : AutomorphicCohomology.CuspFormPurity) (hL : AutomorphicCohomology.TemperedPrincipalSeriesCochains) (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) {Pi : Cusp E (Fin (n + 1))} (hw : Pi.Wt l.a) {Zs} (cor : u.d.cor Zs (Pi.twAbs ((l.ex : ℂ) / 2)))
    {X} (o : IsArchComponent u.d.g X Zs) (i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I) : ∃ Y : SymplecticTransfer.URep (GL (Fin (n + 1)) ℂ), OccursAlongFactor₂ X i Y ∧
      (∃ x ∈ (u.c i).RelativeLieCochains (ur Y), x ≠ 0 ∧ ∀ p, (complexGLSymmetricSpace (n + 1)).SmV (ur Y) (x p)) ∧ (complexGLSymmetricSpace (n + 1)).CasimirActsByScalar (ur Y) (u.c i).cas := by
  obtain ⟨Y, oY, u₀, u0, φ, hφ⟩ := u.spectralCorrespondence₂.occ _ _ cor X o i
  obtain ⟨b1, b2, bd⟩ := u.spectralCorrespondence₂.inf _ _ cor X o i Y oY u₀ u0 φ hφ
  obtain ⟨c0, cs⟩ := place hP hL u i u0 hφ bd (b1.symm.trans (inf_arch hw _)) (b2.symm.trans (inf_arch hw _))
  exact ⟨Y, oY, AutomorphicCohomology.ArchimedeanComponent.exists_smooth_cochain_ne_zero _ _ c0, cs⟩
set_option maxHeartbeats 800000 in
theorem arch (hP : AutomorphicCohomology.CuspFormPurity) (hL : AutomorphicCohomology.TemperedPrincipalSeriesCochains) (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) {Pi : Cusp E (Fin (n + 1))} (hw : Pi.Wt l.a) :
    ∃ Zs y, u.d.cor Zs (Pi.twAbs ((l.ex : ℂ) / 2)) ∧ y ≠ 0 ∧ ∀ p, u.i y p ∈ Zs := by
  have cor : u.d.cor (u.d.Zs (Pi.twAbs ((l.ex : ℂ) / 2))) (Pi.twAbs ((l.ex : ℂ) / 2)) := ⟨triv_arch hw, rfl⟩
  have hZ := (u.spectralCorrespondence₂.irr _ _ cor).1
  obtain ⟨X, T, T0⟩ := LocallySymmetricDeRham.CommutingSl2Cochains.exJ u.groupStructure₃ hZ
  have o := LocallySymmetricDeRham.CommutingSl2Cochains.isArchComponent_of_ne_zero T0
  choose Y oY hx hC using fun i => fac hP hL u hw cor o i
  have iso := fun i => (oY i).elim fun T' h => AutomorphicCohomology.HalfSumEmbeddings.iso_of X i (Y i) h.1 h.2
  obtain ⟨x, hx1, x0, hsm⟩ := nvp _ _ _ _ _ (fun _ => complexGLSymmetricSpace (n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (n + 1) _) _ u.c X Y (ArchimedeanProductCochain.irr X)
    (fun i => ArchimedeanProductCochain.irr (Y i)) iso hx
  obtain ⟨y, y0, hy⟩ := AutomorphicCohomology.HarmonicModuleWeights.trans_H u.harm u.groupStructure₃ hZ T T0 hx1 x0 hsm fun p =>
    Sym.pi_casimirActsByScalar _ (-1) _ (generalLinearSymmetricSpace_sign (n + 1) _) (ur X) (fun i => (u.c i).cas) (fun i => isotypic_casimir_eigenvalue _ _ _ _ (complexGLSymmetricSpace (n + 1)) (Y i) _ _ (hC i) (iso i)) _ (hsm p)
  exact ⟨_, y, cor, y0, hy⟩
end ArtinGaloisProofs.ArchimedeanPlaceParameters
namespace ArtinGalois.ArchimedeanStandardDatum
theorem archN_holds : ArtinGalois.ArchimedeanStandardDatum.ArchimedeanStatementTotallyComplex := fun hP hL E _ _ n _ _ l u Pi hw => ArtinGaloisProofs.ArchimedeanPlaceParameters.arch hP hL u hw
end ArtinGalois.ArchimedeanStandardDatum
