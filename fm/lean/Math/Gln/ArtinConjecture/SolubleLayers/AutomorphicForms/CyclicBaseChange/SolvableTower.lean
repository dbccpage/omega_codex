import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.CyclicStep
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ConductorBounds.IsobaricSums
open NumberField Filter
namespace ArtinSoluble.X.CyclicBaseChange₂.Tower

open IntermediateField in
theorem isTower (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K] [Group.IsSolvable (K ≃ₐ[F] K)] : SolubleTowers.IsTower F K := by
  have : Finite (IntermediateField F K) := .of_equiv _ IsGalois.intermediateFieldEquivSubgroup.symm.toEquiv
  unfold SolubleTowers.IsTower
  induction (⊥ : IntermediateField F K) using WellFoundedGT.induction with | _ E ih =>
  cases subsingleton_or_nontrivial (K ≃ₐ[E] K)
  · rw [finrank_eq_one_iff_eq_top.1 ((IsGalois.card_aut_eq_finrank E K).symm.trans Nat.card_unique)]
  have := solvable_of_surjective (f := E.fixingSubgroupEquiv.toMonoidHom) E.fixingSubgroupEquiv.surjective
  have : Nontrivial (Abelianization (K ≃ₐ[E] K)) := QuotientGroup.nontrivial_iff.2 (Group.IsSolvable.commutator_lt_top_of_nontrivial _).ne
  obtain ⟨M, c⟩ := IsCoatomic.exists_coatom (Subgroup (Abelianization (K ≃ₐ[E] K)))
  have := QuotientGroup.nontrivial_iff.2 c.1
  have := (QuotientGroup.comapMk'OrderIso M |>.isSimpleOrder_iff (β := Set.Ici M)).2 (Set.isSimpleOrder_Ici_iff_isCoatom.2 c)
  have : IsSimpleGroup (_ ⧸ M) := ⟨fun H _ => eq_bot_or_eq_top H⟩
  obtain ⟨L, gal, pr⟩ : ∃ L : IntermediateField E K, IsGalois E L ∧ (Module.finrank E L).Prime := ⟨fixedField (M.comap Abelianization.of), inferInstance, by
    rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField, M.index_comap_of_surjective (f := Abelianization.of) QuotientGroup.mk_surjective]
    exact IsSimpleGroup.prime_card⟩
  have le : E ≤ L.restrictScalars F := fun x m => L.algebraMap_mem ⟨x, m⟩
  exact .head ⟨le, gal, pr⟩ (ih _ (le.lt_of_not_ge fun h => pr.ne_one (IntermediateField.finrank_eq_one_iff.2 (bot_unique fun x m => ⟨⟨x, h m⟩, rfl⟩))))

open AutomorphicTensorProduct CharactersWithLocalConditions
open BaseChangeAndInduction (isobaricInfinitesimalCharacter)
variable {k K : Fld} [NumberField k] [NumberField K] {A : Isob k} {A' : Isob K} {h : k ≤ K}

theorem exists_exact {n} {k K : Fld} (t : SolubleTowers.PrimeCyclicTowerLe n k K) : ∀ [NumberField k] [NumberField K] (h : k ≤ K) (A : Isob k), CyclicBaseChange.C.TCx k → AutomorphicTensorProduct.Unit A →
    ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC h A A' ∧ TotallyRealFunctoriality.IsWeilRestriction A A' ∧ ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (AutomorphicRepresentationsGL.incl h)) := by
  have l := ArtinGalois.EJ.jLent_holds.2.1
  induction t with
  | refl n k =>
    intro _ _ h A _ u
    refine ⟨A, u, .of_forall fun w => by rw [((AutomorphicTensorProduct.splitF k k k le_rfl le_rfl).2.2.2.1 w).1, BaseChangeAndInduction.LocalBaseChange₃.fd_refl w]; simp, fun P hP => funext fun g => ?_, fun _ => rfl⟩
    by_cases m : g ∈ (PolarisedDeformation.pt k P hP).W <;> simp [WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, m]
    exact LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_eq_zero_of_not_mem _ m
  | step n k k' K d s σ η C t hd ih =>
    intro _ _ h A tc u
    have le := (SolubleTowers.twF.1 _ _ _ t).1
    have tc' := CyclicBaseChange.C.SolubleTransferFields.upC _ _ le inferInstance tc
    obtain ⟨B, uB, wB, rB, iB⟩ := ih le A tc u
    obtain ⟨A', u', w⟩ := SolubleTowers.N.FiniteQuotientAverages.exists_unitary_weakBaseChange₂ l.inn (l.ac k' K d s σ η C hd tc').2.1 B uB
    have inf := CyclicBaseChange.C.infCharCompatibility_of_arthurClozel CyclicBaseChange.C.SolubleTransferFields.upC l.inn (ClosedImplications.SO.M.infO ModusPonensForm.ga1) (ClosedImplications.AutomorphicImplications.C.auxiliary_case_of_hypotheses ModusPonensForm.ga1 CyclicBaseChange.C.centralCharacter_aux_statement) SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF
    refine ⟨A', u', BaseChangeAndInduction.weakBaseChange_trans₃ wB w, fun P hP => funext fun g => ?_, fun φ => ((inf k' K d s σ η C hd tc' B A' uB u').1 w φ).trans (iB _)⟩
    rw [restriction_of_weakBaseChange C hd ((CyclicBaseChange.C.SolubleTransferFields.totallyComplex_iff_isTotallyComplex k').1 tc') uB u' w P hP, rB P hP]
    by_cases m : g ∈ (PolarisedDeformation.pt K P hP).W; swap; simp [WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, m]
    have : g ∈ (PolarisedDeformation.pt k' P hP).W := ((LocalCoefficients.Loc.WeilGroupRankOne.weil.sub (PolarisedDeformation.pt k' P hP) (PolarisedDeformation.pt K P hP) ⟨C.le, rfl⟩).1.le m).1
    simp [WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, m, this]

variable (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A')
include u u'

open LocalLanglandsCorrespondence.ParameterRestrictionInduction₂ WeilDeligneTheory in
theorem par_fin (e : TotallyRealFunctoriality.IsWeilRestriction A A') {v w} (o : und h w = v) : LocalLanglandsCorrespondence.isobaricParamAtPlace A' w = AutomorphicRepresentationsGL.resP _ _ (mv (ptV k v) (ptV K w)) (LocalLanglandsCorrespondence.isobaricParamAtPlace A v) := by
  have l := ArtinGalois.EJ.jLent_holds.2.1
  have q := LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator (BaseChangeAndInduction.mem_placesOver₆.2 o)
  exact par_eq LocalLanglandsCorrespondence.exP (smooth_parI (LocalLanglandsCorrespondence.uniP_of_in l.inn) l.auxiliaryHypotheses₃.sch u' w) (smooth_parameter_restrict (smooth_parI (LocalLanglandsCorrespondence.uniP_of_in l.inn) l.auxiliaryHypotheses₃.sch u v))
    ((TotallyRealModularity.QuadraticExtensionCharacter.bcw l.auxiliaryHypotheses₃.sch LocalLanglandsCorrespondence.M.rt e (BaseChangeAndInduction.mem_placesOver₆.2 o)).trans ((LocalLanglandsCorrespondence.parameterRestrictionInduction_holds _ _ _ q.1 q.2 q.3).1 _).1.symm)

omit u u' in
theorem archimedeanParameter_conjugate [IsTotallyComplex k] {n} (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (φ) : π.parameterAtEmbedding (ComplexEmbedding.conjugate φ) = (π.parameterAtEmbedding φ).map fun a => (-a.1, a.2) := by
  have ne : ComplexEmbedding.conjugate φ ≠ φ := IsTotallyComplex.complexEmbedding_not_isReal φ
  have := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (.mk φ))
  rcases InfinitePlace.embedding_mk_eq φ with e | e <;> simp [AutomorphicRepresentationsGL.Cusp.parameterAtEmbedding, this, e, ne, ne.symm]

theorem par_inf [IsTotallyComplex k] [IsTotallyComplex K] (e : ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (AutomorphicRepresentationsGL.incl h))) (φ) :
    A'.bind (·.f.parameterAtEmbedding φ) = A.bind (·.f.parameterAtEmbedding (φ.comp (AutomorphicRepresentationsGL.incl h))) := by
  have key {k : Fld} [NumberField k] [IsTotallyComplex k] {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (φ) : (∀ x ∈ A.bind (·.f.parameterAtEmbedding φ), |x.2.re| < 1 / 2) ∧
      AutomorphicRepresentationsGL.pz (A.bind (·.f.parameterAtEmbedding φ)) = isobaricInfinitesimalCharacter A φ ∧ AutomorphicRepresentationsGL.antiholomorphicExponents (A.bind (·.f.parameterAtEmbedding φ)) = isobaricInfinitesimalCharacter A (ComplexEmbedding.conjugate φ) := by
    refine ⟨fun x m => ?_, by simp [isobaricInfinitesimalCharacter, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, archimedeanParameter_conjugate, AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_bind, neg_div, sub_eq_add_neg]⟩
    obtain ⟨ρ, mρ, m⟩ := Multiset.mem_bind.1 m
    have sm (w) := (RankinSelbergTheory.Main.ms k _ ρ.f ρ.2 (u ρ mρ)).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq _ _ _).2 rfl)
    rw [AutomorphicRepresentationsGL.Cusp.parameterAtEmbedding, dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))] at m
    split_ifs at m
    · exact sm _ x m
    · obtain ⟨y, q, rfl⟩ := Multiset.mem_map.1 m; exact sm _ y q
  obtain ⟨a, b, c⟩ := key u' φ
  obtain ⟨a', b', c'⟩ := key u (φ.comp (AutomorphicRepresentationsGL.incl h))
  exact CyclicBaseChange.C.pQ.1 _ _ (fun x m => (Multiset.mem_add.1 m).elim (a x) (a' x)) (by rw [b, b', e]) (by rw [c, c', e]; rfl)

end ArtinSoluble.X.CyclicBaseChange₂.Tower
