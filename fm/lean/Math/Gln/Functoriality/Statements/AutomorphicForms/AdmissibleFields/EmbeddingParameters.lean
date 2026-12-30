import Gln.Functoriality.Statements.Statements.AdmissibleFields.TemperedInfinitePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.ParameterPairs
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.TateFactorOrders
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.ArchimedeanSeparation
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField.SatakeParameterBounds
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open TotallyRealFunctoriality (coI)
open CyclicBaseChange (projectionDatum)
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
theorem pairCount_mono_left {X X' : Multiset (ℤ × ℂ)} (Y : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) (h : X ≤ X') : projectionDatum X Y c ≤ projectionDatum X' Y c := by
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [CyclicBaseChange.ParameterPairCount.prs_add_left]; exact Nat.le_add_right _ _
theorem pairCount_mono_right (X : Multiset (ℤ × ℂ)) {Y Y' : Multiset (ℤ × ℂ)} (c : ℤ × ℂ) (h : Y ≤ Y') : projectionDatum X Y c ≤ projectionDatum X Y' c := by
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [CyclicBaseChange.ParameterPairCount.prs_add_right]; exact Nat.le_add_right _ _
def neg1st (a : ℤ × ℂ) : ℤ × ℂ := (-a.1, a.2)
theorem neg1st_inj : Function.Injective neg1st := fun a b e => by
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [neg1st, neg_inj] at e1 e2
  exact Prod.ext e1 e2
theorem negFst_eq_map (X : Multiset (ℤ × ℂ)) : negateWeights₃ X = X.map neg1st := rfl
theorem pairCount_negFst_invariant (X Y : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) : projectionDatum (negateWeights₃ X) (negateWeights₃ Y) (neg1st c) = projectionDatum X Y c :=
  CyclicBaseChange.ParameterPairCount.prs_map_of_injective neg1st neg1st neg1st (fun x y => Prod.ext (by simp [neg1st]; ring) (by simp [neg1st])) neg1st_inj c
theorem count_negFst (X : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) : (negateWeights₃ X).count (neg1st c) = X.count c :=
  Multiset.count_map_eq_count' _ _ neg1st_inj _
theorem negFst_add (X Y : Multiset (ℤ × ℂ)) : negateWeights₃ (X + Y) = negateWeights₃ X + negateWeights₃ Y := Multiset.map_add _ _ _
section emb
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem embeddingParameter_add (A B : Isob k) (τ : k →+* ℂ) : pE (A + B) τ = pE A τ + pE B τ := by simp [pE]
theorem embeddingParameter_zero (τ : k →+* ℂ) : pE (0 : Isob k) τ = 0 := by simp [pE]
theorem embeddingParameter_sum {ι : Type} (S : Finset ι) (Y : ι → Isob k) (τ : k →+* ℂ) : pE (∑ i ∈ S, Y i) τ = ∑ i ∈ S, pE (Y i) τ := by
  induction S using Finset.induction_on with
  | empty => simp [pE]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, embeddingParameter_add, ih]
theorem embeddingParameter_bind {ι : Type} (M : Multiset ι) (f : ι → Isob k) (τ : k →+* ℂ) : pE (M.bind f) τ = M.bind fun i => pE (f i) τ := by
  simp only [pE, Multiset.bind_assoc]
theorem embeddingParameter_singleton (a : CF k) (τ : k →+* ℂ) : pE {a} τ = a.f.parameterAtEmbedding τ := by simp [pE]
theorem le_embeddingParameter_of_mem {a : CF k} {A : Isob k} (m : a ∈ A) (τ : k →+* ℂ) : a.f.parameterAtEmbedding τ ≤ pE A τ := by
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem m
  simp [pE]
theorem embeddingParameter_mono {A B : Isob k} (h : A ≤ B) (τ : k →+* ℂ) : pE A τ ≤ pE B τ := by
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [embeddingParameter_add]; exact Multiset.le_add_right _ _
end emb
section tc
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k] [IsTotallyComplex k']
theorem embeddingParameter_eq_ite (A : Isob k) (τ : k →+* ℂ) :
    pE A τ = if τ = (wOf τ).1.embedding then coI A (wOf τ) else negateWeights₃ (coI A (wOf τ)) := by
  simp only [pE, coI, BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ _ τ (wOf τ) rfl]
  split_ifs
  · rfl
  · simp only [negateWeights₃, Multiset.map_bind]
theorem embeddingParameter_conjugate (A : Isob k) (τ : k →+* ℂ) : pE A (ComplexEmbedding.conjugate τ) = negateWeights₃ (pE A τ) := by
  simp only [pE, BaseChangeAndInduction.Ar.embeddingParam_conjugate₂, negateWeights₃, Multiset.map_bind]
theorem atEm_eq (A : Isob k) (τ : k →+* ℂ) : atEm (isobaricFamily A) τ = pE A τ := by
  have hc : ¬ (InfinitePlace.mk τ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  rw [embeddingParameter_eq_ite, atEm, dif_neg hc]
  rfl
theorem embeddingParameter_place_embedding (A : Isob k) (w : CP k) : pE A w.1.embedding = coI A w := by
  simp only [pE, coI, BaseChangeAndInduction.Ar.embeddingParam_embedding₂]
theorem embeddingParameter_restrict (h : k ≤ k') {A : Isob k} {A' : Isob k'} (r : ResInf h (isobaricFamily A) (isobaricFamily A')) (τ : k' →+* ℂ) :
    pE A' τ = pE A (τ.comp (incl h)) := by
  have e0 : pE A' (wOf τ).1.embedding = pE A ((wOf τ).1.embedding.comp (incl h)) := by
    rw [embeddingParameter_place_embedding, ← atEm_eq]; exact r.2 (wOf τ)
  rcases InfinitePlace.embedding_mk_eq τ with e | e
  · have e' : (wOf τ).1.embedding = τ := e
    rwa [e'] at e0
  · have e' : (wOf τ).1.embedding = ComplexEmbedding.conjugate τ := e
    rw [e'] at e0
    have c2 : (ComplexEmbedding.conjugate τ).comp (incl h) = ComplexEmbedding.conjugate (τ.comp (incl h)) := rfl
    rw [c2, embeddingParameter_conjugate, embeddingParameter_conjugate] at e0
    have := congrArg negateWeights₃ e0
    simpa [negateWeights₃, Multiset.map_map, Function.comp_def, neg1st] using this
end tc
section tw
variable {k : Fld} [NumberField k]
theorem complexParameter_twist₅ (χ : Hecke k) (A : Isob k) (w : CP k) (l : ℤ) (u : ℂ) (h : ∀ y : ℂˣ, (χ.co w y : ℂ) = chC l u y) :
    coI (twI χ A) w = (coI A w).map fun a => (a.1 + l, a.2 + u) := by
  simp only [coI, twI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun a _ => ((LocalHarmonicAnalysis.locAll.2.1 k a.rk a.f).2 w).2.2.1 χ l u fun y => by rw [AutomorphicRepresentationsGL.hecke_det_complexInclusion, h]
theorem complexParameter_absTwist (y : ℝ) (A : Isob k) (w : CP k) : coI (twA y A) w = (coI A w).map fun x => (x.1, x.2 + (y : ℂ)) := by
  simp only [coI, twA, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun a _ => CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalHarmonicAnalysis.locAll.2.1 _ _ _
def shift2 (z : ℂ) (a : ℤ × ℂ) : ℤ × ℂ := (a.1, a.2 + z)
theorem negFst_map_shift (z : ℂ) (X : Multiset (ℤ × ℂ)) : negateWeights₃ (X.map (shift2 z)) = (negateWeights₃ X).map (shift2 z) := by
  simp [negateWeights₃, Multiset.map_map, Function.comp_def, shift2]
variable [IsTotallyComplex k]
theorem embeddingParameter_conj (σ : k ≃+* k) (A : Isob k) (τ : k →+* ℂ) : pE (BaseChangeAndInduction.cjI σ A) (τ.comp σ.toRingHom) = pE A τ := by
  unfold pE BaseChangeAndInduction.cjI
  rw [Multiset.bind_map]
  exact Multiset.bind_congr fun π _ => BaseChangeAndInduction.Ar.embeddingParam_galoisConj LocalHarmonicAnalysis.locAll.2.1 π.f σ τ
theorem embeddingParameter_twist (χ : Hecke k) (A : Isob k) (τ : k →+* ℂ) (t : ℝ)
    (h : ∀ y : ℂˣ, (χ.co (wOf τ) y : ℂ) = chC 0 (t * Complex.I) y) :
    pE (twI χ A) τ = (pE A τ).map (shift2 (t * Complex.I)) := by
  have e := complexParameter_twist₅ χ A (wOf τ) 0 _ h
  simp only [add_zero] at e
  have e' : coI (twI χ A) (wOf τ) = (coI A (wOf τ)).map (shift2 (t * Complex.I)) := e
  rw [embeddingParameter_eq_ite, embeddingParameter_eq_ite, e']
  split_ifs
  · rfl
  · exact negFst_map_shift _ _
theorem embeddingParameter_twist_real (y : ℝ) (A : Isob k) (τ : k →+* ℂ) : pE (twA y A) τ = (pE A τ).map (shift2 (y : ℂ)) := by
  have e' : coI (twA y A) (wOf τ) = (coI A (wOf τ)).map (shift2 (y : ℂ)) := complexParameter_absTwist y A (wOf τ)
  rw [embeddingParameter_eq_ite, embeddingParameter_eq_ite, e']
  split_ifs
  · rfl
  · exact negFst_map_shift _ _
end tw
end AdmissibleField.SatakeParameterBounds
