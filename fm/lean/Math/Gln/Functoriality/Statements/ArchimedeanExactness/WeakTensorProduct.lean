import Gln.Functoriality.Statements.ArchimedeanExactness.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.GlobalIdentity
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.WeakTensorArchExactness
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar
open TotallyRealFunctoriality (realParameterOfSum coI)
open TotallyRealFunctoriality.RealPlaceInduction (pF)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem tensorRealParameter_trivial (φ : RealParameter₃) : tensorRealParameter₂ φ {(.inl (false, 0), 0)} = φ := by
  have e : ∀ a : SymmetricPowerDeduction.RI × ℝ, (({(.inl (false, 0), 0)} : RealParameter₃).bind fun b =>
      (SymmetricPowerDeduction.RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)) = {a} := by
    rintro ⟨⟨c, t⟩ | c, x⟩ <;> simp [SymmetricPowerDeduction.RI.realWeilTensorDecomposition]
  show (φ.bind fun a => ({(.inl (false, 0), 0)} : RealParameter₃).bind fun b =>
      (SymmetricPowerDeduction.RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)) = φ
  simp only [e]
  exact (Multiset.bind_singleton φ id).trans (Multiset.map_id φ)
theorem tensorComplexParameter_trivial (φ : ComplexParameter₄) : tensorComplexParameter₂ φ {(0, 0)} = φ := by
  have e : ∀ a : ℤ × ℂ, a + (0, 0) = a := fun a => add_zero a
  simp only [tensorComplexParameter₂, Multiset.map_singleton, e]
  exact (Multiset.bind_singleton φ id).trans (Multiset.map_id φ)
theorem realParameter_hecke_one (w : RP k) : (cf (Hecke.one k).cusp one_pos).f.parR w = {(.inl (false, 0), 0)} :=
  parR_one LocalHarmonicAnalysis.locAll.2.1 w
theorem complexParameter_hecke_one (w : CP k) : (cf (Hecke.one k).cusp one_pos).f.parC w = {(0, 0)} :=
  complexParam_trivial LocalHarmonicAnalysis.locAll.2.1 w
theorem embeddingParameter_hecke_one (t : k →+* ℂ) : (cf (Hecke.one k).cusp one_pos).f.parameterAtEmbedding t = {(0, 0)} := by
  unfold Cusp.parameterAtEmbedding
  split_ifs
  · rw [realParameter_hecke_one]; simp [restrictRealParameterToComplex]
  · exact complexParameter_hecke_one _
  · rw [complexParameter_hecke_one]; simp
theorem sum_fam {M : Type*} [AddCommMonoid M] (A : Isob k') (g : CF k' → M) :
    ∑ i : Fin A.toList.length, g A.toList[i.1] = (A.map g).sum := by
  rw [Fin.sum_univ_fun_getElem]
  conv_rhs => rw [← Multiset.coe_toList A]
  rw [Multiset.map_coe, Multiset.sum_coe]
theorem sum_toList_prod_eq_sum_map_sum_map {N : Type} [AddCommMonoid N] (A M : Isob k) (g : CF k → CF k → N) :
    ∑ j : Fin A.toList.length × Fin M.toList.length, g A.toList[j.1.1] M.toList[j.2.1] =
      (A.map fun a => (M.map fun m => g a m).sum).sum := by
  rw [Fintype.sum_prod_type, ← sum_fam A]
  exact Finset.sum_congr rfl fun i _ => sum_fam M (g A.toList[i.1])
theorem comap_refl (x : InfinitePlace k) : x.comap (incl (le_refl k)) = x :=
  Subtype.ext (AbsoluteValue.ext fun a => rfl)
theorem filter_realPlace_comap_refl (v : RP k) : (Finset.univ.filter fun w : RP k => w.1.comap (incl (le_refl k)) = v.1) = {v} := by
  ext w; simp [comap_refl, Subtype.ext_iff]
theorem filtRC (v : RP k) : (Finset.univ.filter fun w : CP k => w.1.comap (incl (le_refl k)) = v.1) = ∅ :=
  Finset.filter_eq_empty_iff.2 fun w _ e =>
    InfinitePlace.not_isReal_iff_isComplex.2 w.2 ((comap_refl w.1).symm.trans e ▸ v.2)
theorem filter_real_over_complex_eq_empty (v : CP k) : (Finset.univ.filter fun w : RP k => w.1.comap (incl (le_refl k)) = v.1) = ∅ :=
  Finset.filter_eq_empty_iff.2 fun w _ e =>
    InfinitePlace.not_isReal_iff_isComplex.2 v.2 ((comap_refl w.1).symm.trans e ▸ w.2)
theorem filter_embedding_comp_refl (v : CP k) : (Finset.univ.filter fun t : k →+* ℂ => t.comp (incl (le_refl k)) = v.1.embedding) = {v.1.embedding} := by
  ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; rfl
theorem weilInductionComplexReal_bind (B : Isob k') (f : CF k' → ComplexParameter₄) : weilInductionComplexReal (B.bind f) = (B.map fun a => weilInductionComplexReal (f a)).sum := by
  unfold weilInductionComplexReal; rw [Multiset.bind_assoc]; rfl
theorem sum_real_parameters_family (h : k ≤ k') (B : Isob k') (uB : AutomorphicTensorProduct.Unit B) (v : RP k) :
    ∑ i, PhR (fam h B uB i) v = ∑ w : RP k' with w.1.comap (incl h) = v.1, realParameterOfSum B w +
      ∑ w : CP k' with w.1.comap (incl h) = v.1, weilInductionComplexReal (coI B w) := by
  have e : ∀ i, PhR (fam h B uB i) v = ∑ w : RP k' with w.1.comap (incl h) = v.1, (B.toList[i.1]).f.parR w +
      ∑ w : CP k' with w.1.comap (incl h) = v.1, weilInductionComplexReal ((B.toList[i.1]).f.parC w) := fun i => by
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => ?_) (Finset.sum_congr rfl fun w _ => ?_)
    · exact (congrArg _ (realParameter_hecke_one w)).trans (tensorRealParameter_trivial _)
    · exact congrArg weilInductionComplexReal ((congrArg _ (complexParameter_hecke_one w)).trans (tensorComplexParameter_trivial _))
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => sum_fam B fun a => a.f.parR w
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [sum_fam B fun a => weilInductionComplexReal (a.f.parC w), coI, weilInductionComplexReal_bind]
theorem sum_complex_parameters_family (h : k ≤ k') (B : Isob k') (uB : AutomorphicTensorProduct.Unit B) (v : CP k) :
    ∑ i, PairComplexParameter (fam h B uB i) v = ∑ t : k' →+* ℂ with t.comp (incl h) = v.1.embedding, pE B t := by
  have e : ∀ i, PairComplexParameter (fam h B uB i) v = ∑ t : k' →+* ℂ with t.comp (incl h) = v.1.embedding,
      (B.toList[i.1]).f.parameterAtEmbedding t := fun i =>
    Finset.sum_congr rfl fun t _ => (congrArg _ (embeddingParameter_hecke_one t)).trans (tensorComplexParameter_trivial _)
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => sum_fam B fun a => a.f.parameterAtEmbedding t
theorem pairRealParameter_refl (a b : CF k) (ua ub) (v : RP k) :
    PhR ({K := k, le := le_refl k, a := a, b := b, ua := ua, ub := ub} : UnitaryCuspFormPair k) v = tensorRealParameter₂ (a.f.parR v) (b.f.parR v) := by
  show ∑ w ∈ Finset.univ.filter (fun w : RP k => w.1.comap (incl (le_refl k)) = v.1), tensorRealParameter₂ (a.f.parR w) (b.f.parR w) +
    ∑ w ∈ Finset.univ.filter (fun w : CP k => w.1.comap (incl (le_refl k)) = v.1), weilInductionComplexReal (tensorComplexParameter₂ (a.f.parC w) (b.f.parC w)) = _
  rw [filter_realPlace_comap_refl, filtRC]; simp
theorem pairComplexParameter_refl (a b : CF k) (ua ub) (v : CP k) :
    PairComplexParameter ({K := k, le := le_refl k, a := a, b := b, ua := ua, ub := ub} : UnitaryCuspFormPair k) v = tensorComplexParameter₂ (a.f.parC v) (b.f.parC v) := by
  show ∑ t ∈ Finset.univ.filter (fun t : k →+* ℂ => t.comp (incl (le_refl k)) = v.1.embedding),
    tensorComplexParameter₂ (a.f.parameterAtEmbedding t) (b.f.parameterAtEmbedding t) = _
  rw [filter_embedding_comp_refl, Finset.sum_singleton, embeddingParam_embedding₂, embeddingParam_embedding₂]
theorem tenC_bind_bind {ι κ : Type} (X : Multiset ι) (Z : Multiset κ) (f : ι → ComplexParameter₄) (g : κ → ComplexParameter₄) :
    tensorComplexParameter₂ (X.bind f) (Z.bind g) = X.bind fun π => Z.bind fun π' => tensorComplexParameter₂ (f π) (g π') := by
  simp only [tensorComplexParameter₂, Multiset.bind_assoc, Multiset.map_bind]
  refine congrArg _ (funext fun π => ?_)
  exact Multiset.bind_bind _ _
theorem sum_pairRealParameter_eq_tensor (X Z : Isob k) (uX uZ) (v : RP k) : ∑ j, PhR (pF X Z uX uZ j) v = tensorRealParameter₂ (realParameterOfSum X v) (realParameterOfSum Z v) := by
  have e : ∀ j, PhR (pF X Z uX uZ j) v = tensorRealParameter₂ (X.toList[j.1.1].f.parR v) (Z.toList[j.2.1].f.parR v) :=
    fun j => pairRealParameter_refl _ _ _ _ v
  rw [Finset.sum_congr rfl fun j _ => e j, sum_toList_prod_eq_sum_map_sum_map X Z fun a b => tensorRealParameter₂ (a.f.parR v) (b.f.parR v)]
  exact (TotallyRealFunctoriality.Rx.tensorParam_bind X Z (fun π => π.f.parR v) fun π => π.f.parR v).symm
theorem sum_pairComplexParameter_eq_tensor (X Z : Isob k) (uX uZ) (v : CP k) : ∑ j, PairComplexParameter (pF X Z uX uZ j) v = tensorComplexParameter₂ (coI X v) (coI Z v) := by
  have e : ∀ j, PairComplexParameter (pF X Z uX uZ j) v = tensorComplexParameter₂ (X.toList[j.1.1].f.parC v) (Z.toList[j.2.1].f.parC v) :=
    fun j => pairComplexParameter_refl _ _ _ _ v
  rw [Finset.sum_congr rfl fun j _ => e j, sum_toList_prod_eq_sum_map_sum_map X Z fun a b => tensorComplexParameter₂ (a.f.parC v) (b.f.parC v)]
  exact (tenC_bind_bind X Z (fun π => π.f.parC v) fun π => π.f.parC v).symm
theorem sumEmbeddingParameter_embedding (A : Isob k) (v : CP k) : pE A v.1.embedding = coI A v := by
  unfold pE coI; simp only [embeddingParam_embedding₂]
theorem sum_pairRealParameter_family_refl (B : Isob k) (uB) (v : RP k) : ∑ i, PhR (fam (le_refl k) B uB i) v = realParameterOfSum B v := by
  rw [sum_real_parameters_family, filter_realPlace_comap_refl, filtRC]; simp
theorem sum_pairComplexParameter_family_refl (B : Isob k) (uB) (v : CP k) : ∑ i, PairComplexParameter (fam (le_refl k) B uB i) v = coI B v := by
  rw [sum_complex_parameters_family, filter_embedding_comp_refl, Finset.sum_singleton, sumEmbeddingParameter_embedding]
theorem eventually_eulerFactor_eq_of_weakTensor {X Z B : Isob k} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (uB : AutomorphicTensorProduct.Unit B) (W : IsWeakTensorProduct₂ X Z B) :
    ∀ᶠ v in cofinite, ∏ j, (pF X Z uX uZ j).eul v = ∏ i, (fam (le_refl k) B uB i).eul v := by
  filter_upwards [W] with v e
  have R : ∀ j, (pF X Z uX uZ j).eul v = eulerPolynomial₂ (tens (sat (X.toList[j.1.1].f.loc v)) (sat (Z.toList[j.2.1].f.loc v))) := fun j => by
    show ∏ w ∈ ov (le_refl k) v, Polynomial.expand ℂ (fd (le_refl k) w) _ = _
    rw [placesOver_refl₃, Finset.prod_singleton, BaseChangeAndInduction.Ar.fd_refl, Polynomial.expand_one]
    rfl
  simp only [R]
  rw [TotallyRealFunctoriality.RealPlaceInduction.prod_toList_prod_eq_map_prod X Z fun a b => eulerPolynomial₂ (tens (sat (a.f.loc v)) (sat (b.f.loc v))), fam_eul_refl BaseChangeAndInduction.Main.glob, e, satI,
    TotallyRealFunctoriality.RealPlaceInduction.tens_bind_l, eulerPoly_bind_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rw [satI, TotallyRealFunctoriality.RealPlaceInduction.tens_bind_r, eulerPoly_bind_map]
theorem smallR {φ ψ : RealParameter₃} (h0 : ∀ a ∈ φ, a.2 = 0) (h1 : ∀ a ∈ ψ, |a.2| < 1 / 2) : ∀ a ∈ tensorRealParameter₂ φ ψ, |a.2| < 1 / 2 := fun a ha => by
  obtain ⟨x, hx, ha⟩ := Multiset.mem_bind.1 ha
  obtain ⟨y, hy, ha⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
  simpa [h0 x hx] using h1 y hy
theorem smallC {φ ψ : ComplexParameter₄} (h0 : ∀ a ∈ φ, a.2.re = 0) (h1 : ∀ a ∈ ψ, |a.2.re| < 1 / 2) : ∀ a ∈ tensorComplexParameter₂ φ ψ, |a.2.re| < 1 / 2 := fun a ha => by
  obtain ⟨x, hx, ha⟩ := Multiset.mem_bind.1 ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
  simpa [h0 x hx] using h1 y hy
end ArchimedeanWeilGroup.WeakTensorArchExactness
namespace ArchimedeanWeilGroup
open WeakTensorArchExactness
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar
open TotallyRealFunctoriality (realParameterOfSum coI)
theorem infTen (h : ArchimedeanWeilGroup.WeakLiftArchimedeanExactness) (h5 : ArchimedeanWeilGroup.W5) : AdmissibleField.In.TensorExactAtInfinity₂ := by
  intro k _ X Z B uX uZ uB W
  obtain ⟨G1, G2⟩ := h k _ _ (TotallyRealFunctoriality.RealPlaceInduction.pF X Z uX uZ) (fam (le_refl k) B uB) (eventually_eulerFactor_eq_of_weakTensor uX uZ uB W)
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have g := G1 w
    rw [sum_pairRealParameter_eq_tensor, sum_pairRealParameter_family_refl] at g
    refine (g fun a ha => ?_).symm
    rcases Multiset.mem_add.1 ha with ha | ha
    · exact smallR hw (TotallyRealFunctoriality.RealPlaceInduction.small_re RankinSelbergTheory.Main.ms uZ w) a ha
    · exact TotallyRealFunctoriality.RealPlaceInduction.small_re RankinSelbergTheory.Main.ms uB w a ha
  · have g := G2 w
    rw [sum_pairComplexParameter_eq_tensor, sum_pairComplexParameter_family_refl] at g
    refine (g fun a ha => ?_).symm
    rcases Multiset.mem_add.1 ha with ha | ha
    · exact smallC hw (TotallyRealFunctoriality.RealPlaceInduction.small_co RankinSelbergTheory.Main.ms uZ w) a ha
    · exact TotallyRealFunctoriality.RealPlaceInduction.small_co RankinSelbergTheory.Main.ms uB w a ha
end ArchimedeanWeilGroup
end
