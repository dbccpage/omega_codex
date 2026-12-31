import Gln.Functoriality.Statements.ArchimedeanExactness.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.ArchParameterSumRegrouping
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
theorem sum_bind {α M : Type} (A : Multiset α) (g : α → Multiset M) :
    ∑ i : Fin A.toList.length, g A.toList[i.1] = A.bind g := by
  rw [Fin.sum_univ_fun_getElem A.toList g, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
  rfl
theorem tenC_bind_left {α : Type} (A : Multiset α) (f : α → ComplexParameter₄) (ψ : ComplexParameter₄) :
    tensorComplexParameter₂ (A.bind f) ψ = A.bind fun a => tensorComplexParameter₂ (f a) ψ := Multiset.bind_assoc
theorem tensorComplexParameter_add_right (φ ψ χ : ComplexParameter₄) : tensorComplexParameter₂ φ (ψ + χ) = tensorComplexParameter₂ φ ψ + tensorComplexParameter₂ φ χ := by
  simp [tensorComplexParameter₂, Multiset.bind_add]
theorem tensorComplexParameter_zero_right (φ : ComplexParameter₄) : tensorComplexParameter₂ φ 0 = 0 := by simp [tensorComplexParameter₂]
theorem tenC_bind_right {α : Type} (φ : ComplexParameter₄) (A : Multiset α) (f : α → ComplexParameter₄) :
    tensorComplexParameter₂ φ (A.bind f) = A.bind fun a => tensorComplexParameter₂ φ (f a) := by
  induction A using Multiset.induction_on with
  | empty => simp [tensorComplexParameter_zero_right]
  | cons a A ih => simp [tensorComplexParameter_add_right, ih]
theorem tenC_sum_right₂ {α : Type} (φ : ComplexParameter₄) (S : Finset α) (f : α → ComplexParameter₄) :
    tensorComplexParameter₂ φ (∑ x ∈ S, f x) = ∑ x ∈ S, tensorComplexParameter₂ φ (f x) := by
  induction S using Finset.induction_on with
  | empty => simp [tensorComplexParameter_zero_right]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorComplexParameter_add_right, ih]
theorem weilInductionComplexReal_bind {α : Type} (A : Multiset α) (f : α → ComplexParameter₄) :
    weilInductionComplexReal (A.bind f) = A.bind fun a => weilInductionComplexReal (f a) := Multiset.bind_assoc
theorem tensorComplexParameter_singleton (φ : ComplexParameter₄) (c : ℤ × ℂ) : tensorComplexParameter₂ φ {c} = φ.map (· + c) := by simp [tensorComplexParameter₂]
theorem tenC_singleton_left (ψ : ComplexParameter₄) (c : ℤ × ℂ) : tensorComplexParameter₂ {c} ψ = ψ.map (c + ·) := by simp [tensorComplexParameter₂]
theorem tenC_singleton_comm (ψ : ComplexParameter₄) (c : ℤ × ℂ) : tensorComplexParameter₂ {c} ψ = tensorComplexParameter₂ ψ {c} := by
  rw [tensorComplexParameter_singleton, tenC_singleton_left]
  exact Multiset.map_congr rfl fun a _ => add_comm _ _
theorem realCharacterParameter_mul_I (e : ℕ) (t : ℝ) : realCharacterParameter e (t * I) = {(.inl (decide (Odd e), t), 0)} := by simp [realCharacterParameter]
section
set_option linter.unusedSectionVars false
variable {F K : Fld} [NumberField F] [NumberField K]
def sg (h : F ≤ K) (v : CP F) (w : CP K) : K →+* ℂ :=
  if w.1.embedding.comp (incl h) = v.1.embedding then w.1.embedding else AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ w.1.embedding
theorem mk_embeddingOver (h : F ≤ K) (v : CP F) (w : CP K) : InfinitePlace.mk (sg h v w) = w.1 := by
  unfold sg
  split_ifs with c
  · exact InfinitePlace.mk_embedding _
  · exact (InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding _)
theorem sg_comp_incl_eq_embedding (h : F ≤ K) {v : CP F} {w : CP K} (hw : w.1.comap (incl h) = v.1) :
    (sg h v w).comp (incl h) = v.1.embedding := by
  unfold sg
  split_ifs with c
  · exact c
  · have e : InfinitePlace.mk (w.1.embedding.comp (incl h)) = InfinitePlace.mk v.1.embedding := by
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, InfinitePlace.mk_embedding, hw]
    rcases InfinitePlace.mk_eq_iff.1 e with e | e
    · exact absurd e c
    · exact e
theorem not_real_of_over (h : F ≤ K) {v : CP F} {t : K →+* ℂ} (ht : t.comp (incl h) = v.1.embedding) :
    ¬ (InfinitePlace.mk t).IsReal := fun r => by
  have r' := InfinitePlace.isReal_mk_iff.1 r
  have : ComplexEmbedding.IsReal v.1.embedding := ht ▸ r'.comp _
  exact (InfinitePlace.isComplex_iff.1 v.2) this
theorem sum_emb {M : Type} [AddCommMonoid M] (h : F ≤ K) (v : CP F) (f : (K →+* ℂ) → M) :
    ∑ t : K →+* ℂ with t.comp (incl h) = v.1.embedding, f t =
      ∑ w : CP K with w.1.comap (incl h) = v.1, f (sg h v w) := by
  symm
  refine Finset.sum_bij (fun w _ => sg h v w) (fun w m => ?_) (fun w _ w' _ e => ?_) (fun t m => ?_) fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, sg_comp_incl_eq_embedding h (Finset.mem_filter.1 m).2⟩
  · exact Subtype.ext (by rw [← mk_embeddingOver h v w, ← mk_embeddingOver h v w', e])
  · have ht := (Finset.mem_filter.1 m).2
    have nr := not_real_of_over h ht
    refine ⟨⟨_, InfinitePlace.not_isReal_iff_isComplex.1 nr⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · show (InfinitePlace.mk t).comap (incl h) = v.1
      rw [InfinitePlace.comap_mk, ht, InfinitePlace.mk_embedding]
    · unfold sg
      rcases InfinitePlace.embedding_mk_eq t with e | e
      · simp only [e, ht, if_true]
      · have nv : ¬ (ComplexEmbedding.conjugate v.1.embedding = v.1.embedding) := InfinitePlace.isComplex_iff.1 v.2
        have c : ¬ ((InfinitePlace.mk t).embedding.comp (incl h) = v.1.embedding) := by
          rw [e]; intro c; exact nv ((congrArg ComplexEmbedding.conjugate ht.symm).trans c)
        simp only [if_neg c]
        rw [e]
        exact RingHom.ext fun x => by simp [AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄]
theorem embeddingParameter_embeddingOver (h : F ≤ K) (v : CP F) (w : CP K) {n : ℕ} (π : Cusp K (Fin n)) :
    π.parameterAtEmbedding (sg h v w) = if w.1.embedding.comp (incl h) = v.1.embedding then π.parC w else cjC (π.parC w) := by
  unfold sg
  split_ifs with c
  · exact BaseChangeAndInduction.Ar.embeddingParam_embedding₂ π w
  · exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj_complex π w
theorem atEm_one (π : CF K) (τ : K →+* ℂ) : AdmissibleField.In.atEm (AdmissibleField.In.isobaricFamily {π}) τ = π.f.parameterAtEmbedding τ := by
  simp only [AdmissibleField.In.atEm, AdmissibleField.In.isobaricFamily, Cusp.parameterAtEmbedding, realParameterOfSum, coI, Multiset.singleton_bind, AdmissibleField.In.cjC]
theorem incl_self (t : F →+* ℂ) : t.comp (incl (le_refl F)) = t := RingHom.ext fun _ => rfl
theorem comap_self (w : InfinitePlace F) : w.comap (incl (le_refl F)) = w := by
  exact Subtype.ext (by ext x; rfl)
theorem pairRealParameter_pairFamily {A M : Isob F} (uA : AutomorphicTensorProduct.Unit A) (uM : AutomorphicTensorProduct.Unit M) (v : RP F) (j) :
    PhR (TotallyRealFunctoriality.RealPlaceInduction.pF A M uA uM j) v = tensorRealParameter₂ (A.toList[j.1.1].f.parR v) (M.toList[j.2.1].f.parR v) := by
  show ∑ w : RP F with w.1.comap (incl (le_refl F)) = v.1, _ + ∑ w : CP F with w.1.comap (incl (le_refl F)) = v.1, _ = _
  have f1 : (Finset.univ.filter fun w : RP F => w.1.comap (incl (le_refl F)) = v.1) = {v} := by
    ext w
    simp [comap_self, Subtype.ext_iff]
  have f2 : (Finset.univ.filter fun w : CP F => w.1.comap (incl (le_refl F)) = v.1) = ∅ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, comap_self, Finset.notMem_empty, iff_false]
    intro e
    exact InfinitePlace.not_isReal_iff_isComplex.2 w.2 (e ▸ v.2)
  rw [f1, f2, Finset.sum_singleton, Finset.sum_empty, add_zero]
  rfl
theorem pairComplexParameter_pairFamily {A M : Isob F} (uA : AutomorphicTensorProduct.Unit A) (uM : AutomorphicTensorProduct.Unit M) (v : CP F) (j) :
    PairComplexParameter (TotallyRealFunctoriality.RealPlaceInduction.pF A M uA uM j) v = tensorComplexParameter₂ (A.toList[j.1.1].f.parC v) (M.toList[j.2.1].f.parC v) := by
  show ∑ t : F →+* ℂ with t.comp (incl (le_refl F)) = v.1.embedding, _ = _
  have f1 : (Finset.univ.filter fun t : F →+* ℂ => t.comp (incl (le_refl F)) = v.1.embedding) = {v.1.embedding} := by
    ext t
    simp [incl_self]
  rw [f1, Finset.sum_singleton]
  exact congrArg₂ tensorComplexParameter₂ (BaseChangeAndInduction.Ar.embeddingParam_embedding₂ _ v) (BaseChangeAndInduction.Ar.embeddingParam_embedding₂ _ v)
theorem sum_pairRealParameter_pairFamily {A M : Isob F} (uA : AutomorphicTensorProduct.Unit A) (uM : AutomorphicTensorProduct.Unit M) (v : RP F) :
    ∑ j, PhR (TotallyRealFunctoriality.RealPlaceInduction.pF A M uA uM j) v = tensorRealParameter₂ (realParameterOfSum A v) (realParameterOfSum M v) := by
  simp only [pairRealParameter_pairFamily]
  rw [Fintype.sum_prod_type]
  have e1 : ∀ i : Fin A.toList.length, ∑ y : Fin M.toList.length, tensorRealParameter₂ (A.toList[i.1].f.parR v) (M.toList[y.1].f.parR v) =
      tensorRealParameter₂ (A.toList[i.1].f.parR v) (realParameterOfSum M v) := fun i =>
    (sum_bind M fun m => tensorRealParameter₂ (A.toList[i.1].f.parR v) (m.f.parR v)).trans
      (SymmetricPowerDeduction.Loc.tensorParameter_bind (l := locR) (A.toList[i.1].f.parR v) M fun m => m.f.parR v).symm
  refine (Finset.sum_congr rfl fun i _ => e1 i).trans ?_
  exact (sum_bind A fun a => tensorRealParameter₂ (a.f.parR v) (realParameterOfSum M v)).trans
    (SymmetricPowerDeduction.Loc.bind_tensorParameter (l := locR) (realParameterOfSum M v) A fun a => a.f.parR v).symm
theorem sum_pairComplexParameter_pairFamily {A M : Isob F} (uA : AutomorphicTensorProduct.Unit A) (uM : AutomorphicTensorProduct.Unit M) (v : CP F) :
    ∑ j, PairComplexParameter (TotallyRealFunctoriality.RealPlaceInduction.pF A M uA uM j) v = tensorComplexParameter₂ (coI A v) (coI M v) := by
  simp only [pairComplexParameter_pairFamily]
  rw [Fintype.sum_prod_type]
  have e1 : ∀ i : Fin A.toList.length, ∑ y : Fin M.toList.length, tensorComplexParameter₂ (A.toList[i.1].f.parC v) (M.toList[y.1].f.parC v) =
      tensorComplexParameter₂ (A.toList[i.1].f.parC v) (coI M v) := fun i =>
    (sum_bind M fun m => tensorComplexParameter₂ (A.toList[i.1].f.parC v) (m.f.parC v)).trans
      (tenC_bind_right (A.toList[i.1].f.parC v) M fun m => m.f.parC v).symm
  refine (Finset.sum_congr rfl fun i _ => e1 i).trans ?_
  exact (sum_bind A fun a => tensorComplexParameter₂ (a.f.parC v) (coI M v)).trans
    (tenC_bind_left A (fun a => a.f.parC v) (coI M v)).symm
theorem sum_pairRealParameter_extension (h : F ≤ K) {A' : Isob K} {μ : CF K} (uA : AutomorphicTensorProduct.Unit A') (uμ : μ.f.Unitary) (v : RP F) :
    ∑ i, PhR (TotallyRealFunctoriality.RealPlaceInduction.pK h A' μ uA uμ i) v =
      ∑ w : RP K with w.1.comap (incl h) = v.1, tensorRealParameter₂ (realParameterOfSum A' w) (μ.f.parR w) +
      ∑ w : CP K with w.1.comap (incl h) = v.1, weilInductionComplexReal (tensorComplexParameter₂ (coI A' w) (μ.f.parC w)) := by
  have e : ∀ i, PhR (TotallyRealFunctoriality.RealPlaceInduction.pK h A' μ uA uμ i) v =
      ∑ w : RP K with w.1.comap (incl h) = v.1, tensorRealParameter₂ (A'.toList[i.1].f.parR w) (μ.f.parR w) +
      ∑ w : CP K with w.1.comap (incl h) = v.1, weilInductionComplexReal (tensorComplexParameter₂ (A'.toList[i.1].f.parC w) (μ.f.parC w)) := fun i => rfl
  simp only [e, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact (sum_bind A' fun a => tensorRealParameter₂ (a.f.parR w) (μ.f.parR w)).trans
      (SymmetricPowerDeduction.Loc.bind_tensorParameter (l := locR) (μ.f.parR w) A' fun a => a.f.parR w).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine (sum_bind A' fun a => weilInductionComplexReal (tensorComplexParameter₂ (a.f.parC w) (μ.f.parC w))).trans ?_
    rw [← weilInductionComplexReal_bind, ← tenC_bind_left]
    rfl
theorem sum_pairComplexParameter_extension (h : F ≤ K) {A' : Isob K} {μ : CF K} (uA : AutomorphicTensorProduct.Unit A') (uμ : μ.f.Unitary) (v : CP F) :
    ∑ i, PairComplexParameter (TotallyRealFunctoriality.RealPlaceInduction.pK h A' μ uA uμ i) v =
      ∑ w : CP K with w.1.comap (incl h) = v.1,
        if w.1.embedding.comp (incl h) = v.1.embedding then tensorComplexParameter₂ (coI A' w) (μ.f.parC w)
          else tensorComplexParameter₂ (cjC (coI A' w)) (cjC (μ.f.parC w)) := by
  have e : ∀ i, PairComplexParameter (TotallyRealFunctoriality.RealPlaceInduction.pK h A' μ uA uμ i) v =
      ∑ t : K →+* ℂ with t.comp (incl h) = v.1.embedding, tensorComplexParameter₂ (A'.toList[i.1].f.parameterAtEmbedding t) (μ.f.parameterAtEmbedding t) := fun i => rfl
  simp only [e]
  rw [Finset.sum_comm, sum_emb h v]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine (sum_bind A' fun a => tensorComplexParameter₂ (a.f.parameterAtEmbedding (sg h v w)) (μ.f.parameterAtEmbedding (sg h v w))).trans ?_
  rw [← tenC_bind_left]
  simp only [embeddingParameter_embeddingOver]
  split_ifs with c
  · rfl
  · congr 1
    simp only [cjC, coI, Multiset.map_bind]
end
end ArchimedeanWeilGroup.ArchParameterSumRegrouping
end
