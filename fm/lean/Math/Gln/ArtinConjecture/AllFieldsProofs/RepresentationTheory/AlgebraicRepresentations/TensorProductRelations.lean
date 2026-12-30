import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open NumberField
namespace ArtinAllFieldsLemmas.TensorProductRelations
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosG

section Ten
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d d' : ι → ℕ}

def tensorMatrixFamily (M : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) × (∀ i, Matrix (Fin (d' i)) (Fin (d' i)) ℂ)) :
    Matrix (∀ i, Fin (d i) × Fin (d' i)) (∀ i, Fin (d i) × Fin (d' i)) ℂ :=
  Matrix.of fun p q => ∏ i, M.1 i (p i).1 (q i).1 * M.2 i (p i).2 (q i).2

theorem tensorMatrixFamily_mul (M M' : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) × (∀ i, Matrix (Fin (d' i)) (Fin (d' i)) ℂ)) :
    tensorMatrixFamily (M * M') = tensorMatrixFamily M * tensorMatrixFamily M' := by
  ext p r
  simp only [tensorMatrixFamily, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Matrix.of_apply, Matrix.mul_apply]
  simp_rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

theorem commute_tensorMatrix {M M' : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) × (∀ i, Matrix (Fin (d' i)) (Fin (d' i)) ℂ)}
    (h : Commute M M') : Commute (tensorMatrixFamily M) (tensorMatrixFamily M') := by
  show _ = _
  rw [← tensorMatrixFamily_mul, ← tensorMatrixFamily_mul, h.eq]

theorem tensorMatrix_left_entry (i₀ : ι) (A : Matrix (Fin (d i₀)) (Fin (d i₀)) ℂ) (p q : ∀ i, Fin (d i) × Fin (d' i)) :
    tensorMatrixFamily (d := d) (d' := d') (Pi.mulSingle i₀ A, 1) p q = A (p i₀).1 (q i₀).1 * ((1 : Matrix (Fin (d' i₀)) (Fin (d' i₀)) ℂ) (p i₀).2 (q i₀).2 *
      ∏ i ∈ Finset.univ.erase i₀, (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) (p i).1 (q i).1 * (1 : Matrix (Fin (d' i)) (Fin (d' i)) ℂ) (p i).2 (q i).2) := by
  simp only [tensorMatrixFamily, Matrix.of_apply, Pi.one_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Pi.mulSingle_eq_same, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hi)]

theorem tensorMatrix_right_entry (i₀ : ι) (A : Matrix (Fin (d' i₀)) (Fin (d' i₀)) ℂ) (p q : ∀ i, Fin (d i) × Fin (d' i)) :
    tensorMatrixFamily (d := d) (d' := d') (1, Pi.mulSingle i₀ A) p q = A (p i₀).2 (q i₀).2 * ((1 : Matrix (Fin (d i₀)) (Fin (d i₀)) ℂ) (p i₀).1 (q i₀).1 *
      ∏ i ∈ Finset.univ.erase i₀, (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) (p i).1 (q i).1 * (1 : Matrix (Fin (d' i)) (Fin (d' i)) ℂ) (p i).2 (q i).2) := by
  simp only [tensorMatrixFamily, Matrix.of_apply, Pi.one_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Pi.mulSingle_eq_same]
  rw [Finset.prod_congr rfl (g := fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) (p i).1 (q i).1 * (1 : Matrix (Fin (d' i)) (Fin (d' i)) ℂ) (p i).2 (q i).2)
    fun i hi => by rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hi)]]
  ring

def sl1 (d' : ι → ℕ) (i₀ : ι) : Matrix (Fin (d i₀)) (Fin (d i₀)) ℂ →ₗ[ℂ]
    Matrix (∀ i, Fin (d i) × Fin (d' i)) (∀ i, Fin (d i) × Fin (d' i)) ℂ where
  toFun A := tensorMatrixFamily (Pi.mulSingle i₀ A, 1)
  map_add' A B := by
    ext p q
    simp only [Matrix.add_apply, tensorMatrix_left_entry, add_mul]
  map_smul' c A := by
    ext p q
    simp only [Matrix.smul_apply, tensorMatrix_left_entry, smul_eq_mul, RingHom.id_apply, mul_assoc]

def sl2 (d : ι → ℕ) (i₀ : ι) : Matrix (Fin (d' i₀)) (Fin (d' i₀)) ℂ →ₗ[ℂ]
    Matrix (∀ i, Fin (d i) × Fin (d' i)) (∀ i, Fin (d i) × Fin (d' i)) ℂ where
  toFun A := tensorMatrixFamily (1, Pi.mulSingle i₀ A)
  map_add' A B := by
    ext p q
    simp only [Matrix.add_apply, tensorMatrix_right_entry, add_mul]
  map_smul' c A := by
    ext p q
    simp only [Matrix.smul_apply, tensorMatrix_right_entry, smul_eq_mul, RingHom.id_apply, mul_assoc]

end Ten

theorem glRel_map {n d : ℕ} {m : Type} [Fintype m] [DecidableEq m] (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ)
    (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix m m ℂ) (hφ : ∀ A B, φ (A * B) = φ A * φ B)
    (h : KosA.GlRel (KosD.dE ξ)) : KosA.GlRel fun k l => Matrix.toLin' (φ (KosD.derivElementaryMatrix ξ k l)) := by
  intro k l a b
  have e : KosD.derivElementaryMatrix ξ k l * KosD.derivElementaryMatrix ξ a b - KosD.derivElementaryMatrix ξ a b * KosD.derivElementaryMatrix ξ k l =
      (if l = a then KosD.derivElementaryMatrix ξ k b else 0) - (if b = k then KosD.derivElementaryMatrix ξ a l else 0) := by
    apply Matrix.toLin'.injective
    have e := h k l a b
    simp only [KosD.dE] at e
    simpa only [map_sub, Matrix.toLin'_mul, apply_ite (Matrix.toLin' (R := ℂ) (m := Fin d) (n := Fin d)), map_zero,
      Module.End.mul_eq_comp] using e
  have := congrArg (fun A => Matrix.toLin' (φ A)) e
  simpa only [map_sub, hφ, Matrix.toLin'_mul, apply_ite φ, apply_ite (Matrix.toLin' (R := ℂ) (m := m) (n := m)), map_zero,
      Module.End.mul_eq_comp] using this

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem conj_ne (i j : AutomorphicRepresentationsGL.CP E) : ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) ≠ AutomorphicRepresentationsGL.coE j := by
  intro h
  have e : i = j := by
    apply Subtype.ext
    rw [← InfinitePlace.mk_embedding i.1, ← InfinitePlace.mk_embedding j.1, ← InfinitePlace.mk_conjugate_eq i.1.embedding]
    exact congrArg InfinitePlace.mk h
  subst e
  exact InfinitePlace.isComplex_iff.1 i.2 (ComplexEmbedding.isReal_iff.2 h)

theorem placeEmbedding_injective {i j : AutomorphicRepresentationsGL.CP E} (h : AutomorphicRepresentationsGL.coE i = AutomorphicRepresentationsGL.coE j) : i = j := by
  apply Subtype.ext
  rw [← InfinitePlace.mk_embedding i.1, ← InfinitePlace.mk_embedding j.1]
  exact congrArg InfinitePlace.mk h

theorem cover [IsTotallyComplex E] (τ : E →+* ℂ) :
    ∃ i : AutomorphicRepresentationsGL.CP E, τ = AutomorphicRepresentationsGL.coE i ∨ τ = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) := by
  refine ⟨⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩, ?_⟩
  rcases InfinitePlace.embedding_mk_eq τ with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by show τ = ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding; rw [h]; exact (star_star τ).symm)

theorem lR_left (l : ArtinGalois.RCt.WeightWithModels E N) (i₀ : AutomorphicRepresentationsGL.CP E) (g : GL (Fin N) ℂ) :
    lR l (Pi.mulSingle (AutomorphicRepresentationsGL.coE i₀) g) = sl1 l.d' i₀ (l.ξ i₀ g) := by
  ext p q
  refine Finset.prod_congr rfl fun i _ => ?_
  show _ = (Pi.mulSingle i₀ (l.ξ i₀ g) : ∀ i, Matrix (Fin (l.d i)) (Fin (l.d i)) ℂ) i (p i).1 (q i).1 *
    (1 : Matrix (Fin (l.d' i)) (Fin (l.d' i)) ℂ) (p i).2 (q i).2
  rw [Pi.mulSingle_eq_of_ne (conj_ne i i₀), map_one]
  by_cases h : i = i₀
  · subst h; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne fun e => h (placeEmbedding_injective e), map_one]

theorem lR_right (l : ArtinGalois.RCt.WeightWithModels E N) (i₀ : AutomorphicRepresentationsGL.CP E) (g : GL (Fin N) ℂ) :
    lR l (Pi.mulSingle (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i₀)) g) = sl2 l.d i₀ (l.ξ' i₀ g) := by
  ext p q
  refine Finset.prod_congr rfl fun i _ => ?_
  show _ = (1 : Matrix (Fin (l.d i)) (Fin (l.d i)) ℂ) (p i).1 (q i).1 *
    (Pi.mulSingle i₀ (l.ξ' i₀ g) : ∀ i, Matrix (Fin (l.d' i)) (Fin (l.d' i)) ℂ) i (p i).2 (q i).2
  rw [Pi.mulSingle_eq_of_ne (conj_ne i₀ i).symm, map_one]
  by_cases h : i = i₀
  · subst h; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne fun e => h (placeEmbedding_injective ?_), map_one]
    exact (star_involutive (R := E →+* ℂ)).injective e

theorem Ebm_left (l : ArtinGalois.RCt.WeightWithModels E N) (i₀ : AutomorphicRepresentationsGL.CP E) (k k' : Fin N) :
    Ebm l (AutomorphicRepresentationsGL.coE i₀) k k' = sl1 l.d' i₀ (KosD.derivElementaryMatrix (l.ξ i₀) k k') := by
  ext p q
  simp only [Ebm, Matrix.of_apply, lR_left]
  show deriv (fun s => tensorMatrixFamily _ p q) 0 = tensorMatrixFamily _ p q
  simp only [tensorMatrix_left_entry, KosD.derivElementaryMatrix, Matrix.of_apply, deriv_mul_const_field']

theorem Ebm_right (l : ArtinGalois.RCt.WeightWithModels E N) (i₀ : AutomorphicRepresentationsGL.CP E) (k k' : Fin N) :
    Ebm l (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i₀)) k k' = sl2 l.d i₀ (KosD.derivElementaryMatrix (l.ξ' i₀) k k') := by
  ext p q
  simp only [Ebm, Matrix.of_apply, lR_right]
  show deriv (fun s => tensorMatrixFamily _ p q) 0 = tensorMatrixFamily _ p q
  simp only [tensorMatrix_right_entry, KosD.derivElementaryMatrix, Matrix.of_apply, deriv_mul_const_field']

theorem sl1_mul {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} (d' : ι → ℕ) (i₀ : ι) (A B : Matrix (Fin (d i₀)) (Fin (d i₀)) ℂ) :
    sl1 d' i₀ (A * B) = sl1 d' i₀ A * sl1 d' i₀ B := by
  show tensorMatrixFamily _ = tensorMatrixFamily _ * tensorMatrixFamily _
  rw [← tensorMatrixFamily_mul, Prod.mk_mul_mk, ← Pi.mulSingle_mul, one_mul]

theorem sl2_mul {ι : Type} [Fintype ι] [DecidableEq ι] {d' : ι → ℕ} (d : ι → ℕ) (i₀ : ι) (A B : Matrix (Fin (d' i₀)) (Fin (d' i₀)) ℂ) :
    sl2 d i₀ (A * B) = sl2 d i₀ A * sl2 d i₀ B := by
  show tensorMatrixFamily _ = tensorMatrixFamily _ * tensorMatrixFamily _
  rw [← tensorMatrixFamily_mul, Prod.mk_mul_mk, ← Pi.mulSingle_mul, one_mul]

theorem commute_sl1_sl1_of_ne {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} (d' : ι → ℕ) {i j : ι} (h : i ≠ j) (A : Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (B : Matrix (Fin (d j)) (Fin (d j)) ℂ) : Commute (sl1 d' i A) (sl1 d' j B) :=
  commute_tensorMatrix (Prod.commute_iff.2 ⟨Pi.mulSingle_commute (f := fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ) h A B, Commute.one_left _⟩)

theorem commute_sl2_sl2_of_ne {ι : Type} [Fintype ι] [DecidableEq ι] {d' : ι → ℕ} (d : ι → ℕ) {i j : ι} (h : i ≠ j) (A : Matrix (Fin (d' i)) (Fin (d' i)) ℂ)
    (B : Matrix (Fin (d' j)) (Fin (d' j)) ℂ) : Commute (sl2 d i A) (sl2 d j B) :=
  commute_tensorMatrix (Prod.commute_iff.2 ⟨Commute.one_left _, Pi.mulSingle_commute (f := fun i => Matrix (Fin (d' i)) (Fin (d' i)) ℂ) h A B⟩)

theorem commute_sl1_sl2 {ι : Type} [Fintype ι] [DecidableEq ι] {d d' : ι → ℕ} {i j : ι} (A : Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (B : Matrix (Fin (d' j)) (Fin (d' j)) ℂ) : Commute (sl1 d' i A) (sl2 d j B) :=
  commute_tensorMatrix (Prod.commute_iff.2 ⟨Commute.one_right _, Commute.one_left _⟩)

theorem toLin_commute {m : Type} [Fintype m] [DecidableEq m] {A B : Matrix m m ℂ} (h : Commute A B) :
    Commute (Matrix.toLin' A) (Matrix.toLin' B) := by
  show Matrix.toLin' A * Matrix.toLin' B = _
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, h.eq]

end ArtinAllFieldsLemmas.TensorProductRelations

open ArtinAllFieldsLemmas.TensorProductRelations ArtinAllFieldsProofs.P3_11.KosG in
theorem ArtinAllFieldsProofs.P3_11.lrGl_holds : ArtinAllFieldsProofs.P3_11.LrGl := by
  unfold ArtinAllFieldsProofs.P3_11.LrGl
  intro hD E _ _ N l
  refine ⟨fun t => ?_, fun t t' ht k k₁ k' k₁' => ?_⟩
  · obtain ⟨i, h | h⟩ := cover (eT E t)
    · have e : EbM l t = fun k k' => Matrix.toLin' (sl1 l.d' i (KosD.derivElementaryMatrix (l.ξ i) k k')) := by
        funext k k'
        simp only [EbM, h, Ebm_left]
      rw [e]
      exact glRel_map _ _ (sl1_mul (d := l.d) l.d' i) (hD _ _ _ _ (l.hw i)).1
    · have e : EbM l t = fun k k' => Matrix.toLin' (sl2 l.d i (KosD.derivElementaryMatrix (l.ξ' i) k k')) := by
        funext k k'
        simp only [EbM, h, Ebm_right]
      rw [e]
      exact glRel_map _ _ (sl2_mul (d' := l.d') l.d i) (hD _ _ _ _ (l.hw' i)).1
  · have hne : eT E t ≠ eT E t' := fun e => ht ((eT E).injective e)
    apply toLin_commute
    obtain ⟨i, h | h⟩ := cover (eT E t) <;> obtain ⟨j, h' | h'⟩ := cover (eT E t') <;> rw [h, h'] at hne ⊢
    · rw [Ebm_left, Ebm_left]
      exact commute_sl1_sl1_of_ne _ (fun e => hne (by rw [e])) _ _
    · rw [Ebm_left, Ebm_right]
      exact commute_sl1_sl2 _ _
    · rw [Ebm_right, Ebm_left]
      exact (commute_sl1_sl2 _ _).symm
    · rw [Ebm_right, Ebm_right]
      exact commute_sl2_sl2_of_ne _ (fun e => hne (by rw [e])) _ _
