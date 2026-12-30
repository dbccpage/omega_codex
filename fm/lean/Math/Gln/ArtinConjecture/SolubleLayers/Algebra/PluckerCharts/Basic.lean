import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs

namespace ArtinSoluble.Charts
open Matrix Function
open scoped symmDiff

variable {ι κ R S : Type} [CommRing R] [CommRing S] [DecidableEq ι]

@[simp] lemma chartCoordinate_empty : sel (∅ : Finset ι) = Sum.inl := by ext i; simp [sel]
@[simp] lemma complementCoordinate_empty : complementCoordinate (∅ : Finset ι) = Sum.inr := by ext i; simp [complementCoordinate]

lemma chartCoordinate_injective (J : Finset ι) : Injective (sel J) := by
  intro i j; unfold sel; split_ifs <;> simp

lemma chartCoordinate_or_complementCoordinate (J : Finset ι) (k : ι ⊕ ι) : (∃ i, sel J i = k) ∨ ∃ i, complementCoordinate J i = k := by
  rcases k with i | i <;> by_cases h : i ∈ J
  · exact .inr ⟨i, if_pos h⟩
  · exact .inl ⟨i, if_neg h⟩
  · exact .inl ⟨i, if_pos h⟩
  · exact .inr ⟨i, if_neg h⟩

lemma ext_chartCoordinate {X : Type} (J : Finset ι) {v v' : ι ⊕ ι → X} (h : v ∘ sel J = v' ∘ sel J)
    (h' : v ∘ complementCoordinate J = v' ∘ complementCoordinate J) : v = v' := by
  ext k
  rcases chartCoordinate_or_complementCoordinate J k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [congrFun h i, congrFun h' i]

lemma chartCoordinate_symmDiff (J I : Finset ι) (i : ι) :
    sel (J ∆ I) i = if i ∈ I then complementCoordinate J i else sel J i := by
  by_cases h : i ∈ J <;> by_cases h' : i ∈ I <;> simp [sel, complementCoordinate, Finset.mem_symmDiff, h, h']

@[simp] lemma frame_chartCoordinate (J : Finset ι) (A : Matrix ι ι R) (i j : ι) :
    frame J A (sel J i) j = (1 : Matrix ι ι R) i j := by
  by_cases h : i ∈ J <;> simp [frame, sel, h]

@[simp] lemma frame_complementCoordinate (J : Finset ι) (A : Matrix ι ι R) (i j : ι) :
    frame J A (complementCoordinate J i) j = A i j := by
  by_cases h : i ∈ J <;> simp [frame, complementCoordinate, h]

@[simp] lemma frame_empty_inl (A : Matrix ι ι R) (i j : ι) :
    frame ∅ A (.inl i) j = (1 : Matrix ι ι R) i j := by simp [frame]

@[simp] lemma frame_empty_inr (A : Matrix ι ι R) (i j : ι) : frame ∅ A (.inr i) j = A i j := by
  simp [frame]

@[simp] lemma frame_submatrix_chartCoordinate (J : Finset ι) (A : Matrix ι ι R) :
    (frame J A).submatrix (sel J) id = 1 := by ext; simp

@[simp] lemma frame_submatrix_complementCoordinate (J : Finset ι) (A : Matrix ι ι R) :
    (frame J A).submatrix (complementCoordinate J) id = A := by ext; simp

lemma eq_frame {J : Finset ι} {M : Matrix (ι ⊕ ι) ι R} (h : M.submatrix (sel J) id = 1) :
    M = frame J (M.submatrix (complementCoordinate J) id) := by
  ext k j
  rcases chartCoordinate_or_complementCoordinate J k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [frame_chartCoordinate, ← h]; rfl
  · simp

lemma frame_map (f : R →+* S) (J : Finset ι) (A : Matrix ι ι R) :
    (frame J A).map f = frame J (A.map f) := by
  ext k j
  rcases chartCoordinate_or_complementCoordinate J k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [Matrix.one_apply]

lemma principalMinor_map₂ (f : R →+* S) (A : Matrix ι ι R) (J : Finset ι) :
    pminor (A.map f) J = f (pminor A J) := (f.map_det _).symm

@[simp] lemma pminor_empty (A : Matrix ι ι R) : pminor A ∅ = 1 := by simp [pminor]

lemma principalMinor_eq_det_submatrix {n : Type} [Fintype n] [DecidableEq n] (A : Matrix ι ι R) {J : Finset ι}
    (e : n → ι) (he : Injective e) (hJ : ∀ i, i ∈ J ↔ ∃ k, e k = i) :
    pminor A J = (A.submatrix e e).det := by
  let E : n ≃ J := Equiv.ofBijective (fun k => ⟨e k, (hJ _).2 ⟨k, rfl⟩⟩)
    ⟨fun a b h => he (congrArg Subtype.val h), fun i => ((hJ i).1 i.2).imp fun _ => Subtype.ext⟩
  exact (det_submatrix_equiv_self E _).symm

@[simp] lemma principalMinor_singleton (A : Matrix ι ι R) (i : ι) : pminor A {i} = A i i := by
  simp [pminor]

lemma principalMinor_submatrix {n : Type} [DecidableEq n] (A : Matrix ι ι R) (e : n ↪ ι) (J : Finset n) :
    pminor (A.submatrix e e) J = pminor A (J.map e) :=
  (principalMinor_eq_det_submatrix A (fun k : J => e k) (e.injective.comp Subtype.val_injective) (by simp)).symm

lemma cols_smul (r : R) (w : (ι → κ) → R) (a : ι → κ) : cols (r • w) a = r • cols w a := rfl
lemma cols_comp (f : R →+* S) (w : (ι → κ) → R) (a : ι → κ) :
    cols (f ∘ w) a = (cols w a).map f := rfl

variable [Fintype ι]

lemma mem_graph {J : Finset ι} {A : Matrix ι ι R} {v : ι ⊕ ι → R} :
    v ∈ graph J A ↔ v ∘ complementCoordinate J = A *ᵥ (v ∘ sel J) := Iff.rfl

lemma mem_graph' {J : Finset ι} {A : Matrix ι ι R} {v : ι ⊕ ι → R} :
    v ∈ graph J A ↔ ∀ i, v (complementCoordinate J i) = ∑ j, A i j * v (sel J j) := funext_iff

@[simp] lemma frame_mulVec_comp_chartCoordinate (J : Finset ι) (A : Matrix ι ι R) (x : ι → R) :
    (frame J A *ᵥ x) ∘ sel J = x := by
  change (frame J A).submatrix (sel J) id *ᵥ x = x
  simp

@[simp] lemma frame_mulVec_complementCoordinate (J : Finset ι) (A : Matrix ι ι R) (x : ι → R) :
    (frame J A *ᵥ x) ∘ complementCoordinate J = A *ᵥ x := by
  change (frame J A).submatrix (complementCoordinate J) id *ᵥ x = _
  simp

lemma frame_mulVec_mem (J : Finset ι) (A : Matrix ι ι R) (x : ι → R) :
    frame J A *ᵥ x ∈ graph J A := by simp [mem_graph]

lemma eq_frame_mulVec {J : Finset ι} {A : Matrix ι ι R} {v : ι ⊕ ι → R} (h : v ∈ graph J A) :
    v = frame J A *ᵥ (v ∘ sel J) := ext_chartCoordinate J (by simp) (by rw [frame_mulVec_complementCoordinate]; exact h)

lemma colSpan_frame (J : Finset ι) (A : Matrix ι ι R) : colSpan (frame J A) = graph J A := by
  ext v
  exact ⟨by rintro ⟨x, rfl⟩; exact frame_mulVec_mem J A x, fun h => ⟨_, (eq_frame_mulVec h).symm⟩⟩

lemma eq_of_graph_le {J : Finset ι} {A B : Matrix ι ι R} (h : graph J A ≤ graph J B) : A = B :=
  Matrix.ext_iff_mulVec.2 fun x => by simpa [mem_graph] using h (frame_mulVec_mem J A x)

lemma graph_injective (J : Finset ι) : Injective (graph (R := R) J) :=
  fun _ _ h => eq_of_graph_le h.le

lemma map_mem_graph (f : R →+* S) {J : Finset ι} {A : Matrix ι ι R} {v : ι ⊕ ι → R}
    (h : v ∈ graph J A) : f ∘ v ∈ graph J (A.map f) := by
  rw [mem_graph'] at *
  intro i; simp [h i]

lemma map_mem_graph_iff {f : R →+* S} (hf : Injective f) {J : Finset ι} {A : Matrix ι ι R}
    {v : ι ⊕ ι → R} : f ∘ v ∈ graph J (A.map f) ↔ v ∈ graph J A := by
  refine ⟨fun h => ?_, map_mem_graph f⟩
  rw [mem_graph'] at *
  intro i; apply hf; simpa using h i

lemma pluckerVector₂_map (f : R →+* S) (M : Matrix κ ι R) : pluckerVector₂ (M.map f) = f ∘ pluckerVector₂ M :=
  funext fun _ => (f.map_det _).symm

lemma pluckerVector₂_mul (M : Matrix κ ι R) (P : Matrix ι ι R) : pluckerVector₂ (M * P) = P.det • pluckerVector₂ M := by
  ext a
  change (M.submatrix a id * P).det = _
  rw [det_mul, mul_comm]; rfl

lemma pluckerVector₂_smul (r : R) (M : Matrix κ ι R) (a : ι → κ) :
    pluckerVector₂ (r • M) a = r ^ Fintype.card ι * pluckerVector₂ M a := det_smul (M.submatrix a id) r

@[simp] lemma pluckerVector₂_frame_self (J : Finset ι) (A : Matrix ι ι R) : pluckerVector₂ (frame J A) (sel J) = 1 := by
  simp [pluckerVector₂]

lemma pluckerVector₂_frame_symmDiff (J I : Finset ι) (A : Matrix ι ι R) :
    pluckerVector₂ (frame J A) (sel (J ∆ I)) = pminor A I := by
  unfold pluckerVector₂
  rw [← det_submatrix_equiv_self (Equiv.sumCompl (· ∈ I))]
  have : ((frame J A).submatrix (sel (J ∆ I)) id).submatrix (Equiv.sumCompl (· ∈ I))
      (Equiv.sumCompl (· ∈ I)) = fromBlocks (A.submatrix Subtype.val Subtype.val)
      (A.submatrix Subtype.val Subtype.val) 0 1 := by
    ext (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) <;> simp [chartCoordinate_symmDiff, hi, Matrix.one_apply]
    rintro rfl; contradiction
  rw [this, det_fromBlocks_zero₂₁, det_one, mul_one]; rfl

lemma plucker_frame_eq_pminor_symmDiff (J I : Finset ι) (A : Matrix ι ι R) :
    pluckerVector₂ (frame J A) (sel I) = pminor A (J ∆ I) := by
  rw [← pluckerVector₂_frame_symmDiff J, symmDiff_symmDiff_cancel_left]

lemma pluckerVector₂_frame_empty (I : Finset ι) (G : Matrix ι ι R) : pluckerVector₂ (frame ∅ G) (sel I) = pminor G I := by
  rw [plucker_frame_eq_pminor_symmDiff]; congr 1; exact bot_symmDiff I

lemma cols_pluckerVector₂ (M : Matrix κ ι R) (a : ι → κ) :
    cols (pluckerVector₂ M) a = M * (M.submatrix a id).adjugate := by
  ext k j
  have : M.submatrix (update a j k) id = (M.submatrix a id).updateRow j (M k) := by
    ext i l; by_cases h : i = j <;> simp [h]
  change (M.submatrix (update a j k) id).det = _
  rw [this, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    mulVec_transpose]
  rfl

@[simp] lemma cols_pluckerVector₂_frame (J : Finset ι) (A : Matrix ι ι R) :
    cols (pluckerVector₂ (frame J A)) (sel J) = frame J A := by simp [cols_pluckerVector₂]

lemma pluckerVector₂_frame_update (J : Finset ι) (A : Matrix ι ι R) (i j : ι) :
    pluckerVector₂ (frame J A) (update (sel J) j (complementCoordinate J i)) = A i j :=
  (congrFun₂ (cols_pluckerVector₂_frame J A) (complementCoordinate J i) j).trans (frame_complementCoordinate ..)

omit [DecidableEq ι] in
lemma colSpan_mul_le (M : Matrix κ ι R) (P : Matrix ι ι R) : colSpan (M * P) ≤ colSpan M := by
  rintro _ ⟨x, rfl⟩; exact ⟨P *ᵥ x, by simp⟩

lemma colSpan_le_iff {M N : Matrix κ ι R} : colSpan N ≤ colSpan M ↔ ∃ P : Matrix ι ι R, N = M * P := by
  refine ⟨fun h => ?_, by rintro ⟨P, rfl⟩; exact colSpan_mul_le M P⟩
  choose x hx using fun j => h ⟨Pi.single j 1, rfl⟩
  refine ⟨Matrix.of fun i j => x j i, ?_⟩
  ext k j
  have := congrFun (hx j) k
  simp only [mulVecLin_apply, mulVec_single_one] at this
  exact this.symm

lemma colSpan_mul (M : Matrix κ ι R) {P : Matrix ι ι R} (h : IsUnit P.det) :
    colSpan (M * P) = colSpan M :=
  (colSpan_mul_le M P).antisymm (colSpan_le_iff.2 ⟨P⁻¹, (mul_nonsing_inv_cancel_right _ _ h).symm⟩)

lemma space_smul_pluckerVector₂ {r : R} (hr : IsUnit r) {M : Matrix κ ι R} {a : ι → κ}
    (h : IsUnit (pluckerVector₂ M a)) : space (r • pluckerVector₂ M) = colSpan M := by
  simp only [space, cols_smul, cols_pluckerVector₂, ← Matrix.mul_smul]
  refine le_antisymm (iSup_le fun b => colSpan_mul_le _ _) (le_iSup_of_le a (colSpan_mul _ ?_).ge)
  rw [det_smul, det_adjugate]
  exact (hr.pow _).mul (h.pow _)

lemma colSpan_eq_of_pluckerVector₂ {r : R} {M N : Matrix κ ι R} {a : ι → κ} (ha : IsUnit (pluckerVector₂ M a))
    (h : pluckerVector₂ M = r • pluckerVector₂ N) : colSpan M = colSpan N := by
  have : IsUnit (r * pluckerVector₂ N a) := by rwa [h] at ha
  rw [← space_smul_pluckerVector₂ isUnit_one ha, one_smul, h,
    space_smul_pluckerVector₂ (isUnit_of_mul_isUnit_left this) (isUnit_of_mul_isUnit_right this)]

lemma eq_frame_mul {M : Matrix (ι ⊕ ι) ι R} {J : Finset ι} {A : Matrix ι ι R}
    (h : colSpan M ≤ graph J A) : M = frame J A * M.submatrix (sel J) id := by
  rw [← colSpan_frame, colSpan_le_iff] at h
  obtain ⟨P, rfl⟩ := h
  change _ = frame J A * ((frame J A).submatrix (sel J) id * P)
  simp

lemma pluckerVector₂_eq_of_le {M : Matrix (ι ⊕ ι) ι R} {J : Finset ι} {A : Matrix ι ι R}
    (h : colSpan M ≤ graph J A) : pluckerVector₂ M = pluckerVector₂ M (sel J) • pluckerVector₂ (frame J A) := by
  conv_lhs => rw [eq_frame_mul h, pluckerVector₂_mul]
  rfl

lemma principalMinor_eq_mul_of_graph_le {J J' : Finset ι} {A A' : Matrix ι ι R} (h : graph J' A' ≤ graph J A)
    (I : Finset ι) : pminor A' (J' ∆ I) = pminor A' (J' ∆ J) * pminor A (J ∆ I) := by
  rw [← colSpan_frame J'] at h
  simpa [plucker_frame_eq_pminor_symmDiff] using congrFun (pluckerVector₂_eq_of_le h) (sel I)

lemma colSpan_eq_graph {M : Matrix (ι ⊕ ι) ι R} {J : Finset ι} (h : IsUnit (pluckerVector₂ M (sel J))) :
    colSpan M = graph J (M.submatrix (complementCoordinate J) id * (M.submatrix (sel J) id)⁻¹) := by
  rw [← colSpan_frame, ← colSpan_mul M (isUnit_nonsing_inv_det _ h)]
  exact congrArg colSpan (eq_frame (M := M * (M.submatrix (sel J) id)⁻¹) (mul_nonsing_inv _ h))

lemma exists_chart_iff {M : Matrix (ι ⊕ ι) ι R} {J : Finset ι} :
    (∃ A, colSpan M = graph J A) ↔ IsUnit (pluckerVector₂ M (sel J)) := by
  refine ⟨fun ⟨A, h⟩ => ?_, fun h => ⟨_, colSpan_eq_graph h⟩⟩
  rw [← colSpan_frame] at h
  obtain ⟨P, hP⟩ := colSpan_le_iff.1 h.ge
  have := pluckerVector₂_frame_self J A
  rw [hP, pluckerVector₂_mul] at this
  exact IsUnit.of_mul_eq_one_right _ this

lemma exists_chart_iff_isUnit_principalMinor {J J' : Finset ι} {A' : Matrix ι ι R} :
    (∃ A, graph J' A' = graph J A) ↔ IsUnit (pminor A' (J' ∆ J)) := by
  rw [← colSpan_frame J', exists_chart_iff, plucker_frame_eq_pminor_symmDiff]

lemma graph_eq_of_le {J J' : Finset ι} {A A' : Matrix ι ι R} (h : graph J' A' ≤ graph J A) :
    graph J' A' = graph J A := by
  have h1 := principalMinor_eq_mul_of_graph_le h J'
  rw [symmDiff_self, Finset.bot_eq_empty, pminor_empty] at h1
  obtain ⟨B, hB⟩ := exists_chart_iff_isUnit_principalMinor.2 (IsUnit.of_mul_eq_one _ h1.symm)
  rw [hB] at h ⊢
  rw [eq_of_graph_le h]

lemma isPlucker_pluckerVector₂ (M : Matrix κ ι R) : IsPluckerVector (pluckerVector₂ M) where
  alt a i j h := det_zero_of_row_eq h (by ext; simp [h])
  rel a b := by
    rw [cols_pluckerVector₂, pluckerVector₂_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    congr 1
    unfold pluckerVector₂
    rw [← det_mul, mul_adjugate]; simp

variable {w : (ι → κ) → R}

lemma IsPluckerVector.smul (h : IsPluckerVector w) (r : R) : IsPluckerVector (r • w) where
  alt a i j hij := by simp [h.alt a i j hij]
  rel a b := by
    simp only [cols_smul, pluckerVector₂_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination r * r ^ Fintype.card ι * h.rel a b

lemma IsPluckerVector.of_smul {r : R} (h : IsPluckerVector (r • w)) (hr : IsLeftRegular r) : IsPluckerVector w where
  alt a i j hij := hr (by simpa using h.alt a i j hij)
  rel a b := (hr.mul (hr.pow (Fintype.card ι))) (by
    have := h.rel a b
    simp only [cols_smul, pluckerVector₂_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination this)

lemma IsPluckerVector.map (h : IsPluckerVector w) (f : R →+* S) : IsPluckerVector (f ∘ w) where
  alt a i j hij := by simp [h.alt a i j hij]
  rel a b := by simpa [cols_comp, pluckerVector₂_map] using congrArg f (h.rel a b)

lemma IsPluckerVector.of_map {f : R →+* S} (h : IsPluckerVector (f ∘ w)) (hf : Injective f) : IsPluckerVector w where
  alt a i j hij := hf (by simpa using h.alt a i j hij)
  rel a b := hf (by simpa [cols_comp, pluckerVector₂_map] using h.rel a b)

lemma IsPluckerVector.cols_submatrix (h : IsPluckerVector w) (a : ι → κ) : (cols w a).submatrix a id = w a • 1 := by
  ext i j
  by_cases hij : i = j
  · simp [cols, hij]
  · simp [cols, hij, h.alt a i j hij]

lemma IsPluckerVector.eq_smul_pluckerVector₂ (h : IsPluckerVector w) {a : ι → κ} (ha : IsUnit (w a)) :
    w = w a • pluckerVector₂ (Ring.inverse (w a) • cols w a) := by
  ext b
  rw [Pi.smul_apply, pluckerVector₂_smul, smul_eq_mul, mul_left_comm, h.rel, ← mul_assoc, ← mul_pow,
    Ring.inverse_mul_cancel _ ha, one_pow, one_mul]

lemma IsPluckerVector.inverse_cols_submatrix (h : IsPluckerVector w) {a : ι → κ} (ha : IsUnit (w a)) :
    (Ring.inverse (w a) • cols w a).submatrix a id = 1 := by
  change Ring.inverse (w a) • (cols w a).submatrix a id = 1
  rw [h.cols_submatrix, smul_smul, Ring.inverse_mul_cancel _ ha, one_smul]

variable {w : (ι → ι ⊕ ι) → R} {J : Finset ι}

lemma IsPluckerVector.eq_smul_chart (h : IsPluckerVector w) (hJ : IsUnit (w (sel J))) :
    w = w (sel J) • pluckerVector₂ (frame J (chart w J)) := by
  have := h.eq_smul_pluckerVector₂ hJ
  rwa [eq_frame (h.inverse_cols_submatrix hJ)] at this

lemma IsPluckerVector.mul_principalMinor_chart (h : IsPluckerVector w) (hJ : IsUnit (w (sel J))) (I : Finset ι) :
    w (sel J) * pminor (chart w J) I = w (sel (J ∆ I)) := by
  simpa [pluckerVector₂_frame_symmDiff] using (congrFun (h.eq_smul_chart hJ) (sel (J ∆ I))).symm

lemma IsPluckerVector.space_eq (h : IsPluckerVector w) (hJ : IsUnit (w (sel J))) : space w = graph J (chart w J) := by
  conv_lhs => rw [h.eq_smul_chart hJ]
  rw [space_smul_pluckerVector₂ hJ (a := sel J) (by simp), colSpan_frame]

lemma chart_smul_pluckerVector₂ {r : R} (hr : IsUnit r) (J : Finset ι) (A : Matrix ι ι R) :
    chart (r • pluckerVector₂ (frame J A)) J = A := by
  ext i j
  simp [chart, cols_smul, Ring.inverse_mul_cancel_left _ _ hr]

omit [Fintype ι] in
lemma mul_chart (hJ : IsUnit (w (sel J))) (i j : ι) :
    w (sel J) * chart w J i j = w (update (sel J) j (complementCoordinate J i)) :=
  Ring.mul_inverse_cancel_left _ _ hJ

omit [Fintype ι] in
lemma chart_map (f : R →+* S) (hJ : IsUnit (w (sel J))) : chart (f ∘ w) J = (chart w J).map f := by
  ext i j
  apply (hJ.map f).mul_left_cancel
  refine (mul_chart (w := f ∘ w) (hJ.map f) i j).trans ?_
  simp [← mul_chart hJ i j]

omit [Fintype ι] in
lemma chart_smul {r : R} (hr : IsUnit r) : chart (r • w) J = chart w J := by
  ext i j
  simp [chart, cols, Ring.mul_inverse_rev, mul_assoc, Ring.inverse_mul_cancel_left _ _ hr]

end ArtinSoluble.Charts
