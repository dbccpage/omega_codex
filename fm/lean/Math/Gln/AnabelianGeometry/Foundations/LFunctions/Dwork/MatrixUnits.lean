import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.ToricCharacterSums
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
theorem trace_eq_of_mul_eq_mul_of_isLeftRegular_det {R ι : Type} [CommRing R] [Fintype ι] (A B Q : Matrix ι ι R) (h : A * Q = Q * B)
    (hQ : IsLeftRegular Q.det) : A.trace = B.trace := by
  apply hQ
  have h1 : (A * Q * Q.adjugate).trace = Q.det * A.trace := by
    rw [Matrix.mul_assoc, Matrix.mul_adjugate]; simp
  have h2 : (Q * B * Q.adjugate).trace = Q.det * B.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.adjugate_mul]; simp
  show Q.det * A.trace = Q.det * B.trace
  rw [← h1, ← h2, h]
theorem prod_range_mul_telescope {M : Type} [Monoid M] (A B Q : ℕ → M) (h : ∀ i, A i * Q (i + 1) = Q i * B i) (n : ℕ) :
    ((List.range n).map A).prod * Q n = Q 0 * ((List.range n).map B).prod := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.prod_range_succ]; rw [mul_assoc, h, ← mul_assoc, ih, mul_assoc]
def IteratedTwistRingHom {R R' : Type} [CommRing R] [CommRing R'] (si : R ≃+* R) (F : R →+* R') (i : ℕ) : R →+* R' :=
  F.comp ((si : R →+* R) ^ i)
theorem iteratedTwistRingHom_apply {R R' : Type} [CommRing R] [CommRing R'] (si : R ≃+* R) (F : R →+* R') (i : ℕ) (x : R) :
    IteratedTwistRingHom si F i x = F (si^[i] x) := by
  simp [IteratedTwistRingHom, RingHom.coe_pow]
theorem twistedNormTrace_eq_trace_list_prod {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (si : R ≃+* R) (F : R →+* R') (n : ℕ) (Φ : Matrix ι ι R) :
    nrm si F n Φ = (((List.range n).map fun i => Φ.map (IteratedTwistRingHom si F i)).prod).trace := by
  unfold nrm
  congr 3
theorem twistedNormTrace_eq_of_twisted_conj {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (si : R ≃+* R) (F : R →+* R') (n : ℕ)
    (Φ T Q : Matrix ι ι R) (hn : ∀ x, F (si^[n] x) = F x)
    (h : ∀ i u w, F (si^[i] ((Φ * Q.map si - Q * T) u w)) = 0) (hQ : IsLeftRegular (F Q.det)) : nrm si F n Φ = nrm si F n T := by
  rw [twistedNormTrace_eq_trace_list_prod, twistedNormTrace_eq_trace_list_prod]
  have := prod_range_mul_telescope (fun i => Φ.map (IteratedTwistRingHom si F i)) (fun i => T.map (IteratedTwistRingHom si F i))
    (fun i => Q.map (IteratedTwistRingHom si F i)) (fun i => by
      have e : Q.map (IteratedTwistRingHom si F (i + 1)) = (Q.map si).map (IteratedTwistRingHom si F i) := by
        ext u w; simp [iteratedTwistRingHom_apply]
      rw [e, ← Matrix.map_mul, ← Matrix.map_mul]
      ext u w
      have := h i u w
      rw [← iteratedTwistRingHom_apply, Matrix.sub_apply, map_sub, sub_eq_zero] at this
      exact this) n
  have e1 : Q.map (IteratedTwistRingHom si F n) = Q.map F := by ext u w; simp [iteratedTwistRingHom_apply, hn]
  have e0 : Q.map (IteratedTwistRingHom si F 0) = Q.map F := by ext u w; simp [iteratedTwistRingHom_apply]
  rw [e1, e0] at this
  refine trace_eq_of_mul_eq_mul_of_isLeftRegular_det _ _ _ this ?_
  rwa [RingHom.map_det] at hQ
theorem map_twistedNormTrace_eq_comp {R R' R'' ι : Type} [CommRing R] [CommRing R'] [CommRing R''] [Fintype ι] (si : R ≃+* R) (F : R →+* R') (G : R' →+* R'')
    (n : ℕ) (Φ : Matrix ι ι R) : G (nrm si F n Φ) = nrm si (G.comp F) n Φ := by
  unfold nrm
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_list_prod, List.map_map]
  rfl
theorem twistedNormTrace_smul {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (si : R ≃+* R) (F : R →+* R') (n : ℕ)
    (Φ : Matrix ι ι R) (a : R) (ha : si a = a) : nrm si F n (a • Φ) = F a ^ n * nrm si F n Φ := by
  rw [twistedNormTrace_eq_trace_list_prod, twistedNormTrace_eq_trace_list_prod, ← smul_eq_mul, ← Matrix.trace_smul]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.prod_range_succ]
    have e : (a • Φ).map (IteratedTwistRingHom si F n) = F a • Φ.map (IteratedTwistRingHom si F n) := by
      ext u w
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
      rw [iteratedTwistRingHom_apply si F n a, Function.iterate_fixed ha]
    rw [ih, e, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
private theorem blockTriangular_list_prod_and_submatrix {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] (b : ι → ℕ) (s : ℕ) (e : κ → ι) (he : Function.Injective e)
    (hr : ∀ u, b u = s ↔ ∃ k, e k = u) (A : ℕ → Matrix ι ι R) (hA : ∀ i, (A i).BlockTriangular b) (n : ℕ) :
    ((List.range n).map A).prod.BlockTriangular b ∧
    ((List.range n).map A).prod.submatrix e e = ((List.range n).map fun i => (A i).submatrix e e).prod := by
  induction n with
  | zero => exact ⟨by simpa using Matrix.blockTriangular_one, by simpa using Matrix.submatrix_one e he⟩
  | succ n ih =>
    simp only [List.prod_range_succ]
    refine ⟨ih.1.mul (hA n), ?_⟩
    rw [← ih.2]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    symm
    refine Finset.sum_of_injOn e he.injOn (by simp) (fun u _ hu => ?_) (fun _ _ => rfl)
    have h1 : b u ≠ s := fun h => hu (by simpa using (hr u).1 h)
    have hi := (hr (e i)).2 ⟨i, rfl⟩
    have hj := (hr (e j)).2 ⟨j, rfl⟩
    rcases lt_or_gt_of_ne h1 with h | h
    · rw [ih.1 (by omega : b u < b (e i)), zero_mul]
    · rw [hA n (by omega : b (e j) < b u), mul_zero]
theorem sum_block_eq_twistedNormTrace_submatrix {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (si : R ≃+* R) (F : R →+* R') (n : ℕ)
    (T : Matrix ι ι R) (b : ι → ℕ) (hT : T.BlockTriangular b) : ∃ t : ι → R', nrm si F n T = ∑ u, t u ∧
    ∀ (s : ℕ) (κ : Type) [Fintype κ] (e : κ → ι), Function.Injective e → (∀ u, b u = s ↔ ∃ k, e k = u) →
      ∑ u with b u = s, t u = nrm si F n (T.submatrix e e) := by
  refine ⟨fun u => ((List.range n).map fun i => T.map (IteratedTwistRingHom si F i)).prod u u, twistedNormTrace_eq_trace_list_prod .., fun s κ _ e he hr => ?_⟩
  have := (blockTriangular_list_prod_and_submatrix b s e he hr (fun i => T.map (IteratedTwistRingHom si F i)) (fun i u w h => by
    rw [Matrix.map_apply, hT h, map_zero]) n).2
  rw [twistedNormTrace_eq_trace_list_prod]
  refine Eq.trans ?_ (congrArg Matrix.trace this)
  symm
  refine Finset.sum_of_injOn e he.injOn (fun k _ => by simpa using (hr _).2 ⟨k, rfl⟩) (fun u h hu => ?_) (fun _ _ => rfl)
  exact absurd (by simpa using (hr u).1 (by simpa using h)) hu
theorem isUnit_of_dvd_sub_of_isAdicComplete {R : Type} [CommRing R] (π : R) [IsAdicComplete (Ideal.span {π}) R] {x y : R} (hx : IsUnit x) (h : π ∣ y - x) : IsUnit y := by
  obtain ⟨v, hv⟩ := hx.exists_right_inv
  have hj := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot (Ideal.span {π}) (Ideal.mem_span_singleton.2 h)) v
  have e : (y - x) * v + 1 = y * v := by rw [← hv]; ring
  rw [e] at hj
  exact isUnit_of_mul_isUnit_left hj
theorem dvd_det_sub_det_of_dvd_entries {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (π : R) {X Y : Matrix ι ι R} (h : ∀ i j, π ∣ Y i j - X i j) :
    π ∣ Y.det - X.det := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h i j))
theorem isUnit_matrix_of_congr_of_isAdicComplete {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (π : R) [IsAdicComplete (Ideal.span {π}) R] {X Y : Matrix ι ι R}
    (hx : IsUnit X) (h : ∀ i j, π ∣ Y i j - X i j) : IsUnit Y := by
  rw [Matrix.isUnit_iff_isUnit_det] at hx ⊢
  exact isUnit_of_dvd_sub_of_isAdicComplete π hx (dvd_det_sub_det_of_dvd_entries π h)
end PadicSections.G.FunctionFieldLanglands.DworkTheory
