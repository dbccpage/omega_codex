import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.NilpotentRadical.UnipotentCommutators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.NilpotentRadical.FlagStep

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Submodule Module Matrix Pointwise
section
variable {R L : Type} [CommRing R] [Field L] {r m : ℕ} (φ : R →+* L)
def grS (S : Set (Matrix (Fin r) (Fin r) R)) : Submodule L (Matrix (Fin r) (Fin r) L) := span L (φ.mapMatrix '' S)
theorem trace_mapMatrix_mul_eq_map_trace (x y : Matrix (Fin r) (Fin r) R) : (φ.mapMatrix x * φ.mapMatrix y).trace = φ (x * y).trace := by rw [← map_mul]; simp [trace, -Matrix.map_mul]
theorem map_det_trace_mul (s u : Fin m → Matrix (Fin r) (Fin r) R) : φ (of fun i j => (s i * u j).trace).det = (of fun i j => (φ.mapMatrix (s i) * φ.mapMatrix (u j)).trace).det := by
  rw [RingHom.map_det]; congr 1; ext i j; exact (trace_mapMatrix_mul_eq_map_trace φ _ _).symm
theorem mapMatrix_smul_ringHom (c : R) (x : Matrix (Fin r) (Fin r) R) : φ.mapMatrix (c • x) = φ c • φ.mapMatrix x := by ext; simp
theorem mapMatrix_mem_of_mem_span {S : Set (Matrix (Fin r) (Fin r) R)} {y} (h : y ∈ span R S) : φ.mapMatrix y ∈ grS φ S := by
  induction h using span_induction with
  | mem _ a => exact subset_span ⟨_, a, rfl⟩
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul _ _ _ a => rw [mapMatrix_smul_ringHom]; exact smul_mem _ _ a
theorem map_mulLeft_sup_pow_succ_mul_top_eq (S : Set (Matrix (Fin r) (Fin r) R)) (x) (i k : ℕ) : (grS φ S ^ i * ⊤).map (LinearMap.mulLeft L (φ.mapMatrix x ^ k)) ⊔ grS φ S ^ (i + 1) * ⊤ = grS φ ((x ^ k * ·) '' (S ^ i * Set.univ) ∪ S ^ (i + 1) * Set.univ) := by
  have t : (⊤ : Submodule L (Matrix (Fin r) (Fin r) L)) = grS φ Set.univ := (eq_top_iff.2 fun y _ => by
    rw [matrix_eq_sum_single y]
    refine sum_mem fun i _ => sum_mem fun j _ => ?_
    rw [show single i j (y i j) = y i j • φ.mapMatrix (single i j 1) by ext; simp [single, apply_ite φ]]
    exact smul_mem _ _ (subset_span ⟨single i j 1, trivial, rfl⟩)).symm
  simp only [t, grS, span_pow, span_mul_span, map_span, ← Set.image_pow, ← Set.image_mul, Set.image_union, span_union, Set.image_image, map_mul, map_pow, LinearMap.mulLeft_apply]
def grU (u : Fin m → Matrix (Fin r) (Fin r) R) : Matrix (Fin r) (Fin r) L →ₗ[L] Fin m → L := LinearMap.pi fun j => traceLinearMap _ L L ∘ₗ LinearMap.mulRight L (φ.mapMatrix (u j))
theorem linearIndependent_of_isUnit_det_trace {s u : Fin m → Matrix (Fin r) (Fin r) R} (h : IsUnit (of fun i j => (s i * u j).trace).det) : LinearIndependent L (grU φ u ∘ φ.mapMatrix ∘ s) := by
  have := (h.map φ).ne_zero
  rw [RingHom.map_det] at this
  rw [show grU φ u ∘ φ.mapMatrix ∘ s = fun i => φ.mapMatrix (of fun i j => (s i * u j).trace) i from funext fun i => funext fun j => trace_mapMatrix_mul_eq_map_trace φ _ _]
  exact linearIndependent_rows_of_det_ne_zero this
theorem exists_sub_mem_span_trace_orthogonal {u : Fin m → Matrix (Fin r) (Fin r) R} (h : IsUnit (of fun i j => (u i * u j).trace).det) (x) : ∃ y, x - y ∈ span R (Set.range u) ∧ ∀ j, (y * u j).trace = 0 := by
  obtain ⟨c, e⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h) fun j => (x * u j).trace
  refine ⟨x - ∑ i, c i • u i, by rw [sub_sub_cancel]; exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩), fun j => ?_⟩
  rw [sub_mul, trace_sub, ← congrFun e j, Finset.sum_mul, trace_sum]
  simp [vecMul, dotProduct]
theorem gr_gm {T : Set (Matrix (Fin r) (Fin r) R)} {u : Fin m → Matrix (Fin r) (Fin r) R} (h : IsUnit (of fun i j => (u i * u j).trace).det) (a : ∀ i, u i ∈ span R T) {J : Submodule L _} (j : ∀ x ∈ J, x ∈ grS φ T ∧ ∀ a ∈ grS φ T, (x * a).trace = 0)
    (d : finrank L (grS φ T) ≤ m + finrank L J) : J = grS φ T ⊓ (grU φ u).ker ∧ J = grS φ {y ∈ span R T | ∀ j, (y * u j).trace = 0} := by
  have li := linearIndependent_of_isUnit_det_trace φ h
  have e : J = grS φ T ⊓ (grU φ u).ker := eq_of_le_of_finrank_le (le_inf (fun x o => (j x o).1) fun x o => funext fun i => (j x o).2 _ (mapMatrix_mem_of_mem_span φ (a i))) (by
    have := finrank_map_add_finrank_inf_ker₂ (grS φ T) (grU φ u)
    have k := finrank_mono (t := (grS φ T).map (grU φ u)) (span_le.2 (Set.range_subset_iff.2 fun i => mem_map_of_mem (mapMatrix_mem_of_mem_span φ (a i))) : span L (Set.range (grU φ u ∘ φ.mapMatrix ∘ u)) ≤ _)
    rw [finrank_span_eq_card li, Fintype.card_fin] at k
    omega)
  have l : grS φ {y ∈ span R T | ∀ j, (y * u j).trace = 0} ≤ J := e ▸ span_le.2 (by rintro _ ⟨y, o, rfl⟩; exact ⟨mapMatrix_mem_of_mem_span φ o.1, funext fun i => (trace_mapMatrix_mul_eq_map_trace φ _ _).trans (by simp [o.2])⟩)
  refine ⟨e, le_antisymm (fun x o => ?_) l⟩
  have : grS φ T ≤ grS φ {y ∈ span R T | ∀ j, (y * u j).trace = 0} ⊔ grS φ (Set.range u) := span_le.2 (by
    rintro _ ⟨x, o, rfl⟩
    obtain ⟨y, b, c⟩ := exists_sub_mem_span_trace_orthogonal h x
    refine mem_sup.2 ⟨_, subset_span ⟨y, ⟨?_, c⟩, rfl⟩, _, mapMatrix_mem_of_mem_span φ b, by rw [← map_add, add_sub_cancel]⟩
    simpa using sub_mem (subset_span o) (span_le.2 (Set.range_subset_iff.2 a) b))
  obtain ⟨y, b, z, c, rfl⟩ := mem_sup.1 (this (j x o).1)
  rw [grS, ← Set.range_comp, mem_span_range_iff_exists_fun] at c
  obtain ⟨c, rfl⟩ := c
  have := Fintype.linearIndependent_iff.1 li c (by simpa only [map_sum, map_smul, Function.comp] using LinearMap.mem_ker.1 (e.le ((Submodule.add_mem_iff_right _ (l b)).1 o)).2)
  simpa [this] using b
end
open PowerSeries
theorem isUnit_det_trace_of_constantCoeff_ne_zero {C : Type} [Field C] {r m : ℕ} {s u : Fin m → Matrix (Fin r) (Fin r) C⟦X⟧} (h : (of fun i j => (constantCoeff.mapMatrix (s i) * constantCoeff.mapMatrix (u j)).trace).det ≠ 0) : IsUnit (of fun i j => (s i * u j).trace).det := by
  rw [isUnit_iff_constantCoeff, map_det_trace_mul]
  exact h.isUnit
theorem gr_sc {C L : Type} [Field C] [Field L] {r : ℕ} (φ : C⟦X⟧ →+* L) (S : Set (Matrix (Fin r) (Fin r) C⟦X⟧)) : finrank C (grS constantCoeff S) ≤ finrank L (grS φ S) := by
  obtain ⟨b, m, -, li⟩ := exists_fun_fin_finrank_span_eq C (constantCoeff.mapMatrix '' S)
  choose s t e using m
  obtain ⟨g, q⟩ := (Fintype.linearCombination C b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun c o => funext (Fintype.linearIndependent_iff.1 li c o))
  have := (linearIndependent_of_isUnit_det_trace φ (isUnit_det_trace_of_constantCoeff_ne_zero (s := s) (u := fun j => of fun a c => PowerSeries.C (g (single c a 1) j)) ((congrArg det (Matrix.ext fun i j => ?_)).trans_ne (det_one.trans_ne one_ne_zero)))).of_comp
  · exact ((finrank_span_eq_card this).trans (Fintype.card_fin _)).ge.trans (finrank_mono (span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, t i, rfl⟩)))
  have := congrFun (LinearMap.congr_fun q (Pi.single i 1)) j
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, matrix_eq_sum_single (b i)] at this
  rw [of_apply, e, one_apply, ← this.trans (show _ = ite (i = j) 1 0 by simp [Pi.single_apply, eq_comm])]
  simp only [map_sum, Finset.sum_apply, trace, diag, mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [show single a c (b i a c) = b i a c • single a c 1 by simp, map_smul]; simp
theorem gr_fin (s2 : S2) {C Ω : Type} [Field C] [CharZero C] [Field Ω] {r k n : ℕ} {J : Submodule Ω (Matrix (Fin r) (Fin r) Ω)} {A J₀ : Submodule C (Matrix (Fin r) (Fin r) C)} {E' Z : Matrix (Fin r) (Fin r) Ω} {e f h y : Matrix (Fin r) (Fin r) C} {w : Fin r → ℤ}
    (d3 : ∀ i, finrank Ω (J ^ i * ⊤ : Submodule _ _) = finrank C (J₀ ^ i * ⊤ : Submodule _ _)) (z0 : J₀ ^ n * ⊤ = ⊥) (tE : E' ∈ grT J 0) (tZ : Z ∈ grT J 0) (b1 : E' - Z ∈ J) (k0 : ∀ x, (∀ a ∈ A, x * a - a * x ∈ A) → x ∈ grT J₀ 0 ∧ ∀ a ∈ A, x * a - a * x ∈ J₀ ∧ (IsNilpotent x → (x * a).trace = 0))
    (ny : ∀ a ∈ A, y * a - a * y ∈ A) (nf : ∀ a ∈ A, f * a - a * f ∈ A) (nx : ∀ x ∈ A, ∀ a ∈ A, (f - x) * a - a * (f - x) ∈ A) (nh : ∀ a ∈ A, h * a - a * h ∈ A) (a0 : y - e ∈ A) (eh : h = e * f - f * e) (b0 : h * y - y * h - 2 • y ∈ J₀) (hf : h * f - f * h + 2 • f ∈ A)
    (sc : ∀ i, finrank C ((J₀ ^ i * ⊤).map (LinearMap.mulLeft C (y ^ k)) ⊔ J₀ ^ (i + 1) * ⊤ : Submodule _ _) ≤ finrank Ω ((J ^ i * ⊤).map (LinearMap.mulLeft Ω (Z ^ k)) ⊔ J ^ (i + 1) * ⊤ : Submodule _ _))
    (ch : h.charpoly = ∏ i, (Polynomial.X - Polynomial.C (w i : C))) : Nat.card {i | w i < -k} + Nat.card {i | k ≤ w i} ≤ (E' ^ k).rank := by
  obtain ⟨x, x1, x2⟩ : ∃ x ∈ A, h * f = f * h - 2 • f + 2 • x := ⟨_, smul_mem _ (2⁻¹ : C) hf, by
    rw [← Nat.cast_smul_eq_nsmul C 2 (_ • _), smul_smul]; simp⟩
  obtain ⟨l, l1, l2⟩ := exists_rank_aeval_add_card_weights_le ch {a : ℤ | a < -k ∨ k ≤ a}
  have tk := gr_q tE k
  have tP : Polynomial.aeval h (integerRootPolynomial₂ C l) ∈ grT J₀ 0 := by
    rw [Polynomial.aeval_eq_sum_range]; exact sum_mem fun i _ => smul_mem _ _ (gr_q (k0 h nh).1 i)
  have key : ∀ i, finrank C (J₀ ^ 0 * ⊤ : Submodule _ _) + finrank C ((J₀ ^ i * ⊤).map (LinearMap.mulLeft C (Polynomial.aeval h (integerRootPolynomial₂ C l)))) + finrank Ω ((J ^ i * ⊤).map (LinearMap.mulLeft Ω (E' ^ k))) ≤
      finrank C (J₀ ^ i * ⊤ : Submodule _ _) + finrank C ((J₀ ^ 0 * ⊤).map (LinearMap.mulLeft C (Polynomial.aeval h (integerRootPolynomial₂ C l)))) + finrank Ω ((J ^ 0 * ⊤).map (LinearMap.mulLeft Ω (E' ^ k))) := fun i => by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have p1 := gr_sup (pow_succ_mul_top_le (J := J₀) i) (T := LinearMap.mulLeft C (Polynomial.aeval h (integerRootPolynomial₂ C l))) (gr_t.1 tP (i + 1))
      have p2 := gr_sup (pow_succ_mul_top_le (J := J) i) (T := LinearMap.mulLeft Ω (E' ^ k)) (gr_t.1 tk (i + 1))
      have p3 := gr_step s2 (pow_succ_mul_top_le (J := J₀) i) (e := y) (f := f - x) (h := h) (fun t o => (fun a => ⟨gr_t.1 a i, gr_t.1 a (i + 1)⟩) (show t ∈ grT J₀ 0 by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at o
          rcases o with rfl | rfl | rfl
          exacts [(k0 _ ny).1, (k0 _ (nx x x1)).1, (k0 _ nh).1])) (fun t o => gr_t.1 (gr_1 (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at o
          rcases o with rfl | rfl | rfl
          · convert add_mem ((k0 _ ny).2 x x1).1 ((k0 _ nf).2 _ a0).1 using 1; rw [eh]; noncomm_ring
          · exact b0
          · convert neg_mem ((k0 _ nh).2 x x1).1 using 1; rw [mul_sub, x2]; noncomm_ring)) i) k l1
      have p4 := (sc i).trans (finrank_mono (t := (J ^ i * ⊤).map (LinearMap.mulLeft Ω (E' ^ k)) ⊔ J ^ (i + 1) * ⊤) (sup_le (by
        rintro _ ⟨v, o, rfl⟩
        exact mem_sup.2 ⟨_, ⟨v, o, rfl⟩, _, neg_mem (gr_t.1 (pow_sub_pow_mem_filtration_one tE tZ (gr_1 b1) k) i v o), by simp [sub_mul]⟩) le_sup_right))
      have := d3 (i + 1)
      omega
  have := key n
  rw [gr_z, gr_z, gr_lm, gr_lm, z0, finrank_bot, finrank_top, finrank_matrix, Fintype.card_fin, finrank_self] at this
  rw [card_lt_neg_add_card_ge]
  rcases r.eq_zero_or_pos with rfl | r0
  · omega
  refine Nat.le_of_mul_le_mul_left ?_ r0
  have := Nat.mul_le_mul_left r l2
  rw [mul_add] at this
  omega
theorem gr_ne {C Ω : Type} [Field C] [Field Ω] {r : ℕ} (ι : C⟦X⟧ →+* Ω) {T : Set (Matrix (Fin r) (Fin r) C⟦X⟧)} {E e} (ee : e = constantCoeff.mapMatrix E) (d1 : finrank Ω (grS ι T) = finrank C (grS constantCoeff T))
    (nE : ∀ a ∈ grS ι T, ι.mapMatrix E * a - a * ι.mapMatrix E ∈ grS ι T) : ∀ a ∈ grS constantCoeff T, e * a - a * e ∈ grS constantCoeff T := fun a o => (span_le (p := comap (LinearMap.mulLeft C e - LinearMap.mulRight C e) (grS constantCoeff T))).2 (by
    rintro _ ⟨x, o, rfl⟩
    have := gr_sc ι (insert (E * x - x * E) T)
    rw [grS, grS, Set.image_insert_eq (f := ι.mapMatrix), span_insert_eq_span (by rw [map_sub, map_mul, map_mul]; exact nE _ (subset_span ⟨x, o, rfl⟩))] at this
    refine (eq_of_le_of_finrank_le (span_mono (Set.image_mono (Set.subset_insert _ _))) (this.trans d1.le)).ge (subset_span ⟨_, .inl rfl, ?_⟩)
    rw [map_sub, map_mul, map_mul, ee]; rfl) o
theorem exists_isUnit_det_trace_finrank_le {C : Type} [Field C] {r : ℕ} {T : Set (Matrix (Fin r) (Fin r) C⟦X⟧)} {J₀ : Submodule C (Matrix (Fin r) (Fin r) C)} (j0 : ∀ x, x ∈ J₀ ↔ x ∈ grS constantCoeff T ∧ ∀ a ∈ grS constantCoeff T, (x * a).trace = 0) :
    ∃ (m : ℕ) (u : Fin m → Matrix (Fin r) (Fin r) C⟦X⟧), (∀ i, u i ∈ span C⟦X⟧ T) ∧ IsUnit (of fun i j => (u i * u j).trace).det ∧ finrank C (grS constantCoeff T) ≤ m + finrank C J₀ := by
  obtain ⟨S, s1, s3⟩ := IsModularLattice.exists_disjoint_and_sup_eq (show J₀ ≤ _ from fun x o => ((j0 x).1 o).1)
  have lf : ∀ x ∈ grS constantCoeff T, ∃ y ∈ span C⟦X⟧ T, constantCoeff.mapMatrix y = x := fun x o => by
    induction o using span_induction with
    | mem _ a => exact a.imp fun _ b => ⟨subset_span b.1, b.2⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add _ _ _ _ a b => obtain ⟨_, a, rfl⟩ := a; obtain ⟨_, b, rfl⟩ := b; exact ⟨_, add_mem a b, map_add ..⟩
    | smul c _ _ a => obtain ⟨_, a, rfl⟩ := a; exact ⟨_, smul_mem _ (PowerSeries.C c) a, by rw [mapMatrix_smul_ringHom, constantCoeff_C]⟩
  choose u mu eu using fun i => lf _ (s3.le (mem_sup_right (finBasis C S i).2))
  have un := isUnit_det_trace_of_constantCoeff_ne_zero (s := u) (u := u) fun o => by
    obtain ⟨c, c0, o⟩ := exists_vecMul_eq_zero_iff.2 o
    refine c0 ((finBasis C S).equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (s1.le_bot ⟨(j0 _).2 ⟨s3.le (mem_sup_right (Subtype.prop _)), fun a t => ?_⟩, Subtype.prop _⟩)))
    obtain ⟨y, p, z, q, rfl⟩ := mem_sup.1 (s3.ge t)
    rw [mul_add, trace_add, trace_mul_comm, ((j0 y).1 p).2 _ (s3.le (mem_sup_right (Subtype.prop _))), zero_add]
    refine LinearMap.congr_fun ((finBasis C S).ext (f₁ := traceLinearMap _ C C ∘ₗ LinearMap.mulLeft C _ ∘ₗ S.subtype) (f₂ := 0) fun j => ?_) ⟨z, q⟩
    simpa [vecMul, dotProduct, Finset.sum_mul, trace_sum, -RingHom.mapMatrix_apply, eu] using congrFun o j
  have ds := finrank_add_le_finrank_add_finrank J₀ S
  rw [s3, add_comm] at ds
  exact ⟨_, u, mu, un, ds⟩
theorem commutator_mem_of_sub_mem : ∀ {r : ℕ} {L : Type} [Field L] {A : Submodule L (Matrix (Fin r) (Fin r) L)} {x y}, A * A ≤ A → (∀ a ∈ A, x * a - a * x ∈ A) → y - x ∈ A → ∀ a ∈ A, y * a - a * y ∈ A := fun m s t a o => by
    convert add_mem (s a o) (sub_mem (m (mul_mem_mul t o)) (m (mul_mem_mul o t))) using 1; noncomm_ring
theorem gr_b0 {C : Type} [Field C] {r n : ℕ} {J : Submodule C (Matrix (Fin r) (Fin r) C)} (z : J ^ n * ⊤ = ⊥) {h y a} (s : h ∈ grT J 0) (t : y * a - a * y ∈ J) (o : (y * a).trace = 0) : ((h * y - y * h - 2 • y) * a).trace = 0 := by
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, o, smul_zero, sub_zero, ← (isNilpotent_trace_of_isNilpotent (gr_n z (gr_l s (gr_1 t)))).eq_zero,
    sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc, trace_mul_comm y, mul_assoc]
end ProPGrothendieck.VirtuallySolubleAction
