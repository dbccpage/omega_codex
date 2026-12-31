import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

section
variable {S : Type} [Field S] {W : Submodule S (Ten S J (g + g))} {T T' X Y : Mat S (g + g)}

theorem mem_stabilizerGroup_iff : T ∈ stabG W ↔ IsSymplecticMatrix T ∧ ∀ w ∈ W, ev w T ∈ W := Iff.rfl
theorem mem_stabilizerLie_iff : X ∈ stabL W ↔ IsInSymplecticLieAlgebra X ∧ ∀ w ∈ W, der X w ∈ W := Iff.rfl

theorem symplectic_matrix_inv_mul_cancel (h : IsSymplecticMatrix T) : T⁻¹ * T = 1 :=
  Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).1 h.isUnit)
theorem symplectic_matrix_mul_inv_cancel (h : IsSymplecticMatrix T) : T * T⁻¹ = 1 :=
  Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).1 h.isUnit)
theorem tensorEval_tensorEval_inv (h : IsSymplecticMatrix T) (w : Ten S J (g + g)) : ev (ev w T) T⁻¹ = w := by
  rw [ev_mul, symplectic_matrix_mul_inv_cancel h, ev_one]
theorem tensorEval_inv_tensorEval (h : IsSymplecticMatrix T) (w : Ten S J (g + g)) : ev (ev w T⁻¹) T = w := by
  rw [ev_mul, symplectic_matrix_inv_mul_cancel h, ev_one]

theorem exists_tensorEval_eq_of_mem_stabilizer (hT : T ∈ stabG W) {w : Ten S J (g + g)} (hw : w ∈ W) :
    ∃ u ∈ W, ev u T = w := by
  obtain ⟨L, hL⟩ := exists_evLin (J := J) T
  have hmap : ∀ u ∈ W, L u ∈ W := fun u hu => by rw [hL]; exact (mem_stabilizerGroup_iff.1 hT).2 u hu
  have hinj : Function.Injective (L.restrict hmap) := by
    intro a b hab
    apply Subtype.ext
    have e : L a = L b := congrArg Subtype.val hab
    rw [hL, hL] at e
    have e2 := congrArg (fun v => ev v T⁻¹) e
    simpa only [tensorEval_tensorEval_inv (mem_stabilizerGroup_iff.1 hT).1] using e2
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨w, hw⟩
  refine ⟨u, u.2, ?_⟩
  have e : L u = w := congrArg Subtype.val hu
  rwa [hL] at e

theorem one_mem_stabilizerGroup : (1 : Mat S (g + g)) ∈ stabG W :=
  mem_stabilizerGroup_iff.2 ⟨isSymplectic_one, fun w hw => by rw [ev_one]; exact hw⟩
theorem mul_mem_stabilizerGroup (h : T ∈ stabG W) (h' : T' ∈ stabG W) : T * T' ∈ stabG W :=
  mem_stabilizerGroup_iff.2 ⟨(mem_stabilizerGroup_iff.1 h).1.mul (mem_stabilizerGroup_iff.1 h').1, fun w hw => by
    rw [← ev_mul]; exact (mem_stabilizerGroup_iff.1 h').2 _ ((mem_stabilizerGroup_iff.1 h).2 w hw)⟩
theorem inv_mem_stabilizerGroup (h : T ∈ stabG W) : T⁻¹ ∈ stabG W := by
  refine mem_stabilizerGroup_iff.2 ⟨(mem_stabilizerGroup_iff.1 h).1.inv, fun w hw => ?_⟩
  obtain ⟨u, hu, rfl⟩ := exists_tensorEval_eq_of_mem_stabilizer h hw
  rw [tensorEval_tensorEval_inv (mem_stabilizerGroup_iff.1 h).1]; exact hu
theorem conj_mem_stabilizerLie (h : T ∈ stabG W) (h' : X ∈ stabL W) : T * X * T⁻¹ ∈ stabL W := by
  have hT := (mem_stabilizerGroup_iff.1 h).1
  refine mem_stabilizerLie_iff.2 ⟨(mem_stabilizerLie_iff.1 h').1.conj hT, fun w hw => ?_⟩
  have hR : T⁻¹ * (T * X * T⁻¹) = X * T⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, symplectic_matrix_inv_mul_cancel hT, Matrix.one_mul]
  have e := der_ev hR (ev w T)
  rw [tensorEval_tensorEval_inv hT] at e
  rw [e]
  exact (mem_stabilizerGroup_iff.1 (inv_mem_stabilizerGroup h)).2 _ ((mem_stabilizerLie_iff.1 h').2 _ ((mem_stabilizerGroup_iff.1 h).2 w hw))
theorem commutator_mem_stabilizerLie (h : X ∈ stabL W) (h' : Y ∈ stabL W) : X * Y - Y * X ∈ stabL W := by
  refine mem_stabilizerLie_iff.2 ⟨(mem_stabilizerLie_iff.1 h).1.lie (mem_stabilizerLie_iff.1 h').1, fun w hw => ?_⟩
  rw [der_comm]
  exact W.sub_mem ((mem_stabilizerLie_iff.1 h').2 _ ((mem_stabilizerLie_iff.1 h).2 w hw))
    ((mem_stabilizerLie_iff.1 h).2 _ ((mem_stabilizerLie_iff.1 h').2 w hw))

theorem symplecticLie_add (h : IsInSymplecticLieAlgebra X) (h' : IsInSymplecticLieAlgebra Y) : IsInSymplecticLieAlgebra (X + Y) := by
  unfold IsInSymplecticLieAlgebra at h h' ⊢
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  calc _ = (Xᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * X) + (Yᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * Y) := by abel
    _ = 0 := by rw [h, h', add_zero]
theorem symplecticLie_smul (c : S) (h : IsInSymplecticLieAlgebra X) : IsInSymplecticLieAlgebra (c • X) := by
  unfold IsInSymplecticLieAlgebra at h ⊢
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h, smul_zero]

theorem exists_submodule_eq_stabilizerLie (W : Submodule S (Ten S J (g + g))) :
    ∃ L : Submodule S (Mat S (g + g)), (L : Set _) = stabL W := by
  obtain ⟨D, hD⟩ := exists_derLin (S := S) (J := J) (n := g + g)
  refine ⟨{ carrier := stabL W, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, rfl⟩
  · intro X Y hX hY
    refine mem_stabilizerLie_iff.2 ⟨symplecticLie_add (mem_stabilizerLie_iff.1 hX).1 (mem_stabilizerLie_iff.1 hY).1, fun w hw => ?_⟩
    rw [← hD, map_add, LinearMap.add_apply, hD, hD]
    exact W.add_mem ((mem_stabilizerLie_iff.1 hX).2 w hw) ((mem_stabilizerLie_iff.1 hY).2 w hw)
  · refine mem_stabilizerLie_iff.2 ⟨?_, fun w _ => ?_⟩
    · unfold IsInSymplecticLieAlgebra; simp
    · rw [← hD, map_zero, LinearMap.zero_apply]; exact W.zero_mem
  · intro c X hX
    refine mem_stabilizerLie_iff.2 ⟨symplecticLie_smul c (mem_stabilizerLie_iff.1 hX).1, fun w hw => ?_⟩
    rw [← hD, map_smul, LinearMap.smul_apply, hD]
    exact W.smul_mem c ((mem_stabilizerLie_iff.1 hX).2 w hw)

theorem exists_stab_frame (W : Submodule S (Ten S J (g + g))) {k : Mat S (g + g)} (hk : IsSymplecticMatrix k) :
    ∃ W' : Submodule S (Ten S J (g + g)), (∀ T, k * T * k⁻¹ ∈ stabG W' ↔ T ∈ stabG W) ∧
      ∀ X, k * X * k⁻¹ ∈ stabL W' ↔ X ∈ stabL W := by
  obtain ⟨L, hL⟩ := exists_evLin (J := J) k⁻¹
  have hkk : k⁻¹ * k = 1 := symplectic_matrix_inv_mul_cancel hk
  have hmem : ∀ v, v ∈ W.map L ↔ ev v k ∈ W := by
    intro v; constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hv
      rw [hL, tensorEval_inv_tensorEval hk]; exact hu
    · intro hv; exact Submodule.mem_map.2 ⟨ev v k, hv, by rw [hL, tensorEval_tensorEval_inv hk]⟩
  have hconj : ∀ Z : Mat S (g + g), k * Z * k⁻¹ * k = k * Z := by
    intro Z; rw [Matrix.mul_assoc, hkk, Matrix.mul_one]
  have he1 : ∀ Z : Mat S (g + g), k⁻¹ * (k * Z * k⁻¹) * k = Z := by
    intro Z; rw [Matrix.mul_assoc, hconj, ← Matrix.mul_assoc, hkk, Matrix.one_mul]
  have hkey : ∀ (v : Ten S J (g + g)) Z, ev (ev v (k * Z * k⁻¹)) k = ev (ev v k) Z := by
    intro v Z; rw [ev_mul, ev_mul, hconj]
  have hkeyL : ∀ (v : Ten S J (g + g)) Z, ev (der (k * Z * k⁻¹) v) k = der Z (ev v k) :=
    fun v Z => (der_ev (hconj Z).symm v).symm
  refine ⟨W.map L, fun T => ?_, fun X => ?_⟩
  · rw [mem_stabilizerGroup_iff, mem_stabilizerGroup_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by have h3 := (hk.inv.mul h1).mul hk; rwa [he1] at h3, fun u hu => ?_⟩
      have hv : ev u k⁻¹ ∈ W.map L := (hmem _).2 (by rw [tensorEval_inv_tensorEval hk]; exact hu)
      have h3 := (hmem _).1 (h2 _ hv)
      rwa [hkey, tensorEval_inv_tensorEval hk] at h3
    · rintro ⟨h1, h2⟩
      exact ⟨(hk.mul h1).mul hk.inv, fun v hv => (hmem _).2 (by rw [hkey]; exact h2 _ ((hmem _).1 hv))⟩
  · rw [mem_stabilizerLie_iff, mem_stabilizerLie_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun u hu => ?_⟩
      · have h3 := h1.conj hk.inv
        rwa [Matrix.nonsing_inv_nonsing_inv k ((Matrix.isUnit_iff_isUnit_det k).1 hk.isUnit), he1] at h3
      have hv : ev u k⁻¹ ∈ W.map L := (hmem _).2 (by rw [tensorEval_inv_tensorEval hk]; exact hu)
      have h3 := (hmem _).1 (h2 _ hv)
      rwa [hkeyL, tensorEval_inv_tensorEval hk] at h3
    · rintro ⟨h1, h2⟩
      exact ⟨h1.conj hk, fun v hv => (hmem _).2 (by rw [hkeyL]; exact h2 _ ((hmem _).1 hv))⟩
end
section
variable {R S : Type} [Field R] [Field S] [Algebra R S]

theorem linearForm_mul_algebraMap (ψ : S →ₗ[R] R) (x : S) (r : R) : ψ (x * algebraMap R S r) = ψ x * r := by
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem linearForm_algebraMap_mul (ψ : S →ₗ[R] R) (x : S) (r : R) : ψ (algebraMap R S r * x) = r * ψ x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem linearForm_comp_mem_of_mem_baseChange {I : Type} {W : Submodule R (I → R)} {v : I → S} (hv : v ∈ bc S W) :
    ∀ ψ : S →ₗ[R] R, (fun i => ψ (v i)) ∈ W := by
  have hv' : v ∈ Submodule.span S ((fun w i => algebraMap R S (w i)) '' (W : Set (I → R))) := hv
  clear hv
  induction hv' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    intro ψ
    convert W.smul_mem (ψ 1) hw using 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
  | zero => intro ψ; convert W.zero_mem using 1 <;> (funext i; simp)
  | add x y _ _ hx hy => intro ψ; convert W.add_mem (hx ψ) (hy ψ) using 1 <;> (funext i; simp)
  | smul a x _ hx =>
    intro ψ
    convert hx (ψ.comp (LinearMap.mulLeft R a)) using 1
    funext i; simp [LinearMap.mulLeft_apply]

theorem exists_linearForm_apply_one_eq_one : ∃ ψ : S →ₗ[R] R, ψ 1 = 1 := by
  let B := Module.Basis.ofVectorSpace R S
  obtain ⟨k, hk⟩ : ∃ k, B.coord k 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact one_ne_zero (B.forall_coord_eq_zero_iff.1 hc)
  exact ⟨(B.coord k 1)⁻¹ • B.coord k, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hk]⟩

theorem algebraMap_mem_baseChange_iff {I : Type} {W : Submodule R (I → R)} {w : I → R} :
    (fun i => algebraMap R S (w i)) ∈ bc S W ↔ w ∈ W := by
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := exists_linearForm_apply_one_eq_one (R := R) (S := S)
    have h2 := linearForm_comp_mem_of_mem_baseChange h ψ
    convert h2 using 1
    funext i
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hψ, smul_eq_mul, mul_one]
  · intro h; exact Submodule.subset_span ⟨w, h, rfl⟩

theorem baseChange_complex_baseChange_real {I : Type} (W : Submodule ℚ (I → ℚ)) : bc ℂ (bc ℝ W) = bc ℂ W := by
  have hc : ∀ q : ℚ, algebraMap ℝ ℂ (algebraMap ℚ ℝ q) = algebraMap ℚ ℂ q := fun q => by
    rw [eq_ratCast (algebraMap ℚ ℝ), eq_ratCast (algebraMap ℚ ℂ)]; simp
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ Submodule.span ℝ ((fun w i => algebraMap ℚ ℝ (w i)) '' (W : Set (I → ℚ))) := hv
    clear hv
    show (fun i => algebraMap ℝ ℂ (v i)) ∈ bc ℂ W
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      convert (algebraMap_mem_baseChange_iff (S := ℂ)).2 hw using 1
      funext i; exact hc (w i)
    | zero => convert Submodule.zero_mem (bc ℂ W) using 1 <;> (funext i; simp)
    | add x y _ _ hx hy => convert Submodule.add_mem _ hx hy using 1 <;> (funext i; simp)
    | smul a x _ hx =>
      convert Submodule.smul_mem _ (algebraMap ℝ ℂ a) hx using 1
      funext i; simp
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 : (fun i => algebraMap ℚ ℝ (w i)) ∈ bc ℝ W := (algebraMap_mem_baseChange_iff (S := ℝ)).2 hw
    show (fun i => algebraMap ℚ ℂ (w i)) ∈ bc ℂ (bc ℝ W)
    convert (algebraMap_mem_baseChange_iff (R := ℝ) (S := ℂ)).2 h1 using 1
    funext i; exact (hc (w i)).symm

theorem symplectic_map_algebraMap_iff {T : Mat R (g + g)} : IsSymplecticMatrix (T.map (algebraMap R S)) ↔ IsSymplecticMatrix T := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  unfold IsSymplecticMatrix at h ⊢
  rw [← symplecticForm_map (algebraMap R S)] at h
  have h2 : (Tᵀ * StandardAlternatingMatrix₂ R g * T).map (algebraMap R S) = (StandardAlternatingMatrix₂ R g).map (algebraMap R S) := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]; exact h
  exact Matrix.map_injective (algebraMap R S).injective h2

theorem symplecticLie_map_algebraMap_iff {X : Mat R (g + g)} : IsInSymplecticLieAlgebra (X.map (algebraMap R S)) ↔ IsInSymplecticLieAlgebra X := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  unfold IsInSymplecticLieAlgebra at h ⊢
  rw [← symplecticForm_map (algebraMap R S)] at h
  have h2 : (Xᵀ * StandardAlternatingMatrix₂ R g + StandardAlternatingMatrix₂ R g * X).map (algebraMap R S) = (0 : Mat R (g + g)).map (algebraMap R S) := by
    rw [Matrix.map_add _ (fun a b => map_add (algebraMap R S) a b), Matrix.map_mul, Matrix.map_mul,
      Matrix.transpose_map, Matrix.map_zero _ (map_zero (algebraMap R S))]
    exact h
  exact Matrix.map_injective (algebraMap R S).injective h2

theorem map_mem_stabilizerGroup_baseChange_iff {W : Submodule R (Ten R J (g + g))} {T : Mat R (g + g)} :
    T.map (algebraMap R S) ∈ stabG (bc S W) ↔ T ∈ stabG W := by
  rw [mem_stabilizerGroup_iff, mem_stabilizerGroup_iff, symplectic_map_algebraMap_iff]
  refine and_congr_right fun _ => ⟨fun h w hw => ?_, fun h v hv => ?_⟩
  · have h2 := h _ ((algebraMap_mem_baseChange_iff (S := S)).2 hw)
    rw [← ev_map (algebraMap R S) w T] at h2
    exact algebraMap_mem_baseChange_iff.1 h2
  · obtain ⟨L, hL⟩ := exists_evLin (J := J) (T.map (algebraMap R S))
    have h3 : bc S W ≤ (bc S W).comap L := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      show L (fun i => algebraMap R S (w i)) ∈ bc S W
      rw [hL, ← ev_map (algebraMap R S) w T]
      exact algebraMap_mem_baseChange_iff.2 (h w hw)
    have h4 := h3 hv
    rw [Submodule.mem_comap, hL] at h4
    exact h4

theorem map_mem_stabilizerLie_baseChange_iff {W : Submodule R (Ten R J (g + g))} {T : Mat R (g + g)} :
    T.map (algebraMap R S) ∈ stabL (bc S W) ↔ T ∈ stabL W := by
  rw [mem_stabilizerLie_iff, mem_stabilizerLie_iff, symplecticLie_map_algebraMap_iff]
  refine and_congr_right fun _ => ⟨fun h w hw => ?_, fun h v hv => ?_⟩
  · have h2 := h _ ((algebraMap_mem_baseChange_iff (S := S)).2 hw)
    rw [← der_map (algebraMap R S) w T] at h2
    exact algebraMap_mem_baseChange_iff.1 h2
  · obtain ⟨D, hD⟩ := exists_derLin (S := S) (J := J) (n := g + g)
    have h3 : bc S W ≤ (bc S W).comap (D (T.map (algebraMap R S))) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      show D (T.map (algebraMap R S)) (fun i => algebraMap R S (w i)) ∈ bc S W
      rw [hD, ← der_map (algebraMap R S) w T]
      exact algebraMap_mem_baseChange_iff.2 (h w hw)
    have h4 := h3 hv
    rw [Submodule.mem_comap, hD] at h4
    exact h4

theorem map_linearForm_mem_stabilizer_algebra {W : Submodule R (Ten R J (g + g))} {X : Mat S (g + g)}
    (hX : X ∈ stabL (bc S W)) (ψ : S →ₗ[R] R) : X.map ψ ∈ stabL W := by
  rw [mem_stabilizerLie_iff] at hX ⊢
  refine ⟨?_, fun w hw => ?_⟩
  · have key : ∀ i j, ((X.map ψ)ᵀ * StandardAlternatingMatrix₂ R g + StandardAlternatingMatrix₂ R g * X.map ψ) i j =
        ψ ((Xᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * X) i j) := by
      intro i j
      rw [← symplecticForm_map (algebraMap R S)]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        map_add, map_sum, linearForm_mul_algebraMap, linearForm_algebraMap_mul]
    have h1 := hX.1
    unfold IsInSymplecticLieAlgebra at h1 ⊢
    ext i j
    rw [key, h1]; simp
  · have hv := hX.2 _ ((algebraMap_mem_baseChange_iff (S := S)).2 hw)
    convert linearForm_comp_mem_of_mem_baseChange hv ψ using 1
    funext I
    simp only [der, Matrix.map_apply, map_sum, linearForm_algebraMap_mul]

theorem stabilizerLie_baseChange_eq_span (W : Submodule R (Ten R J (g + g))) : stabL (bc S W) =
    Submodule.span S ((fun X : Mat R (g + g) => X.map (algebraMap R S)) '' stabL W) := by
  classical
  obtain ⟨L, hL⟩ := exists_submodule_eq_stabilizerLie (bc S W)
  apply Set.Subset.antisymm
  · intro X hX
    let B := Module.Basis.ofVectorSpace R S
    let F : Finset _ := Finset.univ.biUnion
      fun p : Fin (g + g) × Fin (g + g) => (B.repr (X p.1 p.2)).support
    have hX' : X = ∑ k ∈ F, B k • (X.map (B.coord k)).map (algebraMap R S) := by
      ext i j
      have hsub : (B.repr (X i j)).support ⊆ F :=
        Finset.subset_biUnion_of_mem
          (fun p : Fin (g + g) × Fin (g + g) => (B.repr (X p.1 p.2)).support) (Finset.mem_univ (i, j))
      conv_lhs => rw [← B.linearCombination_repr (X i j), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ hsub (fun k (c : R) => c • B k) (fun _ _ => zero_smul _ _)]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Module.Basis.coord_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def, mul_comm]
    rw [SetLike.mem_coe, hX']
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, map_linearForm_mem_stabilizer_algebra hX (B.coord k), rfl⟩)
  · rw [← hL]
    refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨Y, hY, rfl⟩
    show Y.map (algebraMap R S) ∈ (L : Set _)
    rw [hL]; exact map_mem_stabilizerLie_baseChange_iff.2 hY

theorem linearIndependent_matrix_map_algebraMap {m : ℕ} {b : Fin d → Mat R m} (hb : LinearIndependent R b) :
    LinearIndependent S (fun i => (b i).map (algebraMap R S)) := by
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c hc i
  have gen : ∀ ψ : S →ₗ[R] R, ∑ j, ψ (c j) • b j = 0 := by
    intro ψ
    ext p q
    have h2 := congrArg (fun M : Mat S m => ψ (M p q)) hc
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum,
      Matrix.zero_apply, map_zero] at h2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ => (linearForm_mul_algebraMap ψ _ _).symm
  let B := Module.Basis.ofVectorSpace R S
  exact B.forall_coord_eq_zero_iff.1 fun k => hb _ (gen (B.coord k)) i

theorem span_baseChange_stabilizer_algebra {W : Submodule R (Ten R J (g + g))} {b : Fin d → Mat R (g + g)}
    (hb : ∀ i, b i ∈ stabL W) (hsp : ∀ X ∈ stabL W, ∃ r : Fin d → R, X = ∑ i, r i • b i) :
    (Submodule.span S (Set.range fun i => (b i).map (algebraMap R S)) : Set _) = stabL (bc S W) := by
  rw [stabilizerLie_baseChange_eq_span]
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨b i, hb i, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨r, rfl⟩ := hsp X hX
    have e : (∑ i, r i • b i).map (algebraMap R S) =
        ∑ i, algebraMap R S (r i) • (b i).map (algebraMap R S) := by
      ext p q
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
    simp only [SetLike.mem_coe]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end
theorem exists_rational_basis_stabilizerLie (W : Submodule ℚ (Ten ℚ J (g + g))) :
    ∃ (d : ℕ) (b : Fin d → Mat ℚ (g + g)), (∀ i, b i ∈ stabL W) ∧
      LinearIndependent ℝ (fun i => qr (b i)) ∧ (lin (fun i => qr (b i)) : Set _) = stabL (bc ℝ W) ∧
      LinearIndependent ℂ (fun i => cx (qr (b i))) ∧
      (Submodule.span ℂ (Set.range fun i => cx (qr (b i))) : Set _) = stabL (bc ℂ W) := by
  obtain ⟨L, hL⟩ := exists_submodule_eq_stabilizerLie W
  let bL := Module.finBasis ℚ L
  have hb : ∀ i, (bL i : Mat ℚ (g + g)) ∈ stabL W := fun i => by
    rw [← hL]; exact (bL i).2
  have hli : LinearIndependent ℚ (fun i => (bL i : Mat ℚ (g + g))) :=
    bL.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hsp : ∀ X ∈ stabL W, ∃ r : Fin _ → ℚ, X = ∑ i, r i • (bL i : Mat ℚ (g + g)) := by
    intro X hX
    have hX' : X ∈ L := by rw [← SetLike.mem_coe, hL]; exact hX
    refine ⟨bL.repr ⟨X, hX'⟩, ?_⟩
    calc X = ((∑ i, bL.repr ⟨X, hX'⟩ i • bL i : L) : Mat ℚ (g + g)) := by rw [bL.sum_repr]
      _ = _ := by rw [Submodule.coe_sum]; rfl
  have hqr : ∀ i, qr (bL i : Mat ℚ (g + g)) = (bL i : Mat ℚ (g + g)).map (algebraMap ℚ ℝ) := by
    intro i; ext p q; simp only [qr, Matrix.map_apply]; exact (eq_ratCast _ _).symm
  have hcx : ∀ i, cx (qr (bL i : Mat ℚ (g + g))) = (bL i : Mat ℚ (g + g)).map (algebraMap ℚ ℂ) := by
    intro i; ext p q; simp only [cx, qr, Matrix.map_apply]; rw [eq_ratCast]; simp
  refine ⟨_, fun i => (bL i : Mat ℚ (g + g)), hb, ?_, ?_, ?_, ?_⟩
  · simp only [hqr]; exact linearIndependent_matrix_map_algebraMap hli
  · simp only [hqr, lin]; exact span_baseChange_stabilizer_algebra hb hsp
  · simp only [hcx]; exact linearIndependent_matrix_map_algebraMap hli
  · simp only [hcx]; exact span_baseChange_stabilizer_algebra hb hsp

end MumfordTateTateForms
