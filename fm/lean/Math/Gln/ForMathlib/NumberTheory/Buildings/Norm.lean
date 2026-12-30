import Gln.ForMathlib.NumberTheory.Buildings.Proof.Defs
import Gln.ForMathlib.Compatibility.Lemmas

open Module

namespace Science.Buildings

namespace UltraNorm

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V] {ι κ : Type*}

theorem pos (x : UltraNorm K V) {v : V} (hv : v ≠ 0) : 0 < x v := map_pos_of_ne_zero x hv

theorem map_smul (x : UltraNorm K V) (c : K) (v : V) : x (c • v) = ‖c‖ * x v :=
  map_smul_eq_mul x c v

theorem basis_pos (x : UltraNorm K V) (b : Basis ι K V) (i : ι) : 0 < x (b i) :=
  x.pos (b.ne_zero i)

theorem sub_le_max (x : UltraNorm K V) (v w : V) : x (v - w) ≤ max (x v) (x w) := by
  simpa [sub_eq_add_neg] using x.map_add_le_max v (-w)

theorem add_eq_left (x : UltraNorm K V) {v w : V} (h : x w < x v) : x (v + w) = x v :=
  CompatibilityTheory.IsNonarchimedean.add_eq_left_of_lt (f := x) x.map_add_le_max h

theorem sub_eq_left (x : UltraNorm K V) {v w : V} (h : x w < x v) : x (v - w) = x v := by
  rw [sub_eq_add_neg, x.add_eq_left (by simpa using h)]

private theorem sum_le (x : UltraNorm K V) {s : Finset ι} {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, x (f i) ≤ C) : x (∑ i ∈ s, f i) ≤ C :=
  Finset.sum_induction f (fun v => x v ≤ C)
    (fun _ _ ha hb => (x.map_add_le_max _ _).trans (max_le ha hb)) (by simpa using hC) h

theorem le_of_repr [Finite ι] (x : UltraNorm K V) (b : Basis ι K V) {v : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖b.repr v i‖ * x (b i) ≤ C) : x v ≤ C := by
  have := Fintype.ofFinite ι
  rw [← b.sum_repr v]
  exact x.sum_le hC fun i _ => (x.map_smul _ _).trans_le (h i)

theorem isOrthogonal_iff [Finite ι] {x : UltraNorm K V} {b : Basis ι K V} :
    x.IsOrthogonal b ↔ ∀ v i, ‖b.repr v i‖ * x (b i) ≤ x v := by
  refine ⟨fun h v i => (h v).symm ▸ le_ciSup (f := fun i => ‖b.repr v i‖ * x (b i))
    (Set.finite_range _).bddAbove i, fun h v => le_antisymm ?_ ?_⟩
  · exact x.le_of_repr b (Real.iSup_nonneg fun i => by positivity) fun i =>
      le_ciSup (f := fun i => ‖b.repr v i‖ * x (b i)) (Set.finite_range _).bddAbove i
  · exact Real.iSup_le (h v) (apply_nonneg x v)

theorem IsOrthogonal.repr_le [Finite ι] {x : UltraNorm K V} {b : Basis ι K V}
    (h : x.IsOrthogonal b) (v : V) (i : ι) : ‖b.repr v i‖ * x (b i) ≤ x v :=
  isOrthogonal_iff.1 h v i

theorem IsOrthogonal.le_iff [Finite ι] {x : UltraNorm K V} {b : Basis ι K V}
    (h : x.IsOrthogonal b) {v : V} {C : ℝ} (hC : 0 ≤ C) :
    x v ≤ C ↔ ∀ i, ‖b.repr v i‖ * x (b i) ≤ C :=
  ⟨fun hv i => (h.repr_le v i).trans hv, x.le_of_repr b hC⟩

theorem IsOrthogonal.exists_eq [Finite ι] [Nonempty ι] {x : UltraNorm K V} {b : Basis ι K V}
    (h : x.IsOrthogonal b) (v : V) : ∃ i, x v = ‖b.repr v i‖ * x (b i) := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖b.repr v i‖ * x (b i)
  exact ⟨i, le_antisymm (x.le_of_repr b (by positivity) hi) (h.repr_le v i)⟩

theorem IsOrthogonal.map_le [Finite ι] {x : UltraNorm K V} {b : Basis ι K V}
    (h : x.IsOrthogonal b) {V' : Type*} [AddCommGroup V'] [Module K V'] (y : UltraNorm K V')
    (f : V →ₗ[K] V') {c : ℝ} (hc : 0 ≤ c) (hf : ∀ j, y (f (b j)) ≤ c * x (b j)) (v : V) :
    y (f v) ≤ c * x v := by
  have := Fintype.ofFinite ι
  conv_lhs => rw [← b.sum_repr v, map_sum]
  refine y.sum_le (by positivity) fun i _ => ?_
  rw [_root_.map_smul, y.map_smul]
  calc _ ≤ ‖b.repr v i‖ * (c * x (b i)) := by gcongr; exact hf i
    _ = c * (‖b.repr v i‖ * x (b i)) := by ring
    _ ≤ _ := by gcongr; exact h.repr_le v i

theorem IsOrthogonal.le_mul [Finite ι] {x : UltraNorm K V} {b : Basis ι K V}
    (h : x.IsOrthogonal b) (y : UltraNorm K V) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ j, y (b j) ≤ c * x (b j)) (v : V) : y v ≤ c * x v :=
  h.map_le y LinearMap.id hc hf v

theorem IsOrthogonal.ext {x y : UltraNorm K V} {b : Basis ι K V} (hx : x.IsOrthogonal b)
    (hy : y.IsOrthogonal b) (h : ∀ i, x (b i) = y (b i)) : x = y :=
  UltraNorm.ext fun v => by simp only [hx v, hy v, h]

theorem IsOrthogonal.smul {x : UltraNorm K V} {b : Basis ι K V} (h : x.IsOrthogonal b)
    (g : V ≃ₗ[K] V) : (g • x).IsOrthogonal (b.map g) := fun v => by
  simpa using h (g.symm v)

theorem IsOrthogonal.unitsSMul {x : UltraNorm K V} {b : Basis ι K V} (h : x.IsOrthogonal b)
    (c : ι → Kˣ) : x.IsOrthogonal (b.unitsSMul c) := fun v => by
  rw [h v]
  congr 1
  ext i
  rw [Basis.repr_unitsSMul, Basis.unitsSMul_apply, Units.smul_def, Units.smul_def, x.map_smul,
    smul_eq_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv]
  have : ‖(c i : K)‖ ≠ 0 := by simp
  field_simp

theorem isOrthogonal_unitsSMul {x : UltraNorm K V} {b : Basis ι K V} (c : ι → Kˣ) :
    x.IsOrthogonal (b.unitsSMul c) ↔ x.IsOrthogonal b := by
  refine ⟨fun h => ?_, fun h => h.unitsSMul c⟩
  convert h.unitsSMul c⁻¹
  ext i
  simp [Basis.unitsSMul_apply]

theorem IsOrthogonal.reindex {x : UltraNorm K V} {b : Basis ι K V} (h : x.IsOrthogonal b)
    (e : ι ≃ κ) : x.IsOrthogonal (b.reindex e) := fun v => by
  rw [h v, ← e.symm.iSup_comp]
  simp

theorem IsOrthogonal.smul_eq {x : UltraNorm K V} {b : Basis ι K V} (h : x.IsOrthogonal b)
    {g : V ≃ₗ[K] V} (h' : x.IsOrthogonal (b.map g)) (hg : ∀ i, x (g (b i)) = x (b i)) :
    g • x = x :=
  (h.smul g).ext h' fun i => by simp [hg]

theorem smul_eq_iff {x : UltraNorm K V} {g : V ≃ₗ[K] V} : g • x = x ↔ ∀ v, x (g v) = x v :=
  ⟨fun h v => by conv_lhs => rw [← h]; simp, fun h => ext fun v => by simp [← h (g.symm v)]⟩

theorem IsOrthogonal.smul_eq_of_le [Finite ι] {x : UltraNorm K V} {b : Basis ι K V}
    (h : x.IsOrthogonal b) {g : V ≃ₗ[K] V} (hg : ∀ i, x (g (b i)) ≤ x (b i))
    (hg' : ∀ i, x (g.symm (b i)) ≤ x (b i)) : g • x = x :=
  smul_eq_iff.2 fun v => le_antisymm
    (by simpa using h.map_le x g.toLinearMap zero_le_one (by simpa using hg) v)
    (by simpa using h.map_le x g.symm.toLinearMap zero_le_one (by simpa using hg') (g v))

variable [IsUltrametricDist K]

theorem ofBasis_apply [Finite ι] (b : Basis ι K V) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (v : V) :
    ofBasis b w hw v = ⨆ i, ‖b.repr v i‖ * w i := rfl

@[simp] theorem ofBasis_basis [Finite ι] (b : Basis ι K V) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (i : ι) :
    ofBasis b w hw (b i) = w i := by
  classical
  rw [ofBasis_apply]
  refine le_antisymm (Real.iSup_le (fun j => ?_) (hw i).le) ?_
  · rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, (hw i).le]
  · simpa using le_ciSup (f := fun j => ‖b.repr (b i) j‖ * w j) (Set.finite_range _).bddAbove i

theorem isOrthogonal_ofBasis [Finite ι] (b : Basis ι K V) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (ofBasis b w hw).IsOrthogonal b := fun v => by
  simp only [ofBasis_basis]
  rfl

private theorem exists_norm_det_le [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) :
    ∃ σ : Equiv.Perm ι, ‖A.det‖ ≤ ∏ j, ‖A (σ j) j‖ := by
  obtain ⟨σ, -, h⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.univ_nonempty (α := Equiv.Perm ι))
    fun σ => Equiv.Perm.sign σ • ∏ j, A (σ j) j
  refine ⟨σ, ?_⟩
  rw [Matrix.det_apply, ← norm_prod]
  refine h.trans_eq ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem norm_det_mul_le [Fintype ι] [DecidableEq ι] {x : UltraNorm K V}
    {b' : Basis ι K V} (h : x.IsOrthogonal b') (b : Basis ι K V) :
    ‖(b'.toMatrix b).det‖ * ∏ i, x (b' i) ≤ ∏ i, x (b i) := by
  obtain ⟨σ, hσ⟩ := exists_norm_det_le (b'.toMatrix b)
  calc _ ≤ (∏ j, ‖b'.toMatrix b (σ j) j‖) * ∏ j, x (b' (σ j)) := by
        rw [Equiv.prod_comp σ fun i => x (b' i)]
        gcongr
    _ = ∏ j, ‖b'.toMatrix b (σ j) j‖ * x (b' (σ j)) := Finset.prod_mul_distrib.symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => h.repr_le _ _

theorem exists_perm_forall_eq [Finite ι] (b b' : Basis ι K V) :
    ∃ (σ : Equiv.Perm ι) (c : ι → Kˣ), ∀ x : UltraNorm K V, x.IsOrthogonal b → x.IsOrthogonal b' →
      ∀ j, x (b j) = ‖(c j : K)‖ * x (b' (σ j)) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨σ, hσ⟩ := exists_norm_det_le (b'.toMatrix b)
  have hd : ‖(b'.toMatrix b).det‖ * ‖(b.toMatrix b').det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip]
    simp
  have hd₀ : 0 < ‖(b'.toMatrix b).det‖ :=
    (norm_nonneg _).lt_of_ne fun h => by simp [← h] at hd
  have hne (j) : b'.toMatrix b (σ j) j ≠ 0 := fun h => by
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h])] at hσ
    exact hσ.not_gt hd₀
  refine ⟨σ, fun j => Units.mk0 _ (hne j), fun x hb hb' j => ?_⟩
  by_contra hj
  have h₁ : ∏ j, ‖b'.toMatrix b (σ j) j‖ * x (b' (σ j)) < ∏ j, x (b j) :=
    Finset.prod_lt_prod₀ (fun j _ => mul_pos (norm_pos_iff.2 (hne j)) (x.basis_pos _ _))
      (fun j _ => hb'.repr_le _ _) ⟨j, Finset.mem_univ j, (hb'.repr_le _ _).lt_of_ne' hj⟩
  rw [Finset.prod_mul_distrib, Equiv.prod_comp σ fun i => x (b' i)] at h₁
  have h₂ := norm_det_mul_le hb b'
  have h₃ : 0 ≤ ∏ i, x (b' i) := by positivity
  have h₄ := mul_le_mul_of_nonneg_left h₂ hd₀.le
  rw [← mul_assoc, hd, one_mul] at h₄
  exact (h₄.trans (mul_le_mul_of_nonneg_right hσ h₃)).not_gt h₁

theorem exists_equiv_forall_smul_eq [Finite ι] (b b' : Basis ι K V) :
    ∃ (g : V ≃ₗ[K] V) (σ : Equiv.Perm ι) (c : ι → Kˣ),
      b.map g = (b'.reindex σ.symm).unitsSMul c ∧
      ∀ x : UltraNorm K V, x.IsOrthogonal b → x.IsOrthogonal b' → g • x = x := by
  obtain ⟨σ, c, h⟩ := exists_perm_forall_eq b b'
  obtain ⟨g, hg⟩ : ∃ g : V ≃ₗ[K] V, b.map g = (b'.reindex σ.symm).unitsSMul c :=
    ⟨b.equiv ((b'.reindex σ.symm).unitsSMul c) (Equiv.refl ι), by simp⟩
  refine ⟨g, σ, c, hg, fun x hb hb' => hb.smul_eq ?_ fun i => ?_⟩
  · rw [hg]
    exact (hb'.reindex _).unitsSMul c
  · rw [← b.map_apply, hg, Basis.unitsSMul_apply, Units.smul_def, x.map_smul, h x hb hb' i]
    simp

end UltraNorm

end Science.Buildings
