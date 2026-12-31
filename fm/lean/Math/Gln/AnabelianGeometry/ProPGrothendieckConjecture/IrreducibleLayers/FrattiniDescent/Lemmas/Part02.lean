import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements

noncomputable section
namespace ProPGrothendieck.IR
open Matrix PowerSeries

private theorem exists_eq_X_smul_of_map_constantCoeff_eq_zero {K n : Type} [Field K] (Y : Matrix n n K⟦X⟧) (h : Y.map constantCoeff = 0) :
    ∃ Y' : Matrix n n K⟦X⟧, Y = (X : K⟦X⟧) • Y' ∧ Y'.map constantCoeff = Y.map (coeff 1) := by
  have : ∀ a b, ∃ y, Y a b = X * y := fun a b => X_dvd_iff.2 (congrFun (congrFun h a) b)
  choose y hy using this
  refine ⟨of y, by ext1 a b; simp [hy], ?_⟩
  ext a b
  simp only [map_apply, of_apply, hy]
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]

private theorem map_coeff_one_matrix_mul {K n : Type} [Field K] [Fintype n] (Y Z : Matrix n n K⟦X⟧) :
    (Y * Z).map (coeff 1) = Y.map (coeff 1) * Z.map constantCoeff + Y.map constantCoeff * Z.map (coeff 1) := by
  ext a b
  simp [mul_apply, coeff_one_mul, Finset.sum_add_distrib, mul_comm]

private def matrixOrderReduction {K n : Type} [Field K] [Fintype n] [DecidableEq n] (A : Subalgebra K⟦X⟧ (Matrix n n K⟦X⟧)) : Subalgebra K (Matrix n n K) where
  carrier := {Y | ∃ Z ∈ A, Z.map constantCoeff = Y}
  mul_mem' := by
    rintro _ _ ⟨Y, hY, rfl⟩ ⟨Z, hZ, rfl⟩
    exact ⟨_, A.mul_mem hY hZ, Matrix.map_mul⟩
  add_mem' := by
    rintro _ _ ⟨Y, hY, rfl⟩ ⟨Z, hZ, rfl⟩
    exact ⟨_, A.add_mem hY hZ, by ext; simp⟩
  algebraMap_mem' c := ⟨_, A.algebraMap_mem (C c), by
    ext a b
    simp only [map_apply, algebraMap_matrix_apply]
    split_ifs <;> simp⟩

private theorem mem_subalgebra_of_orderReduction_surjective_via_nakayama {K n : Type} [Field K] [Fintype n] [DecidableEq n] (A : Subalgebra K⟦X⟧ (Matrix n n K⟦X⟧))
    (h : ∀ Y, Y ∈ matrixOrderReduction A) (Y : Matrix n n K⟦X⟧) : Y ∈ A := by
  have : (⊤ : Submodule K⟦X⟧ (Matrix n n K⟦X⟧)) ≤ A.toSubmodule := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal K⟦X⟧) Module.Finite.fg_top
      (IsLocalRing.maximalIdeal_le_jacobson _) fun Y _ => ?_
    obtain ⟨Z, hZ, e⟩ := h (Y.map constantCoeff)
    obtain ⟨Y', h1, -⟩ := exists_eq_X_smul_of_map_constantCoeff_eq_zero (Y - Z) (by
      ext a b
      have := congrFun (congrFun e a) b
      simp only [map_apply] at this
      simp [this])
    rw [show Y = Z + (X : K⟦X⟧) • Y' by rw [← h1]; abel]
    refine Submodule.add_mem_sup hZ (Submodule.smul_mem_smul ?_ trivial)
    rw [maximalIdeal_eq_span_X]
    exact Ideal.subset_span rfl
  exact this trivial

private theorem mem_subalgebra_of_saturated {K N I : Type} [Field K] [Fintype I] [DecidableEq I] {r : ℕ} (ρ : N → Matrix (Fin r × I) (Fin r × I) K⟦X⟧)
    (σ : N → I → Matrix (Fin r) (Fin r) K) (h0 : ∀ u, (ρ u).map constantCoeff = blockDiagonal (σ u)) (hs : Submodule.span K (Set.range σ) = ⊤)
    (hl : ∀ i j, Relation.ReflTransGen (fun i j => ∀ Z, ∃ u, (of fun a b => coeff 1 (ρ u (a, i) (b, j))) ≠ Z * σ u j - σ u i * Z) i j)
    (A : Subalgebra K⟦X⟧ (Matrix (Fin r × I) (Fin r × I) K⟦X⟧)) (hA : ∀ u, ρ u ∈ A) (sat : ∀ Y, (X : K⟦X⟧) • Y ∈ A → Y ∈ A) (Y) : Y ∈ A := by
  have hb : ∀ s : I → Matrix (Fin r) (Fin r) K, blockDiagonal s ∈ matrixOrderReduction A := by
    intro s
    have : s ∈ Submodule.span K (Set.range σ) := hs ▸ trivial
    induction this using Submodule.span_induction with
    | mem _ h => obtain ⟨u, rfl⟩ := h; exact ⟨_, hA u, h0 u⟩
    | zero => rw [blockDiagonal_zero]; exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [blockDiagonal_add]; exact add_mem h1 h2
    | smul c _ _ h => rw [blockDiagonal_smul]; exact Subalgebra.smul_mem _ h c
  have hr : ∀ i c d, single (c, i) (d, i) (1 : K) ∈ matrixOrderReduction A := by
    intro i c d
    convert hb (Pi.single i (single c d 1)) using 1
    ext ⟨a, k⟩ ⟨b, l⟩
    simp only [blockDiagonal_apply, single_apply, Prod.mk.injEq]
    by_cases h1 : k = l
    · subst h1
      by_cases h2 : i = k
      · subst h2; simp [single_apply]
      · simp [h2]
    · rw [if_neg h1, if_neg]
      rintro ⟨⟨-, rfl⟩, -, rfl⟩
      exact h1 rfl
  have ht : ∀ i j c d, single (c, i) (d, j) (1 : K) ∈ matrixOrderReduction A := by
    intro i j
    induction hl i j with
    | refl => exact hr i
    | @tail j k _ h ih =>
      intro c d
      by_cases hjk : j = k
      · subst hjk; exact ih c d
      obtain ⟨E, hE, e⟩ := hb (Pi.single k 1)
      obtain ⟨u, hu⟩ := h (of fun a b => coeff 1 (E (a, j) (b, k)))
      obtain ⟨Y', h1, h2⟩ := exists_eq_X_smul_of_map_constantCoeff_eq_zero (ρ u * E - E * ρ u) (by
        rw [Matrix.map_sub _ (by simp), Matrix.map_mul, Matrix.map_mul, h0, e, ← blockDiagonal_mul, ← blockDiagonal_mul, sub_eq_zero]
        congr 1
        ext1 l
        by_cases hl : l = k
        · subst hl; simp
        · simp [Pi.single_eq_of_ne hl])
      have hY : Y'.map constantCoeff ∈ matrixOrderReduction A := ⟨Y', sat _ (h1 ▸ sub_mem (mul_mem (hA u) hE) (mul_mem hE (hA u))), rfl⟩
      have : ∃ a b, Y'.map constantCoeff (a, j) (b, k) ≠ 0 := by
        by_contra! H
        apply hu
        ext a b
        have := H a b
        rw [h2, Matrix.map_sub _ (by simp), map_coeff_one_matrix_mul, map_coeff_one_matrix_mul, h0, e] at this
        simp [mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, Pi.single_eq_of_ne hjk, one_apply] at this ⊢
        linear_combination this
      obtain ⟨a, b, hab⟩ := this
      have := Subalgebra.smul_mem _ (mul_mem (mul_mem (ih c a) hY) (hr k b d)) (Y'.map constantCoeff (a, j) (b, k))⁻¹
      rwa [single_mul_mul_single, smul_single, one_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ hab] at this
  refine mem_subalgebra_of_orderReduction_surjective_via_nakayama A (fun Y => ?_) Y
  rw [matrix_eq_sum_single Y]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  have := Subalgebra.smul_mem _ (ht a.2 b.2 a.1 b.1) (Y a b)
  rwa [smul_single, smul_eq_mul, mul_one] at this

theorem linkedBlocks_holds : LinkedBlocksStatement := by
  intro K L N I _ _ _ _ _ _ _ r ρ σ h0 hs hl
  set W := Submodule.span L (Set.range fun u => (ρ u).map (algebraMap _ L)) with hW
  let φ := (Algebra.ofId K⟦X⟧ L).mapMatrix (m := Fin r × I)
  let S := Algebra.adjoin L (Set.range fun u => (ρ u).map (algebraMap _ L))
  have hS : S.toSubmodule = W := by
    rw [Algebra.adjoin_eq_span, hW]
    congr 1
    have : (Set.range fun u => (ρ u).map (algebraMap _ L)) = ((MonoidHom.mrange (φ.toRingHom.toMonoidHom.comp ρ) : Submonoid _) : Set (Matrix (Fin r × I) (Fin r × I) L)) := rfl
    rw [this, Submonoid.closure_eq]
  have key := mem_subalgebra_of_saturated ρ σ h0 hs hl ((S.restrictScalars K⟦X⟧).comap φ) (fun u => Algebra.subset_adjoin ⟨u, rfl⟩) (by
    intro Y hY
    have hx : algebraMap K⟦X⟧ L X ≠ 0 := by simp [X_ne_zero]
    have h1 : φ ((X : K⟦X⟧) • Y) ∈ S := hY
    have := S.smul_mem h1 (algebraMap K⟦X⟧ L X)⁻¹
    rwa [map_smul, ← algebraMap_smul L (X : K⟦X⟧), smul_smul, inv_mul_cancel₀ hx, one_smul] at this)
  rw [← hS, eq_top_iff]
  intro Y _
  rw [matrix_eq_sum_single Y]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  have h1 : φ (single a b 1) ∈ S := key _
  have h2 : φ (single a b 1) = single a b 1 := by simp [φ]
  have := S.smul_mem h1 (Y a b)
  rwa [h2, smul_single, smul_eq_mul, mul_one] at this
end ProPGrothendieck.IR
