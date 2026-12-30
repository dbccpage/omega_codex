import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Dimension

open RankModule

namespace ValuedModule

variable {R : Type} [CommRing R] {M : ValuedModule R} [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]

attribute [local simp] Sub.mem_map_selectionMatrix Fin.exists_fin_succ_pi funext_iff

attribute [local simp] Matrix.onTuples_apply Fin.sum_univ_three in
variable (M) in
def _root_.ValuedModule.End : Subalgebra R (Module.End R M.Carrier) where
  carrier := {f | ∃ Γ : M.Sub (Fin 2), ∀ x, x ∈ Γ ↔ f (x 0) = x 1}
  mul_mem' := by
    rintro f g ⟨Γ, hΓ⟩ ⟨Δ, hΔ⟩
    let T : M.Sub (Fin 3) :=
      Γ.comap (.selectionMatrix R ![2, 1]) ⊓ Δ.comap (.selectionMatrix R ![0, 2])
    exact ⟨T.map (.selectionMatrix R ![0, 1]), by simp [T, hΓ, hΔ]⟩
  add_mem' := by
    rintro f g ⟨Γ, hΓ⟩ ⟨Δ, hΔ⟩
    let T : M.Sub (Fin 3) := Γ.comap !![1, 0, 0; 0, 1, -1] ⊓ Δ.comap (.selectionMatrix R ![0, 2])
    exact ⟨T.map (.selectionMatrix R ![0, 1]), by simp [T, hΓ, hΔ, eq_add_neg_iff_add_eq]⟩
  algebraMap_mem' c := ⟨.comap !![c, -1] ⊥, by simp [add_neg_eq_zero]⟩

theorem exists_graph_eq {Γ : M.Sub (Fin 2)} (total : ∀ a, ∃ x ∈ Γ, x 0 = a)
    (unique : ∀ b, ![0, b] ∈ Γ → b = 0) : ∃ f : M.End, ∀ x, x ∈ Γ ↔ f • x 0 = x 1 := by
  let p := (LinearEquiv.finTwoArrow R M.Carrier).toLinearMap ∘ₗ (points Γ).subtype
  have onto : Function.Surjective (Prod.fst ∘ p) := fun a =>
    (total a).elim fun x hx => ⟨⟨x, hx.1⟩, hx.2⟩
  have second (x y : points Γ) (eq : x.1 0 = y.1 0) : x.1 1 = y.1 1 := by
    have difference : x.1 - y.1 = ![0, x.1 1 - y.1 1] := by simp [eq]
    exact sub_eq_zero.1 (unique _ (difference ▸ sub_mem x.2 y.2))
  obtain ⟨f, graph⟩ := LinearMap.exists_range_eq_graph onto second
  have mem_iff : ∀ x, x ∈ Γ ↔ f (x 0) = x 1 := by
    simpa [p, LinearMap.range_comp, eq_comm, (finTwoArrowEquiv _).symm.surjective.forall] using!
      SetLike.ext_iff.1 graph
  exact ⟨⟨f, Γ, mem_iff⟩, mem_iff⟩

namespace Sub

variable {Λ ι κ μ : Type} [Ring Λ] (φ : Λ →+* M.End) [Fintype ι] [Fintype κ] [Fintype μ]
  (G : Matrix κ ι Λ) (A : M.Sub ι)

theorem exists_image :
    ∃ B : M.Sub κ, ∀ y, y ∈ B ↔ ∃ x ∈ A, (fun k => ∑ i, φ (G k i) • x i) = y := by
  classical
  choose Γ graph using fun k i => (φ (G k i)).2
  let T : M.Sub (ι ⊕ κ × ι) := A.comap (.selectionMatrix R .inl) ⊓
    Finset.univ.inf fun j => (Γ j.1 j.2).comap (.selectionMatrix R ![.inl j.2, .inr j])
  have mem (x z) : Sum.elim x z ∈ T ↔ x ∈ A ∧ (fun j => φ (G j.1 j.2) • x j.2) = z := by
    simp [T, mem_finset_inf, graph, Subalgebra.smul_def]
  let rows : Matrix κ (ι ⊕ κ × ι) R := .fromCols 0 (Matrix.selectionMatrix R Prod.fst).transpose
  have sum (x z) : rows.onTuples M.Carrier (Sum.elim x z) = fun k => ∑ i, z (k, i) := by
    simp [rows, funext_iff, Matrix.onTuples_apply, Matrix.selectionMatrix,
      Fintype.sum_prod_type_right]
  exact ⟨T.map rows, by simp [mem_map, Sum.exists_fun_iff_exists_elim, mem, sum, -funext_iff]⟩

noncomputable def image : M.Sub κ := (exists_image φ G A).choose

variable {φ G A}

theorem mem_image {y} : y ∈ A.image φ G ↔ ∃ x ∈ A, (fun k => ∑ i, φ (G k i) • x i) = y :=
  (exists_image φ G A).choose_spec y

@[gcongr] theorem image_mono {A' : M.Sub ι} (le : A ≤ A') : A.image φ G ≤ A'.image φ G :=
  fun _ mem => mem_image.2 ((mem_image.1 mem).imp fun _ => .imp_left (le ·))

theorem image_image (G' : Matrix μ κ Λ) : (A.image φ G).image φ G' = A.image φ (G' * G) := by
  ext
  simp only [mem_image, exists_exists_and_eq_and, Matrix.mul_apply, map_sum, map_mul,
    Finset.sum_smul, Finset.smul_sum, mul_smul, Finset.sum_comm (s := (Finset.univ : Finset κ))]

theorem map_eq_image (t : Matrix κ ι ℤ) : A.map (t.map (↑)) = A.image φ (t.map (↑)) := by
  simp [Sub.ext_iff, mem_map, mem_image, Matrix.onTuples_apply, Int.cast_smul_eq_zsmul]

@[simp] theorem image_one [DecidableEq ι] : A.image φ 1 = A := by
  simpa using (map_eq_image (φ := φ) (A := A) (1 : Matrix ι ι ℤ)).symm

end Sub

end ValuedModule
