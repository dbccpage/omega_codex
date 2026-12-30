import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.CornerWeight
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ E : Type} [Field k] [Group Γ] [AddCommGroup E] [Module k E] (X : Γ →* MatrixVectorAlgebra n k)

omit [Group Γ] in
theorem isLowerOffBlock_single_indexPair (r : OffBlockIndexPair n C.edge) : IsLowerOffBlock C.edge (Matrix.single r.1.2 r.1.1 (1 : k)) := isLowerOffBlock_single ⟨r.2.2, r.2.1⟩

variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
  (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y)
  (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (hy : ∀ g h, ∀ a ∈ hMod' C k, y (g * h) a = y g a + y h (act X g a))
  (hinv : ∀ g, (toMat 0 (X g).y).charpoly.Separable → ∀ a ∈ hMod' C k, act X g a = a → y g a = 0)
  (hyγ : ∀ a ∈ hMod' C k, y γ a = 0)
  (R : LowerOffBlockSubmodule C k →ₗ[k] (Γ →₀ k)) (hR : Λ C X ∘ₗ R = LinearMap.id)
include hγ hind hspan hy hinv hyγ hR

theorem Φ_corner (q : LowerOffBlockSubmodule C k) :
    Ψ y (Matrix.single (E0 C) (E1 C) 1) (R q) =
      ((q : Mat n k) (E1 C) (E0 C)) • Ψ y (Matrix.single (E0 C) (E1 C) 1) (R ⟨Matrix.single (E1 C) (E0 C) 1,
        isLowerOffBlock_single (by simp [j0])⟩) := by
  classical
  have hq : ∑ r : OffBlockIndexPair n C.edge, lowerOffBlockVec C.edge (q : Mat n k) r • (⟨Matrix.single r.1.2 r.1.1 1, isLowerOffBlock_single_indexPair r⟩ : LowerOffBlockSubmodule C k) = q := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    exact (eq_sum_single_M q.2).symm
  have key : ∀ q' : LowerOffBlockSubmodule C k, (ΨL y (Matrix.single (E0 C) (E1 C) 1) ∘ₗ R) q' = Ψ y (Matrix.single (E0 C) (E1 C) 1) (R q') :=
    fun q' => by rw [LinearMap.comp_apply, ΨL_apply]
  have hr0 : (C.edge : ℕ) ≤ C.edge ∧ C.edge < C.edge + 1 := ⟨le_rfl, Nat.lt_succ_self _⟩
  let r0 : OffBlockIndexPair n C.edge := ⟨(E0 C, E1 C), hr0⟩
  have hz : ∀ r : OffBlockIndexPair n C.edge, r ≠ r0 →
      (ΨL y (Matrix.single (E0 C) (E1 C) 1) ∘ₗ R) ⟨Matrix.single r.1.2 r.1.1 1, isLowerOffBlock_single_indexPair r⟩ = 0 := by
    intro r hr
    rw [key]
    refine Φ_corner_weight X γ hγ hind hspan y hy hinv hyγ R hR ⟨r.2.2, r.2.1⟩ (fun h => hr (Subtype.ext ?_))
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  calc Ψ y (Matrix.single (E0 C) (E1 C) 1) (R q) = (ΨL y (Matrix.single (E0 C) (E1 C) 1) ∘ₗ R) q := (key q).symm
    _ = (ΨL y (Matrix.single (E0 C) (E1 C) 1) ∘ₗ R) (∑ r : OffBlockIndexPair n C.edge, lowerOffBlockVec C.edge (q : Mat n k) r •
          (⟨Matrix.single r.1.2 r.1.1 1, isLowerOffBlock_single_indexPair r⟩ : LowerOffBlockSubmodule C k)) := by rw [hq]
    _ = ∑ r : OffBlockIndexPair n C.edge, lowerOffBlockVec C.edge (q : Mat n k) r •
          (ΨL y (Matrix.single (E0 C) (E1 C) 1) ∘ₗ R) ⟨Matrix.single r.1.2 r.1.1 1, isLowerOffBlock_single_indexPair r⟩ := by
        rw [map_sum]; simp only [map_smul]
    _ = lowerOffBlockVec C.edge (q : Mat n k) r0 •
          (ΨL y (Matrix.single (E0 C) (E1 C) 1) ∘ₗ R) ⟨Matrix.single r0.1.2 r0.1.1 1, isLowerOffBlock_single_indexPair r0⟩ :=
        Finset.sum_eq_single r0 (fun r _ hr => by rw [hz r hr, smul_zero]) (by simp)
    _ = _ := by rw [key]; rfl

theorem Φ_formula {p : Mat n k} (hp : IsUpperOffBlock C.edge p) (q : LowerOffBlockSubmodule C k) :
    Ψ y p (R q) = (p (E0 C) (E1 C) * (q : Mat n k) (E1 C) (E0 C)) •
      Ψ y (Matrix.single (E0 C) (E1 C) 1) (R ⟨Matrix.single (E1 C) (E0 C) 1, isLowerOffBlock_single (by simp [j0])⟩) := by
  set c := Ψ y (Matrix.single (E0 C) (E1 C) 1) (R ⟨Matrix.single (E1 C) (E0 C) 1, isLowerOffBlock_single (by simp [j0])⟩)
  let W : Submodule k (Mat n k) :=
    { carrier := {p | IsUpperOffBlock C.edge p ∧ ∀ q : LowerOffBlockSubmodule C k, Ψ y p (R q) = (p (E0 C) (E1 C) * (q : Mat n k) (E1 C) (E0 C)) • c}
      add_mem' := fun {a b} ha hb => ⟨fun i l h => by rw [Matrix.add_apply, ha.1 i l h, hb.1 i l h, add_zero],
        fun q => by rw [Ψ_add_left, ha.2 q, hb.2 q, Matrix.add_apply, ← add_smul, add_mul]⟩
      zero_mem' := ⟨fun _ _ _ => rfl, fun q => by rw [Ψ_zero_left]; simp⟩
      smul_mem' := fun t a ha => ⟨fun i l h => by rw [Matrix.smul_apply, ha.1 i l h, smul_zero],
        fun q => by rw [Ψ_smul_left, ha.2 q, smul_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc]⟩ }
  have hWs : ∀ g, ∀ Y ∈ W, Up (X g) * Y * Up (X g⁻¹) ∈ W := by
    intro g Y hY
    refine ⟨isUpperOffBlock_conj X g⁻¹ (by simpa using hY.1) |> fun h => by simpa using h, fun q => ?_⟩
    have h1 := Φ_inv X γ hγ hind hspan y hy hinv hyγ R hR hY.1 g⁻¹ q
    rw [inv_inv] at h1
    rw [h1, hY.2, Bc_val_eq_conj, inv_inv, cornerP _ _ hY.1, cornerM _ _ q.2]
    congr 1
    have h00 := diag_inv_mul X g (E0 C)
    have h11 := diag_inv_mul X g (E1 C)
    linear_combination (0 : k) * h00
  have hc : Matrix.single (E0 C) (E1 C) 1 ∈ W := ⟨isUpperOffBlock_single (by simp [j0]), fun q => by
    rw [Φ_corner X γ hγ hind hspan y hy hinv hyγ R hR q]; simp [c]⟩
  exact (gen_P X γ hγ hind hspan W hWs (fun Y hY => hY.1) hc hp).2 q

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
