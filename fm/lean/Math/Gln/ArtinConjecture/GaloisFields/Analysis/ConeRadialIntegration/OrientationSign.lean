import Gln.ArtinConjecture.GaloisFields.Analysis.ConeRadialIntegration.Integrand
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ConeRadialIntegral

theorem null_level {n : ℕ} (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (h : ∃ t, ℓ t ≠ c) :
    volume {t : Fin n → ℝ | ℓ t = c} = 0 := by
  let A : AffineSubspace ℝ (Fin n → ℝ) :=
    { carrier := {t | ℓ t = c}
      smul_vsub_vadd_mem' := by
        intro r p1 p2 p3 h1 h2 h3
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, smul_eq_mul] at *
        rw [h1, h2, h3]; ring }
  have hA : A ≠ ⊤ := by
    intro hA; obtain ⟨t, ht⟩ := h
    have : t ∈ A := hA ▸ AffineSubspace.mem_top ℝ _ t
    exact ht this
  exact Measure.addHaar_affineSubspace volume A hA

theorem simp_ae (n : ℕ) : openStdSimplexCoords n =ᵐ[volume] Setup.simp n := by
  rw [ae_eq_set]
  constructor
  · have : openStdSimplexCoords n \ Setup.simp n = ∅ := by
      ext t; simp only [Set.mem_diff, openStdSimplexCoords, Setup.simp, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, h3⟩; exact h3 ⟨fun i => (h1 i).le, h2.le⟩
    rw [this, measure_empty]
  · apply measure_mono_null (t := (⋃ i, {t : Fin n → ℝ | LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i t = 0}) ∪
      {t | (∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) t = 1})
    · rintro t ⟨⟨h1, h2⟩, h3⟩
      simp only [openStdSimplexCoords, Set.mem_ofPred_eq, not_and_or, not_forall, not_lt] at h3
      rcases h3 with ⟨i, hi⟩ | h3
      · left; exact Set.mem_iUnion.mpr ⟨i, le_antisymm hi (h1 i)⟩
      · right; simp only [Set.mem_ofPred_eq]; rw [LinearMap.sum_apply]; simp only [LinearMap.proj_apply]
        exact le_antisymm h2 h3
    · apply measure_union_null
      · apply measure_iUnion_null; intro i
        exact null_level _ 0 ⟨fun _ => 1, by simp⟩
      · exact null_level _ 1 ⟨0, by simp⟩

def γg (q q' m : ℕ) (h : q + q' + 1 = m) : Unit ⊕ Fin q' ⊕ Fin q ≃ Fin m :=
  ((Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1)) (finSumFinEquiv (m := q') (n := q))).trans
    finSumFinEquiv).trans ((finCongr (by omega : 1 + (q' + q) = q + q' + 1)).trans (finCongr h))

def εg {K : Type} [Field K] {N : ℕ} (Φ : Finset (K →+* ℂ)) (q q' : ℕ) (b : Unit ⊕ Fin q' ⊕ Fin q ≃ ↥Φ × Fin N × Fin N)
    (o : Fin (Fintype.card (↥Φ × Fin N × Fin N)) ≃ ↥Φ × Fin N × Fin N) : ℤˣ :=
  if h : q + q' + 1 = Fintype.card (↥Φ × Fin N × Fin N) then
    Equiv.Perm.sign ((b.trans o.symm).symm.trans (γg q q' _ h)) else 1

theorem εg_congr {K : Type} [Field K] {N : ℕ} {Φ Φ' : Finset (K →+* ℂ)} {q q₁ q' q₁' : ℕ}
    {b : Unit ⊕ Fin q' ⊕ Fin q ≃ ↥Φ × Fin N × Fin N} {b' : Unit ⊕ Fin q₁' ⊕ Fin q₁ ≃ ↥Φ' × Fin N × Fin N}
    {o : Fin (Fintype.card (↥Φ × Fin N × Fin N)) ≃ ↥Φ × Fin N × Fin N}
    {o' : Fin (Fintype.card (↥Φ' × Fin N × Fin N)) ≃ ↥Φ' × Fin N × Fin N}
    (h1 : Φ = Φ') (h2 : q = q₁) (h3 : q' = q₁') (hb : HEq b b') (ho : HEq o o') :
    εg Φ q q' b o = εg Φ' q₁ q₁' b' o' := by
  subst h1; subst h2; subst h3; cases hb; cases ho; rfl

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
variable (hq : X.q + X.q' + 1 = Fintype.card X.ι) (σ : Fin (Fintype.card X.ι) → X.Z)

theorem det_vertices_eq_sign_mul_det (o : Fin (Fintype.card X.ι) ≃ X.ι) : (bH X).det (V X hq σ) =
    ((εg X.Φ X.q X.q' X.b₀ o : ℤ) : ℝ) *
      Matrix.det (Matrix.of fun i j : Fin (Fintype.card X.ι) => (σ j).1 (o i).1 (o i).2.1 (o i).2.2) := by
  rw [εg, dif_pos hq, Module.Basis.det_apply]
  set M := Matrix.of fun i j : Fin (Fintype.card X.ι) => (σ j).1 (o i).1 (o i).2.1 (o i).2.2
  have hT : (bH X).toMatrix (V X hq σ) = (M.submatrix id ((X.b₀.trans o.symm).symm.trans (γ X hq))).submatrix
      (X.b₀.trans o.symm) (X.b₀.trans o.symm) := by
    ext i j
    rw [Module.Basis.toMatrix_apply, bH_repr_eq_entry, ← V_γ X hq σ]
    simp [M, γ]
  rw [hT, det_submatrix_equiv_self, det_permute']
  simp [γ, γg]

end ArtinGaloisProofs.ConeRadialIntegral
