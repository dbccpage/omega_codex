import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.MatrixFamilyReadings
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8t_gen
open ArtinGalois.Fam ArtinGalois.Fam.F8_trace ArtinGalois.Fam.F8t_gen
set_option maxHeartbeats 800000

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem map_id_mat {R : Type} [CommRing R] {a b : ℕ} (M : Matrix (Fin a) (Fin b) R) : M.map (RingHom.id R) = M :=
  Matrix.ext fun _ _ => rfl

theorem matrixAtPoint_d_mul_d (C : Cx D c H) (j : ℕ) {L : Type} [Field L] (y : bT D c →+* L)
    (hy0 : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → y t = 0) :
    (matrixFamilyAtPoint y (fun n => C.d n (j + 1)) : Matrix _ _ L) * (matrixFamilyAtPoint y (fun n => C.d n j) : Matrix _ _ L) = 0 := by
  let l : (∀ n, LevelWeightDiamondAlgebra D c n) →+* L := y.comp (levelwiseAlgebraMap D c)
  have hly : ∀ s : bS D c, l (fun n => (RingHom.id (LevelWeightDiamondAlgebra D c n)) ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)) = y (levelwiseAlgebraMap D c s) :=
    fun s => rfl
  have hl0 : ∀ s : ∀ n, LevelWeightDiamondAlgebra D c n, (∀ᶠ n in NatHyperfilter₂, s n = 0) → l s = 0 := by
    intro s hs
    apply hy0
    filter_upwards [hs] with n hn
    show algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (s n) = 0
    rw [hn, map_zero]
  by_cases h1 : ∃ r, y (ind {n | C.rk n j = r}) = 1
  · by_cases h2 : ∃ r, y (ind {n | C.rk n (j + 1) = r}) = 1
    · by_cases h3 : ∃ r, y (ind {n | C.rk n (j + 1 + 1) = r}) = 1
      · have m1 := rank_mem y hy0 _ h1
        have m2 := rank_mem y hy0 _ h2
        have m3 := rank_mem y hy0 _ h3
        rw [matrixAtPoint_eq_matrixFamilyImage y (fun n => (RingHom.id (LevelWeightDiamondAlgebra D c n) : LevelWeightDiamondAlgebra D c n → LevelWeightDiamondAlgebra D c n)) (fun n => rfl) l hly, matrixAtPoint_eq_matrixFamilyImage y (fun n => (RingHom.id (LevelWeightDiamondAlgebra D c n) : LevelWeightDiamondAlgebra D c n → LevelWeightDiamondAlgebra D c n)) (fun n => rfl) l hly,
          matrixFamilyImage_mul l hl0 (by filter_upwards [m1, m2, m3] with n a1 a2 a3; exact ⟨a1, a2, a3⟩)]
        ext p q
        simp only [matrixFamilyImage, map_id_mat, C.dd]
        simp only [Matrix.zero_apply, dite_eq_ite, ite_self]
        exact map_zero l
      · have := rankAtPoint_eq_zero y _ h3
        ext p q
        have := p.isLt
        omega
    · have := rankAtPoint_eq_zero y _ h2
      ext p q
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by have := k.isLt; omega
  · have := rankAtPoint_eq_zero y _ h1
    ext p q
    have := q.isLt
    omega

theorem bd_ge (C : Cx D c H) (i : ℕ) {L : Type} [Field L] (y : bT D c →+* L)
    (hy0 : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → y t = 0) : ∀ b ∈ C.Bc y i, b ∈ C.GeneralizedEigenvectorsAtPoint y i := by
  intro b hb
  refine ⟨?_, fun t => ⟨0, by simpa using hb⟩⟩
  cases i with
  | zero =>
    have : b = 0 := hb
    rw [this]
    exact Submodule.zero_mem _
  | succ j =>
    obtain ⟨z, rfl⟩ := hb
    show matrixFamilyAtPoint y (fun n => C.d n (j + 1)) *ᵥ (matrixFamilyAtPoint y (fun n => C.d n j) *ᵥ z) = 0
    rw [Matrix.mulVec_mulVec, matrixAtPoint_d_mul_d C j y hy0, Matrix.zero_mulVec]

theorem cohomologyDim_pos_of_null_of_occurs (C : Cx D c H) (i : ℕ) {L : Type} [Field L] (y : bT D c →+* L)
    (hy0 : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → y t = 0) (h : C.OccursInDegree i y) : 0 < C.hdim y i := by
  obtain ⟨x, hx, hxb⟩ := h
  have hle : C.Bc y i ≤ Submodule.span L (C.GeneralizedEigenvectorsAtPoint y i) := fun b hb => Submodule.subset_span (bd_ge C i y hy0 b hb)
  have hlt : C.Bc y i < Submodule.span L (C.GeneralizedEigenvectorsAtPoint y i) :=
    lt_of_le_of_ne hle fun e => hxb (by
      have hs : x ∈ Submodule.span L (C.GeneralizedEigenvectorsAtPoint y i) := Submodule.subset_span hx
      rw [← e] at hs
      exact hs)
  have := Submodule.finrank_lt_finrank_of_lt hlt
  unfold Cx.hdim
  omega

theorem trace_hom {A L : Type} [CommRing A] [CommRing L] (Y : A →+* L) {h : ℕ} (a : Matrix (Fin h) (Fin h) A) :
    Y a.trace = (a.map Y).trace := by
  simp [Matrix.trace, map_sum]

end ArtinGaloisProofs.F8t_gen
