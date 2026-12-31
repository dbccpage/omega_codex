import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Rows
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.TensorsAndAdjoint
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.FrameShape
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace O
open Raw
variable {r g N : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (ix : Fin r × Fin (g + g) ≃ Fin (N + N)) (o : Fin r)

def bk (M : Fin r → Fin r → Mx g S) : Mx N S := of fun i j => M (ix.symm i).1 (ix.symm j).1 (ix.symm i).2 (ix.symm j).2
def dg (M : Fin r → Mx g S) : Mx N S := bk ix fun a b => if a = b then M a else 0
def cl (M : Fin r → Mx g S) : Mx N S := bk ix fun a b => if b = o then M a else 0
theorem blockMatrix_apply_index (M : Fin r → Fin r → Mx g S) (s t) : bk ix M (ix s) (ix t) = M s.1 t.1 s.2 t.2 := by simp [bk]
theorem blockMatrix_ext {A B : Mx N S} (h : ∀ s t, A (ix s) (ix t) = B (ix s) (ix t)) : A = B :=
  Matrix.ext fun i j => by simpa using h (ix.symm i) (ix.symm j)
theorem blockDiagonal_apply_index (M : Fin r → Mx g S) (s t) : dg ix M (ix s) (ix t) = if s.1 = t.1 then M s.1 s.2 t.2 else 0 := by
  rw [dg, blockMatrix_apply_index]; split_ifs <;> rfl
theorem columnBlocks_apply (M : Fin r → Mx g S) (s t) : cl ix o M (ix s) (ix t) = if t.1 = o then M s.1 s.2 t.2 else 0 := by
  rw [cl, blockMatrix_apply_index]; split_ifs <;> rfl
theorem blockMatrix_mul₁₀ (M M' : Fin r → Fin r → Mx g S) : bk ix M * bk ix M' = bk ix fun a c => ∑ b, M a b * M' b c := blockMatrix_ext ix fun s t => by
  rw [mul_apply, ← ix.sum_comp, Fintype.sum_prod_type]
  simp only [blockMatrix_apply_index, Matrix.sum_apply, mul_apply]
theorem diagonalBlocks_mul_diagonalBlocks (A B : Fin r → Mx g S) : dg ix A * dg ix B = dg ix fun a => A a * B a := by
  rw [dg, dg, blockMatrix_mul₁₀, dg]
  congr 1
  funext a c
  rw [Finset.sum_eq_single a (fun b _ h => by simp [h.symm]) (by simp)]
  simp
theorem diagonalBlocks_mul_columnBlocks (A B : Fin r → Mx g S) : dg ix A * cl ix o B = cl ix o fun a => A a * B a := by
  rw [dg, cl, blockMatrix_mul₁₀, cl]; simp
theorem blockColumn_mul_blockDiagonal (A B : Fin r → Mx g S) : cl ix o A * dg ix B = cl ix o fun a => A a * B o := by
  rw [dg, cl, blockMatrix_mul₁₀, cl]
  congr 1
  funext a c
  rw [Finset.sum_eq_single o (fun b _ h => by simp [h]) (by simp)]
  simp [eq_comm]
theorem diagonalBlocks_transpose (A : Fin r → Mx g S) : (dg ix A)ᵀ = dg ix fun a => (A a)ᵀ := blockMatrix_ext ix fun ⟨a, i⟩ ⟨b, j⟩ => by
  rw [transpose_apply, blockDiagonal_apply_index, blockDiagonal_apply_index]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]
theorem diagonalBlocks_one : dg ix (fun _ => (1 : Mx g S)) = 1 := blockMatrix_ext ix fun ⟨a, i⟩ ⟨b, j⟩ => by
  rw [blockDiagonal_apply_index]; simp [one_apply, ite_and]
theorem diagonalBlocks_inv {A : Fin r → Mx g S} (h : ∀ a, IsUnit (A a).det) : (dg ix A)⁻¹ = dg ix fun a => (A a)⁻¹ :=
  inv_eq_right_inv (by rw [diagonalBlocks_mul_diagonalBlocks, funext fun a => mul_nonsing_inv _ (h a), diagonalBlocks_one])
theorem diagonalBlocks_map (f : S → S') (h : f 0 = 0) (A : Fin r → Mx g S) : (dg ix A).map f = dg ix fun a => (A a).map f := blockMatrix_ext ix fun s t => by
  rw [map_apply, blockDiagonal_apply_index, blockDiagonal_apply_index, apply_ite f, h, map_apply]
theorem cl_map (f : S → S') (h : f 0 = 0) (A : Fin r → Mx g S) : (cl ix o A).map f = cl ix o fun a => (A a).map f := blockMatrix_ext ix fun s t => by
  rw [map_apply, columnBlocks_apply, columnBlocks_apply, apply_ite f, h, map_apply]
theorem blockDiagonal_mulVec₂ (A : Fin r → Mx g S) (v) (a) : (fun s => (dg ix A *ᵥ v) (ix (a, s))) = A a *ᵥ fun t => v (ix (a, t)) := funext fun s => by
  rw [mulVec, dotProduct, ← ix.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single a (fun b _ h => by simp [blockDiagonal_apply_index, h.symm]) (by simp)]
  simp [blockDiagonal_apply_index, mulVec, dotProduct]

def projectionDatum (k : ℕ) : Fin k × Bool ≃ Fin (2 * k) where
  toFun x := ⟨2 * x.1 + x.2.toNat, by have := x.1.2; have := x.2.toNat_le; omega⟩
  invFun x := (⟨x / 2, by have := x.2; omega⟩, decide (x.1 % 2 = 1))
  left_inv := fun ⟨t, b⟩ => by cases b <;> simp [Fin.ext_iff] <;> omega
  right_inv x := by
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Fin.ext_iff, h] <;> omega
theorem tensorPower_two (M B : Mx g S) : slotwiseTensorAction (fun _ => M) (fun s : Fin (2 * 1) → _ => B (s 1) (s 0)) = fun s => (M * B * Mᵀ) (s 1) (s 0) := by
  have := Z.tensorPower_prod_pairs M (fun _ => Bᵀ) (projectionDatum 1)
  simp only [Fin.prod_univ_one] at this
  refine this.trans (funext fun s => ?_)
  rw [← transpose_apply (M * B * Mᵀ), transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rfl
theorem tensorPower_blockColumn (A B : Fin r → Mx g S) : slotwiseTensorAction (fun _ => dg ix A) (fun s : Fin (2 * 1) → _ => cl ix o B (s 1) (s 0)) =
    fun s => cl ix o (fun a => A a * B a * (A o)ᵀ) (s 1) (s 0) := by rw [tensorPower_two, diagonalBlocks_transpose, diagonalBlocks_mul_columnBlocks, blockColumn_mul_blockDiagonal]
theorem two_cl (hE : StandardAlternatingMatrix₂ ℤ N = dg ix fun _ => StandardAlternatingMatrix₂ ℤ g) (φ : Fin r → Mx g ℤ) :
    (fun s => (two (cl ix o φ) s : S)) = fun s => cl ix o (fun a => (φ a).map (↑) * StandardAlternatingMatrix₂ S g) (s 1) (s 0) := funext fun s => by
  rw [two, bil, transpose_apply, hE, blockColumn_mul_blockDiagonal, ← map_apply (f := ((↑) : ℤ → S)), cl_map _ _ _ Int.cast_zero]
  congr 1
  funext a
  rw [← Z.map_standardSymplectic (Int.castRingHom S)]
  exact Matrix.map_mul (f := Int.castRingHom S)

variable {K₀ : IntermediateField ℚ ℂ} {n l : ℕ} {Φ : Raw K₀ n g}
theorem lefschetz_pow {z} {φ : Mx g ℤ} (h : Hom Φ z z φ) (k) : Lef Φ z (pow (two φ) k) :=
  Submodule.subset_span ⟨projectionDatum k, fun _ => φ, fun _ => h, funext fun s => by rw [pow, Int.cast_prod]; rfl⟩
theorem per_top (z i j) : (2 * Real.pi * I : ℂ) * Φ.per z (Fin.castAdd g i) j = Φ.P z i j := congr_fun₂ (Z.top_per (Φ := Φ) z) i j
theorem hom_iff {z z'} (u : IsUnit (Φ.per z).det) (φ : Mx g ℤ) :
    Hom Φ z z' φ ↔ ∀ i j, (Φ.per z' * φ.map ((↑) : ℤ → ℂ) * (Φ.per z)⁻¹) (Fin.castAdd g i) (Fin.natAdd g j) = 0 := by
  obtain ⟨M, e⟩ : ∃ M, Φ.per z' * φ.map ((↑) : ℤ → ℂ) = M * Φ.per z := ⟨_, (nonsing_inv_mul_cancel_right _ _ u).symm⟩
  have a : ∀ i j, (Φ.P z' * φ.map ((↑) : ℤ → ℂ)) i j = (2 * Real.pi * I : ℂ) * (M (Fin.castAdd g i) ᵥ* Φ.per z) j := fun i j => by
    have := congr_fun₂ e (Fin.castAdd g i) j
    simp only [mul_apply, vecMul, dotProduct, ← per_top, mul_assoc, ← Finset.mul_sum] at this ⊢
    rw [this]
  have b : ∀ (A : Mat ℂ g) i j, (A * Φ.P z) i j = (2 * Real.pi * I : ℂ) * (Fin.append (A i) 0 ᵥ* Φ.per z) j := fun A i j => by
    simp [mul_apply, vecMul, dotProduct, ← per_top, Fin.sum_univ_add, Finset.mul_sum, mul_left_comm, -Fin.natAdd_eq_addNat]
  rw [e, mul_nonsing_inv_cancel_right _ _ u]
  refine ⟨fun ⟨A, h⟩ i j => ?_, fun h => ⟨of fun i j => M (Fin.castAdd g i) (Fin.castAdd g j), Matrix.ext fun i j => ?_⟩⟩
  · rw [vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u) (funext fun j => mul_left_cancel₀ two_pi_I_ne_zero
      ((a i j).symm.trans ((congr_fun₂ h i j).trans (b A i j)))), Fin.append_right]
    rfl
  · refine (a i j).trans (Eq.trans ?_ (b _ i j).symm)
    congr 2
    funext t
    cases t using Fin.addCases
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]; exact h _ _
theorem symplecticMatrix_castAdd_natAdd₂ (i : Fin g) : StandardAlternatingMatrix₂ S g (Fin.castAdd g i) (Fin.natAdd g i) = 1 := by simp [StandardAlternatingMatrix₂, -Fin.natAdd_eq_addNat]
theorem ne_of_symplecticMatrix_eq_one {s t} (h : StandardAlternatingMatrix₂ ℤ N s t = 1) : (∀ j, s ≠ Fin.natAdd N j) ∧ ∀ i, t ≠ Fin.castAdd N i := by
  constructor <;> rintro i rfl
  · cases t using Fin.addCases <;> simp [StandardAlternatingMatrix₂, one_apply, -Fin.natAdd_eq_addNat] at h
    split_ifs at h <;> omega
  · cases s using Fin.addCases <;> simp [StandardAlternatingMatrix₂, one_apply, -Fin.natAdd_eq_addNat] at h
    split_ifs at h <;> omega
theorem cl_up (hE : StandardAlternatingMatrix₂ ℤ N = dg ix fun _ => StandardAlternatingMatrix₂ ℤ g) {M : Fin r → Mx g S} (h : ∀ a i j, M a (Fin.castAdd g i) (Fin.natAdd g j) = 0) (i j) :
    cl ix o M (Fin.castAdd N i) (Fin.natAdd N j) = 0 := by
  have k := fun a i => ne_of_symplecticMatrix_eq_one (s := ix (a, Fin.castAdd g i)) (t := ix (a, Fin.natAdd g i)) (by rw [hE, blockDiagonal_apply_index, if_pos rfl, symplecticMatrix_castAdd_natAdd₂])
  obtain ⟨⟨a, s⟩, e⟩ := ix.surjective (Fin.castAdd N i)
  obtain ⟨⟨b, t⟩, e'⟩ := ix.surjective (Fin.natAdd N j)
  cases s using Fin.addCases
  · cases t using Fin.addCases
    · exact ((k _ _).1 _ e').elim
    · rw [← e, ← e', columnBlocks_apply, h, ite_self]
  · exact ((k _ _).2 _ e).elim

end O
end MumfordTateTateForms.LG.LevelRing
