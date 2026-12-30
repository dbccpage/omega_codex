import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.HomotopyInverse
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdempotentComplexCone
open ArtinGalois.Fam

section alg
variable {R : Type} [CommRing R] {rkW rkX rankAtPoint rkZ : ℕ → ℕ}
  {dW : ∀ i, Matrix (Fin (rkW (i + 1))) (Fin (rkW i)) R}
  {dX : ∀ i, Matrix (Fin (rkX (i + 1))) (Fin (rkX i)) R}
  {dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) R}
  {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) R}

theorem isChainMap_comp {F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} {G : ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkX i)) R}
    (hF : IsCM dY dZ F) (hG : IsCM dX dY G) : IsCM dX dZ (fun i => F i * G i) := fun i => by
  show dZ i * (F i * G i) = F (i + 1) * G (i + 1) * dX i
  rw [← Matrix.mul_assoc, hF i, Matrix.mul_assoc, hG i, ← Matrix.mul_assoc]

theorem isChainMap_id : IsCM dY dY (fun _ => (1 : Matrix (Fin (rankAtPoint _)) (Fin (rankAtPoint _)) R)) := fun i => by
  show dY i * 1 = 1 * dY i
  rw [Matrix.mul_one, Matrix.one_mul]

theorem isChainMap_sub_of_isChainMap {F G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} (hF : IsCM dY dZ F) (hG : IsCM dY dZ G) :
    IsCM dY dZ (fun i => F i - G i) := fun i => by
  show dZ i * (F i - G i) = (F (i + 1) - G (i + 1)) * dY i
  rw [Matrix.mul_sub, Matrix.sub_mul, hF i, hG i]

theorem matrixFamiliesHomotopic_refl (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R) : MatrixFamiliesHomotopic dY dZ F F :=
  ⟨fun _ => 0, by simp, fun i => by simp⟩

theorem matrixFamiliesHomotopic_congr {F G F' G' : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} (H : MatrixFamiliesHomotopic dY dZ F G)
    (h1 : ∀ i, F i = F' i) (h2 : ∀ i, G i = G' i) : MatrixFamiliesHomotopic dY dZ F' G' := by
  have e1 : F = F' := funext h1
  have e2 : G = G' := funext h2
  subst e1 e2; exact H

theorem matrixFamiliesHomotopic_of_eq {F G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} (h : ∀ i, F i = G i) : MatrixFamiliesHomotopic dY dZ F G :=
  matrixFamiliesHomotopic_congr (matrixFamiliesHomotopic_refl F) (fun _ => rfl) h

theorem matrixFamiliesHomotopic_symm {F G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} (H : MatrixFamiliesHomotopic dY dZ F G) : MatrixFamiliesHomotopic dY dZ G F := by
  obtain ⟨h, h0, hs⟩ := H
  refine ⟨fun i => -h i, ?_, fun i => ?_⟩
  · rw [Matrix.neg_mul, ← h0, neg_sub]
  · rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, ← hs i, neg_sub]

theorem matrixFamiliesHomotopic_trans {F G K : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} (H1 : MatrixFamiliesHomotopic dY dZ F G) (H2 : MatrixFamiliesHomotopic dY dZ G K) :
    MatrixFamiliesHomotopic dY dZ F K := by
  obtain ⟨h, h0, hs⟩ := H1
  obtain ⟨h', h0', hs'⟩ := H2
  refine ⟨fun i => h i + h' i, ?_, fun i => ?_⟩
  · rw [Matrix.add_mul, ← h0, ← h0']; abel
  · rw [Matrix.mul_add, Matrix.add_mul, show F (i + 1) - K (i + 1) = (F (i + 1) - G (i + 1)) + (G (i + 1) - K (i + 1))
      by abel, hs i, hs' i]; abel

theorem matrixFamiliesHomotopic_sub {F G F' G' : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} (H1 : MatrixFamiliesHomotopic dY dZ F G) (H2 : MatrixFamiliesHomotopic dY dZ F' G') :
    MatrixFamiliesHomotopic dY dZ (fun i => F i - F' i) (fun i => G i - G' i) := by
  obtain ⟨h, h0, hs⟩ := H1
  obtain ⟨h', h0', hs'⟩ := H2
  refine ⟨fun i => h i - h' i, ?_, fun i => ?_⟩
  · show F 0 - F' 0 - (G 0 - G' 0) = (h 0 - h' 0) * dY 0
    rw [Matrix.sub_mul, ← h0, ← h0']; abel
  · show F (i + 1) - F' (i + 1) - (G (i + 1) - G' (i + 1)) = dZ i * (h i - h' i) + (h (i + 1) - h' (i + 1)) * dY (i + 1)
    rw [Matrix.mul_sub, Matrix.sub_mul, show F (i + 1) - F' (i + 1) - (G (i + 1) - G' (i + 1)) =
      (F (i + 1) - G (i + 1)) - (F' (i + 1) - G' (i + 1)) by abel, hs i, hs' i]; abel

theorem matrixFamiliesHomotopic_mul_left {C : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} {F G : ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkX i)) R}
    (hC : IsCM dY dZ C) (H : MatrixFamiliesHomotopic dX dY F G) : MatrixFamiliesHomotopic dX dZ (fun i => C i * F i) (fun i => C i * G i) := by
  obtain ⟨h, h0, hs⟩ := H
  refine ⟨fun i => C i * h i, ?_, fun i => ?_⟩
  · show C 0 * F 0 - C 0 * G 0 = C 0 * h 0 * dX 0
    rw [← Matrix.mul_sub, h0, Matrix.mul_assoc]
  · show C (i + 1) * F (i + 1) - C (i + 1) * G (i + 1) = dZ i * (C i * h i) + C (i + 1) * h (i + 1) * dX (i + 1)
    rw [← Matrix.mul_sub, hs i, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hC i]

theorem matrixFamiliesHomotopic_mul_right {C : ∀ i, Matrix (Fin (rkX i)) (Fin (rkW i)) R} {F G : ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkX i)) R}
    (hC : IsCM dW dX C) (H : MatrixFamiliesHomotopic dX dY F G) : MatrixFamiliesHomotopic dW dY (fun i => F i * C i) (fun i => G i * C i) := by
  obtain ⟨h, h0, hs⟩ := H
  refine ⟨fun i => h i * C (i + 1), ?_, fun i => ?_⟩
  · show F 0 * C 0 - G 0 * C 0 = h 0 * C (0 + 1) * dW 0
    rw [← Matrix.sub_mul, h0, Matrix.mul_assoc, Matrix.mul_assoc, hC 0]
  · show F (i + 1) * C (i + 1) - G (i + 1) * C (i + 1) = dY i * (h i * C (i + 1)) + h (i + 1) * C (i + 1 + 1) * dW (i + 1)
    rw [← Matrix.sub_mul, hs i, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hC (i + 1)]

theorem cohomologyMap_mk_eq_mk_mulVec {F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} (hF : IsCM dY dZ F) (i : ℕ)
    (x : Fin (rankAtPoint i) → R) (hx : x ∈ Cy dY i) :
    cohomologyMapOfChainMap hF i (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨F i *ᵥ x, mulVec_mem_matrixComplexCycles hF i x hx⟩ := by
  simp only [cohomologyMapOfChainMap, Submodule.mapQ_apply]
  rfl

theorem mulVec_sub_mulVec_mem_boundaries {F F' : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} (h : MatrixFamiliesHomotopic dY dZ F F') (i : ℕ)
    (x : Fin (rankAtPoint i) → R) (hx : x ∈ Cy dY i) : F i *ᵥ x - F' i *ᵥ x ∈ Bd dZ i := by
  obtain ⟨h, h0, hs⟩ := h
  have hx' : dY i *ᵥ x = 0 := by simpa [Cy, LinearMap.mem_ker, Matrix.mulVecLin_apply] using hx
  rw [← Matrix.sub_mulVec]
  cases i with
  | zero =>
    rw [h0, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero]
    exact (Bd dZ 0).zero_mem
  | succ i =>
    rw [hs i, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero,
      add_zero]
    simp only [Bd, LinearMap.mem_range, Matrix.mulVecLin_apply]
    exact ⟨_, rfl⟩

theorem hmapF_eq_of_homotopic₂ {F F' : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} (hF : IsCM dY dZ F) (hF' : IsCM dY dZ F')
    (h : MatrixFamiliesHomotopic dY dZ F F') (i : ℕ) : cohomologyMapOfChainMap hF i = cohomologyMapOfChainMap hF' i := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [cohomologyMap_mk_eq_mk_mulVec, cohomologyMap_mk_eq_mk_mulVec, Submodule.Quotient.eq]
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
  exact mulVec_sub_mulVec_mem_boundaries h i x hx

theorem cohomologyMap_comp₂ {F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} {G : ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkX i)) R}
    (hF : IsCM dY dZ F) (hG : IsCM dX dY G) (i : ℕ) :
    cohomologyMapOfChainMap (isChainMap_comp hF hG) i = cohomologyMapOfChainMap hF i ∘ₗ cohomologyMapOfChainMap hG i := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.comp_apply, cohomologyMap_mk_eq_mk_mulVec, cohomologyMap_mk_eq_mk_mulVec, cohomologyMap_mk_eq_mk_mulVec]
  congr 1
  exact Subtype.ext (by simp only [Matrix.mulVec_mulVec])

theorem cohomologyMap_id (i : ℕ) : cohomologyMapOfChainMap (isChainMap_id (dY := dY)) i = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [cohomologyMap_mk_eq_mk_mulVec, LinearMap.id_apply]
  congr 1
  exact Subtype.ext (Matrix.one_mulVec x)

theorem cohomologyMap_sub_eq_sub {F G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R} (hF : IsCM dY dZ F) (hG : IsCM dY dZ G) (i : ℕ) :
    cohomologyMapOfChainMap (isChainMap_sub_of_isChainMap hF hG) i = cohomologyMapOfChainMap hF i - cohomologyMapOfChainMap hG i := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.sub_apply, cohomologyMap_mk_eq_mk_mulVec, cohomologyMap_mk_eq_mk_mulVec, cohomologyMap_mk_eq_mk_mulVec, ← Submodule.Quotient.mk_sub]
  congr 1
  exact Subtype.ext (by simp only [Matrix.sub_mulVec, Submodule.coe_sub])

theorem mem_bd_zero (x : Fin (rankAtPoint 0) → R) : x ∈ Bd dY 0 ↔ x = 0 := by
  simp [Bd]

theorem mem_bd_succ (n : ℕ) (x : Fin (rankAtPoint (n + 1)) → R) : x ∈ Bd dY (n + 1) ↔ ∃ v, dY n *ᵥ v = x := by
  simp [Bd, Matrix.mulVecLin_apply]

end alg
end ArtinGaloisProofs.IdempotentComplexCone
