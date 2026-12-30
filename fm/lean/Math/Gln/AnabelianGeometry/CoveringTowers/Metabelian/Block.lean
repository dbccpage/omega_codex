import Gln.AnabelianGeometry.CoveringTowers.First.Symplectic
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix

open Symplectic

section Block

variable {n : ℕ} {R : Type*} [CommRing R] {B B' : Matrix (Fin 2) (Fin 2) R}
  {A A' : Matrix (Index n) (Index n) R}

def blockVector (s : Fin 2 → R) (w : Index n → R) : Index (n + 1) → R := Sum.elim s w ∘ splitIndex n

omit [CommRing R] in
theorem exists_eq_blockVector (v : Index (n + 1) → R) : ∃ s w, v = blockVector s w := by
  refine ⟨fun i => v ((splitIndex n).symm (.inl i)), fun i => v ((splitIndex n).symm (.inr i)), ?_⟩
  ext i
  obtain ⟨i | i, rfl⟩ := (splitIndex n).symm.surjective i <;> simp [blockVector]

theorem blockVector_add (s s' : Fin 2 → R) (w w' : Index n → R) :
    blockVector s w + blockVector s' w' = blockVector (s + s') (w + w') := by
  ext i
  obtain ⟨i | i, rfl⟩ := (splitIndex n).symm.surjective i <;> simp [blockVector]

theorem smul_blockVector (a : R) (s : Fin 2 → R) (w : Index n → R) :
    a • blockVector s w = blockVector (a • s) (a • w) := by
  ext i
  obtain ⟨i | i, rfl⟩ := (splitIndex n).symm.surjective i <;> simp [blockVector]

theorem block_mulVec (s : Fin 2 → R) (w : Index n → R) :
    block B A *ᵥ blockVector s w = blockVector (B *ᵥ s) (A *ᵥ w) := by
  simp [block, blockVector, submatrix_mulVec_equiv, Function.comp_assoc, fromBlocks_mulVec]

theorem block_mul : block B A * block B' A' = block (B * B') (A * A') := by
  simp [block, fromBlocks_multiply]

@[simp]
theorem block_one : block (1 : Matrix _ _ R) (1 : Matrix (Index n) _ R) = 1 := by
  simp [block]

theorem block_transpose : (block B A)ᵀ = block Bᵀ Aᵀ := by
  simp [block, fromBlocks_transpose]

theorem block_inj : block B A = block B' A' ↔ B = B' ∧ A = A' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  simpa [block] using congrArg (submatrix · (splitIndex n).symm (splitIndex n).symm) h

theorem trace_block : (block B A).trace = B.trace + A.trace := by
  rw [trace, ← (splitIndex n).symm.sum_comp, Fintype.sum_sum_type]
  simp only [block, diag_apply, submatrix_apply, Equiv.apply_symm_apply, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂, trace]

theorem J_eq_block : J (Fin (n + 1)) R = block !![0, -1; 1, 0] (J (Fin n) R) := by
  ext (i | i) (j | j) <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [J, block, splitIndex, one_apply, (Fin.succ_ne_zero _).symm]

theorem block_mem (hB : B.det = 1) (hA : A ∈ symplecticGroup (Fin n) R) :
    block B A ∈ symplecticGroup (Fin (n + 1)) R := by
  rw [SymplecticGroup.mem_iff] at hA ⊢
  rw [det_fin_two] at hB
  rw [J_eq_block, block_transpose, block_mul, block_mul, hA]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> grind

theorem form_blockVector (s s' : Fin 2 → R) (w w' : Index n → R) :
    form (blockVector s w) (blockVector s' w') = s 1 * s' 0 - s 0 * s' 1 + form w w' := by
  rw [form, J_eq_block, block_mulVec, blockVector, blockVector, comp_equiv_dotProduct_comp_equiv,
    sumElim_dotProduct_sumElim, form]
  congr 1
  simp [dotProduct, mulVec]
  ring

theorem ext_blockVector {M M' : Matrix (Index (n + 1)) (Index (n + 1)) R}
    (h : ∀ s w, M *ᵥ blockVector s w = M' *ᵥ blockVector s w) : M = M' :=
  Matrix.mulVec_injective <| funext fun v => by
    obtain ⟨s, w, rfl⟩ := exists_eq_blockVector v
    exact h s w

theorem block_transvection_mem (Z : Submonoid (Matrix (Index (n + 1)) (Index (n + 1)) R)) (m : R)
    (hZ : ∀ v, ∀ M ∈ Z, Symplectic.transvection v m * M * Symplectic.transvection v (-m) ∈ Z)
    (h : block 1 (-1) ∈ Z) (w : Index n → R) : block 1 (Symplectic.transvection w (8 * m ^ 3)) ∈ Z := by
  have add (u x y : Index n → R) : form u (x + y) = form u x + form u y := by simp [form, mulVec_add]
  have smul (a : R) (u x : Index n → R) : form u (a • x) = a * form u x := by simp [form, mulVec_smul]
  have neg (u x : Index n → R) : form u (-x) = -form u x := by simp [form, mulVec_neg]
  have neg' (u x : Index n → R) : form (-u) x = -form u x := by simp [form]
  have zero (x : Index n → R) : form 0 x = 0 := by simp [form]
  have step (u : Index n → R) : ∃ M ∈ Z, ∀ s x, M *ᵥ blockVector s x =
      blockVector ![s 0, s 1 - 2 * m ^ 2 * form u x]
        (x + (4 * m ^ 3 * form u x - 2 * m ^ 2 * s 0) • u) := by
    obtain ⟨K, hK, e⟩ : ∃ K ∈ Z, ∀ s x, K *ᵥ blockVector s x =
        blockVector ![s 0 - 2 * m * form u x, s 1] (-x + (-2 * m * s 1) • u) := by
      refine ⟨_, hZ (blockVector ![1, 0] u) _ h, fun s x => ?_⟩
      simp only [← mulVec_mulVec, transvection_mulVec, form_blockVector, smul_blockVector,
        blockVector_add, block_mulVec, neg_mulVec, one_mulVec, neg, add, smul, form_self]
      congr 1 <;> ext i
      · fin_cases i <;> simp [vecHead, vecTail]
        ring
      · simp; ring
    refine ⟨_, Z.mul_mem hK (hZ (blockVector ![0, 1] 0) _ hK), fun s x => ?_⟩
    simp only [← mulVec_mulVec, transvection_mulVec, form_blockVector, smul_blockVector,
      blockVector_add, e, smul_zero, add_zero, neg, add, smul, form_self, zero]
    congr 1 <;> ext i
    · fin_cases i <;> simp
      ring
    · simp; ring
  obtain ⟨M, hM, e⟩ := step w
  obtain ⟨M', hM', e'⟩ := step (-w)
  convert Z.mul_mem hM hM' using 1
  refine ext_blockVector fun s x => ?_
  simp only [← mulVec_mulVec, e, e', block_mulVec, transvection_mulVec, one_mulVec, neg, neg', add,
    smul, form_self]
  congr 1 <;> ext i
  · fin_cases i <;> simp
  · simp; ring

end Block

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (ρ : FullRepresentation p (n + 1) G)

theorem exists_mem_eq_block_transvection (Z : Submonoid G) (m : ℤ_[p])
    (hZ : ∀ γ v, ρ.hom γ = Symplectic.transvection v m → ∀ z ∈ Z, γ * z * γ⁻¹ ∈ Z)
    (h : ∃ z ∈ Z, ρ.hom z = block 1 (-1)) (w : Index n → ℤ_[p]) :
    ∃ z ∈ Z, ρ.hom z = block 1 (Symplectic.transvection w (8 * m ^ 3)) := by
  refine block_transvection_mem (Z.map ρ.hom) m ?_ h w
  rintro v _ ⟨z, hz, rfl⟩
  obtain ⟨γ, hγ⟩ := ρ.full _ (transvection_mem v m)
  refine ⟨_, hZ γ v hγ z hz, ?_⟩
  have : ρ.hom γ⁻¹ = Symplectic.transvection v (-m) :=
    left_inv_eq_right_inv (a := ρ.hom γ) (by rw [← map_mul, inv_mul_cancel, map_one])
      (by rw [hγ, transvection_mul]; simp [Symplectic.transvection])
  rw [map_mul, map_mul, this, hγ]

namespace TraceFamily.PlaneRepresentation

variable {ρ} {T : Type} [CommGroup T] [TopologicalSpace T] {F : TraceFamily ρ T} (P : F.PlaneRepresentation)

theorem kernel_le : kernel ρ ≤ P.domain := fun _ h =>
  (P.mem_domain _).2 ⟨1, one_mem _, Eq.trans h block_one.symm⟩

theorem map_augmentation {γ : P.domain} {A : Matrix (Index n) (Index n) ℤ_[p]} (h : ρ.hom γ = block 1 A) :
    (P.rep γ).map (Iwasawa.augmentation p _) = A :=
  (block_inj.1 ((P.block_augmentation γ).trans h)).2

end TraceFamily.PlaneRepresentation

end MainClauses.AnabelianReciprocity.Tower.Metabelian
