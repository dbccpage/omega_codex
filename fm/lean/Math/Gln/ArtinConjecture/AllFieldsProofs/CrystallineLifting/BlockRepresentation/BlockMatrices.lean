import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BlockRepresentation.CharacterPeriods

open PadicHodge Polynomial
open scoped TensorProduct Matrix

noncomputable section

namespace ArtinAllFieldsProofs.BlockFrobeniusNormalForm

def eFun (M : ℕ) : Fin 2 ⊕ Fin M → Fin (M + 2) :=
  Sum.elim ![0, Fin.last (M + 1)] fun i => i.succ.castSucc

theorem eFun_inj (M : ℕ) : Function.Injective (eFun M) := by
  rintro (a | a) (b | b) h
  · fin_cases a <;> fin_cases b <;> simp [eFun, Fin.ext_iff] at h ⊢
  · have := b.isLt
    fin_cases a <;> simp [eFun, Fin.ext_iff] at h; omega
  · have := a.isLt
    fin_cases b <;> simp [eFun, Fin.ext_iff] at h; omega
  · simp [eFun, Fin.ext_iff] at h ⊢
    exact h

def eqv (M : ℕ) : Fin 2 ⊕ Fin M ≃ Fin (M + 2) :=
  Equiv.ofBijective (eFun M) ((Fintype.bijective_iff_injective_and_card _).2 ⟨eFun_inj M, by simp [add_comm]⟩)

variable {M : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def blk (B : Matrix (Fin 2) (Fin 2) R) (d : Fin (M + 2) → R) : Matrix (Fin (M + 2)) (Fin (M + 2)) R :=
  Matrix.reindex (eqv M) (eqv M) (Matrix.fromBlocks B 0 0 (Matrix.diagonal fun i => d (eqv M (Sum.inr i))))

@[simp] theorem endsEquiv_inl_zero : eqv M (Sum.inl 0) = 0 := rfl
@[simp] theorem endsEquiv_inl_one : eqv M (Sum.inl 1) = Fin.last (M + 1) := rfl
theorem eqv_inr (i : Fin M) : eqv M (Sum.inr i) = i.succ.castSucc := rfl

theorem ext_blk {A : Matrix (Fin (M + 2)) (Fin (M + 2)) R} {B : Matrix (Fin 2) (Fin 2) R} {d : Fin (M + 2) → R}
    (h : ∀ i j : Fin (M + 2), A i j =
      if (i = 0 ∨ i = Fin.last (M + 1)) ∧ (j = 0 ∨ j = Fin.last (M + 1)) then
        B (if i = 0 then 0 else 1) (if j = 0 then 0 else 1)
      else if i = j then d i else 0) : A = blk B d := by
  ext i j
  obtain ⟨i, rfl⟩ := (eqv M).surjective i
  obtain ⟨j, rfl⟩ := (eqv M).surjective j
  rw [h]
  simp only [blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have l0 : Fin.last (M + 1) ≠ 0 := by simp [Fin.ext_iff]
  have ne : ∀ a : Fin M, eqv M (Sum.inr a) ≠ 0 ∧ eqv M (Sum.inr a) ≠ Fin.last (M + 1) := fun a =>
    ⟨fun e => by simpa using (eqv M).injective (e.trans endsEquiv_inl_zero.symm),
     fun e => by simpa using (eqv M).injective (e.trans endsEquiv_inl_one.symm)⟩
  rcases i with a | a <;> rcases j with b | b
  · fin_cases a <;> fin_cases b <;> simp [l0]
  · fin_cases a <;> simp [ne b, (ne b).1.symm, (ne b).2.symm, l0]
  · fin_cases b <;> simp [ne a, l0]
  · simp [ne a, Matrix.diagonal, (eqv M).injective.eq_iff]

theorem blk_mul (B B' : Matrix (Fin 2) (Fin 2) R) (d d' : Fin (M + 2) → R) :
    blk B d * blk B' d' = blk (B * B') (d * d') := by
  simp only [blk, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal, Pi.mul_apply]

theorem blk_one : blk (1 : Matrix (Fin 2) (Fin 2) R) (1 : Fin (M + 2) → R) = 1 := by
  simp [blk]

theorem blk_map (B : Matrix (Fin 2) (Fin 2) R) (d : Fin (M + 2) → R) (f : R → S) (f0 : f 0 = 0) :
    (blk B d).map f = blk (B.map f) (f ∘ d) := by
  ext i j
  obtain ⟨i, rfl⟩ := (eqv M).surjective i
  obtain ⟨j, rfl⟩ := (eqv M).surjective j
  rcases i with a | a <;> rcases j with b | b <;> simp [blk, f0, Matrix.diagonal, apply_ite f]

theorem blk_mulVec (B : Matrix (Fin 2) (Fin 2) R) (d : Fin (M + 2) → R) (x : Fin 2 → R) :
    blk B d *ᵥ (Sum.elim x (0 : Fin M → R) ∘ (eqv M).symm) = Sum.elim (B *ᵥ x) (0 : Fin M → R) ∘ (eqv M).symm := by
  simp only [blk, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Matrix.fromBlocks_mulVec]
  simp

theorem blk_charpoly (B : Matrix (Fin 2) (Fin 2) R) (d : Fin (M + 2) → R) :
    (blk B d).charpoly = B.charpoly * ∏ i, (X - C (d (eqv M (Sum.inr i)))) := by
  rw [blk, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_diagonal]

theorem prod_eqv (G : Fin (M + 2) → R) :
    ∏ j, G j = G 0 * G (Fin.last (M + 1)) * ∏ i, G (eqv M (Sum.inr i)) := by
  rw [← (eqv M).prod_comp G, Fintype.prod_sum_type, Fin.prod_univ_two]
  rfl

theorem charpoly_smul_two {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (r s t : F)
    (h : A.charpoly = (X - C r) * (X - C s)) : (t • A).charpoly = (X - C (t * r)) * (X - C (t * s)) := by
  rw [Matrix.charpoly_fin_two] at h ⊢
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  simp at h0 h1
  have ht : A.trace = r + s := by linear_combination h0 - h1
  rw [Matrix.trace_smul, Matrix.det_smul, ht, h0, Fintype.card_fin, smul_eq_mul]
  simp only [map_add, map_mul, map_pow]
  ring

variable {p : ℕ} [Fact p.Prime]

theorem frobeniusMatrix_block {H : Subgroup (Γ p)} {f : ℕ} {θ : Γ p → (Qp p)ˣ} {wθ : (EichlerShimuraIwahori.BQ p)ˣ} {cθ : Qp p} (hθ : Per H f θ wθ cθ)
    {d : Fin (M + 2) → Γ p → (Qp p)ˣ} {wd : Fin (M + 2) → (EichlerShimuraIwahori.BQ p)ˣ} {cd : Fin (M + 2) → Qp p}
    (hd : ∀ i : Fin M, Per H f (d (eqv M (Sum.inr i))) (wd (eqv M (Sum.inr i))) (cd (eqv M (Sum.inr i))))
    {R : LRep p 2} {A : Matrix (Fin 2) (Fin 2) (Qp p)} (hR : EichlerShimuraIwahori.HasFrobeniusMatrix H R f A) {V : LRep p (M + 2)}
    (hV : ∀ g ∈ H, (V g).val = blk ((θ g : Qp p) • (R g).val) fun i => (d i g : Qp p)) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H V f (blk (cθ • A) cd) := by
  obtain ⟨W, hW, hF⟩ := hR
  have hu : IsUnit (blk (wθ.val • W.val) fun i => (wd i).val) :=
    isUnit_iff_exists.2 ⟨blk ((wθ⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ).val • (W⁻¹ : GL (Fin 2) (EichlerShimuraIwahori.BQ p)).val) fun i => ((wd i)⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ).val, by
      rw [blk_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, Units.mul_inv, one_smul]
      refine Eq.trans (congrArg _ (funext fun i => ?_)) blk_one
      exact Units.mul_inv _, by
      rw [blk_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, Units.inv_mul, one_smul]
      refine Eq.trans (congrArg _ (funext fun i => ?_)) blk_one
      exact Units.inv_mul _⟩
  refine ⟨hu.unit, fun g hg => ?_, ?_⟩
  · have e := hW g hg
    simp only [act] at e ⊢
    rw [IsUnit.unit_spec, hV g hg, blk_map _ _ _ (map_zero _), blk_map _ _ _ (map_zero _), blk_mul,
      Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _), Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, e, hθ.1 g hg]
    simp only [blk]
    congr 4
    funext i
    exact (hd i).1 g hg
  · rw [IsUnit.unit_spec, blk_map _ _ _ (iterate_map_zero _ _), blk_map _ _ _ (map_zero _), blk_mul,
      Matrix.map_smul' _ _ _ (iterate_map_mul _ _), Matrix.map_smul' _ _ _ (map_mul _), Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hF, hθ.2]
    simp only [blk]
    congr 4
    funext i
    exact (hd i).2

end ArtinAllFieldsProofs.BlockFrobeniusNormalForm
