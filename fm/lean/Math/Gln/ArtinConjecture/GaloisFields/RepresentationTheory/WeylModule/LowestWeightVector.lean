import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModule.Grading
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeylModuleTensorBasis
open ArtinGalois.Fam Matrix

variable {L : Type} [Field L] {n : ℕ} (c : Fin n → ℕ) (B : ℕ)

abbrev BlockColumns (β : Fin B) : Type := {i : Fin n // (β : ℕ) < c i}
abbrev Pos : Type := Σ β : Fin B, BlockColumns c B β
def mm : ℕ := Fintype.card (Pos c B)
def ee : Pos c B ≃ Fin (mm c B) := Fintype.equivFin _

variable {c B}

def BlockMinorMatrix (A : Matrix (Fin n) (Fin n) L) (I : Fin (mm c B) → Fin n) (β : Fin B) : Matrix (BlockColumns c B β) (BlockColumns c B β) L :=
  fun p q => A (I (ee c B ⟨β, p⟩)) q.1

def BlockMinorProduct (A : Matrix (Fin n) (Fin n) L) (I : Fin (mm c B) → Fin n) : L := ∏ β, (BlockMinorMatrix A I β).det

theorem det_blockMinorMatrix (A : Matrix (Fin n) (Fin n) L) (J : Fin (mm c B) → Fin n) (β : Fin B) :
    (BlockMinorMatrix A J β).det = ∑ σ : BlockColumns c B β → Fin n,
      (∏ p, A (J (ee c B ⟨β, p⟩)) (σ p)) * Matrix.det (fun p (q : BlockColumns c B β) => (1 : Matrix (Fin n) (Fin n) L) (σ p) q.1 : Matrix (BlockColumns c B β) (BlockColumns c B β) L) := by
  have row : BlockMinorMatrix A J β = fun p => ∑ i, A (J (ee c B ⟨β, p⟩)) i • (fun q : BlockColumns c B β => (1 : Matrix (Fin n) (Fin n) L) i q.1) := by
    funext p q
    simp [BlockMinorMatrix, Finset.sum_apply, Matrix.one_apply]
  rw [row]
  show Matrix.detRowAlternating.toMultilinearMap _ = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

def Phi : (Fin (mm c B) → Fin n) ≃ (∀ β, BlockColumns c B β → Fin n) :=
  (Equiv.arrowCongr (ee c B).symm (Equiv.refl _)).trans (Equiv.piCurry (fun _ _ => Fin n))

theorem FF_eq_sum_mul_prod (A : Matrix (Fin n) (Fin n) L) (J : Fin (mm c B) → Fin n) :
    BlockMinorProduct A J = ∑ I, BlockMinorProduct 1 I * ∏ q, A (J q) (I q) := by
  rw [BlockMinorProduct]
  simp_rw [det_blockMinorMatrix]
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv Phi _ _ fun I => ?_
  rw [Finset.prod_mul_distrib, mul_comm]
  congr 1
  · rw [← Equiv.prod_comp (ee c B) (fun q => A (J q) (I q)), Fintype.prod_sigma]
    rfl

variable (c B) in
def vv : TensorPowerDetModel L n (mm c B) := ∑ I, BlockMinorProduct (1 : Matrix (Fin n) (Fin n) L) I • BB L n (mm c B) I

theorem coord_lowestWeightVector (J : Fin (mm c B) → Fin n) : co J (vv (L := L) c B) = BlockMinorProduct 1 J := by
  simp only [vv, map_sum, map_smul, coord_tensorBasis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem coord_tensorPowerDetRep_lowestWeightVector (k : ℕ) (g : GL (Fin n) L) (J : Fin (mm c B) → Fin n) :
    co J (tensorPowerDetRep L n (mm c B) k g (vv c B)) = g.val.det ^ (-(k : ℤ)) * BlockMinorProduct g.val J := by
  rw [co_tensorPowerDetRep, FF_eq_sum_mul_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [coord_lowestWeightVector]
  ring

def BlockSubmatrix (A : Matrix (Fin n) (Fin n) L) (β : Fin B) : Matrix (BlockColumns c B β) (BlockColumns c B β) L := fun p q => A p.1 q.1

theorem blockMinorMatrix_eq_one_mul_blockSubmatrix (A : Matrix (Fin n) (Fin n) L) (I : Fin (mm c B) → Fin n) (β : Fin B)
    (h : ∀ (p q : BlockColumns c B β), ¬ ((β : ℕ) < c (I (ee c B ⟨β, p⟩))) → A (I (ee c B ⟨β, p⟩)) q.1 = 0) :
    BlockMinorMatrix A I β = BlockMinorMatrix 1 I β * BlockSubmatrix A β := by
  funext p q
  simp only [BlockMinorMatrix, BlockSubmatrix, Matrix.mul_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  by_cases hin : (β : ℕ) < c (I (ee c B ⟨β, p⟩))
  · rw [Finset.sum_eq_single (⟨I (ee c B ⟨β, p⟩), hin⟩ : BlockColumns c B β)]
    · simp
    · intro r _ hr
      rw [if_neg]
      intro e
      exact hr (Subtype.ext e.symm)
    · simp
  · rw [h p q hin, Finset.sum_eq_zero]
    intro r _
    rw [if_neg]
    intro e
    exact hin (e ▸ r.2)

theorem blockMinorProduct_eq_one_mul_prod (A : Matrix (Fin n) (Fin n) L) (I : Fin (mm c B) → Fin n)
    (h : ∀ β (p q : BlockColumns c B β), ¬ ((β : ℕ) < c (I (ee c B ⟨β, p⟩))) → A (I (ee c B ⟨β, p⟩)) q.1 = 0) :
    BlockMinorProduct A I = BlockMinorProduct 1 I * ∏ β, (BlockSubmatrix (c := c) (B := B) A β).det := by
  rw [BlockMinorProduct, BlockMinorProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [blockMinorMatrix_eq_one_mul_blockSubmatrix A I β (h β), Matrix.det_mul]

theorem prod_blocks (hB : ∀ i, c i ≤ B) (f : Fin n → L) :
    ∏ β : Fin B, ∏ p : BlockColumns c B β, f p.1 = ∏ i, f i ^ c i := by
  have h1 : ∀ β : Fin B, ∏ p : BlockColumns c B β, f p.1 = ∏ i, if (β : ℕ) < c i then f i else 1 := by
    intro β
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype _ (fun i => by simp) f).symm
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const, Fin.card_filter_val_lt, min_eq_right (hB i)]

theorem tensorPowerDetRep_vv_of_lowerTriangular (hc : Monotone c) (hB : ∀ i, c i ≤ B) (k : ℕ) (b : GL (Fin n) L)
    (hb : ∀ i j, i < j → b.val i j = 0) :
    tensorPowerDetRep L n (mm c B) k b (vv c B) = (∏ i, b.val i i ^ ((c i : ℤ) - k)) • vv c B := by
  have hlt : b.val.IsLowerTriangular := fun i j hij => hb i j (by simpa using hij)
  have hdet : b.val.det = ∏ i, b.val i i := Matrix.det_of_isLowerTriangular _ hlt
  have hne : ∀ i, b.val i i ≠ 0 := by
    have : b.val.det ≠ 0 := b.isUnit.map Matrix.detMonoidHom |>.ne_zero
    rw [hdet] at this
    exact fun i => Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ _)
  have hsub : ∀ β, (BlockSubmatrix (c := c) (B := B) b.val β).det = ∏ p : BlockColumns c B β, b.val p.1 p.1 := by
    intro β
    refine Matrix.det_of_isLowerTriangular _ fun p q hpq => ?_
    exact hb _ _ (by simpa using hpq)
  refine ext_co fun J => ?_
  rw [coord_tensorPowerDetRep_lowestWeightVector, map_smul, coord_lowestWeightVector, smul_eq_mul]
  rw [blockMinorProduct_eq_one_mul_prod b.val J (fun β p q hn => ?_)]
  · simp_rw [hsub]
    rw [prod_blocks hB (fun i => b.val i i), hdet, ← Finset.prod_zpow]
    have : ∀ i, b.val i i ^ ((c i : ℤ) - k) = (b.val i i ^ (-(k : ℤ))) * b.val i i ^ c i := by
      intro i
      rw [← zpow_natCast, ← zpow_add₀ (hne i)]
      ring_nf
    simp_rw [this, Finset.prod_mul_distrib]
    ring
  · apply hb
    by_contra hle
    push Not at hle
    exact hn (lt_of_lt_of_le q.2 (hc hle))

end ArtinGaloisProofs.WeylModuleTensorBasis
