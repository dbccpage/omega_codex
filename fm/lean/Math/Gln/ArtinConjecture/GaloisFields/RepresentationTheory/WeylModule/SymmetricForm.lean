import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModule.TensorBasis
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeylModuleTensorBasis
open ArtinGalois.Fam Matrix

set_option linter.unusedSectionVars false
variable {L : Type} [Field L] [CharZero L] {n m : ℕ}

def fo (x : TensorPowerDetModel L n m) : TensorPowerDetModel L n m →ₗ[L] L := ∑ J, co J x • co J

theorem tensorForm_eq_sum_coord_mul (x y : TensorPowerDetModel L n m) : fo x y = ∑ J, co J x * co J y := by
  simp [fo, LinearMap.sum_apply]

def tr (g : GL (Fin n) L) : GL (Fin n) L :=
  ⟨g.valᵀ, (g⁻¹).valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩

theorem tensorForm_tensorPowerDetRep_adjoint (k : ℕ) (g : GL (Fin n) L) (x y : TensorPowerDetModel L n m) :
    fo (tensorPowerDetRep L n m k g x) y = fo x (tensorPowerDetRep L n m k (tr g) y) := by
  rw [tensorForm_eq_sum_coord_mul, tensorForm_eq_sum_coord_mul]
  simp_rw [co_tensorPowerDetRep]
  have hd : (tr g).val.det = g.val.det := Matrix.det_transpose _
  rw [hd]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  have : ∏ q, (tr g).val (I q) (J q) = ∏ q, g.val (J q) (I q) := rfl
  rw [this]
  ring

def HasAllRationalCoords (x : TensorPowerDetModel L n m) : Prop := ∀ J, ∃ q : ℚ, (q : L) = co J x

theorem nondeg {W : Submodule L (TensorPowerDetModel L n m)} (hW : W ≤ Submodule.span L (W ∩ {x | HasAllRationalCoords x} : Set (TensorPowerDetModel L n m)))
    {x : TensorPowerDetModel L n m} (hx : x ∈ W) (h0 : ∀ y ∈ W, fo x y = 0) : x = 0 := by
  obtain ⟨N, c, w, rfl⟩ := (Submodule.mem_span_set').1 (hW hx)
  have hwW : ∀ i, (w i : TensorPowerDetModel L n m) ∈ W := fun i => (w i).2.1
  have hwQ : ∀ i J, ∃ q : ℚ, (q : L) = co J (w i : TensorPowerDetModel L n m) := fun i J => (w i).2.2 J
  choose r hr using hwQ
  refine ext_co fun J => ?_
  rw [map_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun π => ?_
  let s : (Fin m → Fin n) → ℚ := fun J => ∑ i, π (c i) * r i J
  have hy := h0 (∑ i, ((π (c i) : ℚ) : L) • (w i : TensorPowerDetModel L n m)) (W.sum_mem fun i _ => W.smul_mem (((π (c i) : ℚ) : L)) (hwW i))
  have hcoy : ∀ J, co J (∑ i, ((π (c i) : ℚ) : L) • (w i : TensorPowerDetModel L n m)) = (s J : L) := by
    intro J
    simp only [map_sum, map_smul, smul_eq_mul, ← hr, s]
    push_cast
    rfl
  have hcox : ∀ J, co J (∑ i, c i • (w i : TensorPowerDetModel L n m)) = ∑ i, c i * (r i J : L) := by
    intro J
    simp only [map_sum, map_smul, smul_eq_mul, ← hr]
  have hpi : ∀ (z : L) (q : ℚ), π (z * (q : L)) = π z * q := by
    intro z q
    rw [show z * (q : L) = q • z by rw [Rat.smul_def]; ring, map_smul, smul_eq_mul, mul_comm]
  rw [tensorForm_eq_sum_coord_mul] at hy
  simp_rw [hcoy, hcox] at hy
  have key : π (∑ J, (∑ i, c i * (r i J : L)) * (s J : L)) = ∑ J, s J * s J := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hpi, map_sum]
    simp only [s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpi]
  rw [hy, map_zero] at key
  have hs : ∀ J, s J = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun J _ => mul_self_nonneg (s J))).1 key.symm
    intro J
    exact mul_self_eq_zero.1 (this J (Finset.mem_univ _))
  rw [hcox, map_sum]
  simp_rw [hpi]
  exact hs J

end ArtinGaloisProofs.WeylModuleTensorBasis
