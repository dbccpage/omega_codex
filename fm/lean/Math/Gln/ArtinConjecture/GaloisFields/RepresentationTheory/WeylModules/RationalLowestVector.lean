import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModules.LowestWeightVector
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightTensorModel
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice ArtinGaloisProofs.CoefficientTransportOperators
variable {L : Type} [Field L] [CharZero L] {n m : ℕ}

lemma ext_co {x y : TensorPowerDetModel L n m} (h : ∀ d, co d x = co d y) : x = y := by
  rw [expand x, expand y]; simp only [h]

def ht (d : Fin m → Fin n) : ℕ := ∑ q, (d q : ℕ)

def HeightProjection (m H : ℕ) : TensorPowerDetModel L n m →ₗ[L] TensorPowerDetModel L n m :=
  ∑ d ∈ Finset.univ.filter (fun d : Fin m → Fin n => ht d = H), (co d).smulRight (StandardTensor d)

lemma coord_heightProjection (H : ℕ) (x : TensorPowerDetModel L n m) (d : Fin m → Fin n) : co d (HeightProjection m H x) = if ht d = H then co d x else 0 := by
  simp [HeightProjection, LinearMap.sum_apply, co_Et, Finset.mem_filter]

def D2 (L : Type) [Field L] [CharZero L] (n : ℕ) : GL (Fin n) L :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun i : Fin n => (2 : L) ^ (i : ℕ))
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ two_ne_zero)

lemma co_diag_rep (k : ℕ) (g : GL (Fin n) L) (hg : ∀ i j, i ≠ j → g.val i j = 0) (x : TensorPowerDetModel L n m)
    (d : Fin m → Fin n) : co d (tensorPowerDetRep L n m k g x) = g.val.det ^ (-(k : ℤ)) * ((∏ q, g.val (d q) (d q)) * co d x) := by
  rw [co_rep, Finset.sum_eq_single d]
  · intro d' _ h
    obtain ⟨q, hq⟩ := Function.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (hg _ _ (Ne.symm hq)), zero_mul]
  · simp

lemma ht_eq (A : TensorLowestWeightVector L n) (d1 d2 : Fin A.m → Fin n) (h1 : co d1 A.v ≠ 0) (h2 : co d2 A.v ≠ 0) : ht d1 = ht d2 := by
  have hd : ∀ i j, i ≠ j → (D2 L n).val i j = 0 := fun i j h => Matrix.diagonal_apply_ne _ h
  have key : ∀ d, co d A.v ≠ 0 → (D2 L n).val.det ^ (-(A.k : ℤ)) * (2 : L) ^ ht d = ∏ i, (D2 L n).val i i ^ A.a i := by
    intro d hd0
    have e := congrArg (co d) (A.lw (D2 L n) fun i j h => hd i j h.ne)
    rw [co_diag_rep A.k _ hd, map_smul, smul_eq_mul] at e
    have hp : (∏ q, (D2 L n).val (d q) (d q)) = (2 : L) ^ ht d := by
      simp only [D2, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.diagonal_apply_eq, ht]
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hp, ← mul_assoc] at e
    exact mul_right_cancel₀ hd0 e
  have e := (key d1 h1).trans (key d2 h2).symm
  have hdet : (D2 L n).val.det ^ (-(A.k : ℤ)) ≠ 0 := zpow_ne_zero _ (Matrix.isUnits_det_units (D2 L n)).ne_zero
  have e2 : ((2 ^ ht d1 : ℕ) : L) = ((2 ^ ht d2 : ℕ) : L) := by push_cast; exact mul_left_cancel₀ hdet e
  exact Nat.pow_right_injective (le_refl 2) (Nat.cast_injective e2)

lemma Ph_tensorPowerDetRep_upperTriangular (A : TensorLowestWeightVector L n) (H : ℕ) (hH : ∀ d, co d A.v ≠ 0 → ht d = H) (u : GL (Fin n) L)
    (hu : ∀ i j, j < i → u.val i j = 0) :
    HeightProjection A.m H (tensorPowerDetRep L n A.m A.k u A.v) = (∏ i, u.val i i ^ A.a i) • A.v := by
  have hdu : u.val.det = ∏ i, u.val i i := Matrix.det_of_upperTriangular (fun i j h => hu i j h)
  have hne : u.val.det ≠ 0 := (Matrix.isUnits_det_units u).ne_zero
  set b : GL (Fin n) L := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun i => u.val i i)
    (by rw [Matrix.det_diagonal, ← hdu]; exact hne) with hb
  have hbd : ∀ i j, i ≠ j → b.val i j = 0 := fun i j h => Matrix.diagonal_apply_ne _ h
  have hbdet : b.val.det = u.val.det := by
    simp only [hb, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.det_diagonal, hdu]
  have hbii : ∀ i, b.val i i = u.val i i := fun i => Matrix.diagonal_apply_eq _ _
  have hlw : ∀ d, u.val.det ^ (-(A.k : ℤ)) * ((∏ q, u.val (d q) (d q)) * co d A.v) =
      (∏ i, u.val i i ^ A.a i) * co d A.v := by
    intro d
    have e := congrArg (co d) (A.lw b fun i j h => hbd i j h.ne)
    rw [co_diag_rep A.k _ hbd, map_smul, smul_eq_mul, hbdet] at e
    simpa only [hbii] using e
  refine ext_co fun d => ?_
  rw [coord_heightProjection, map_smul, smul_eq_mul]
  split_ifs with hd
  · rw [co_rep, Finset.sum_eq_single d, ← hlw]
    · intro d' _ hdd
      by_contra hc
      rcases mul_ne_zero_iff.1 hc with ⟨hp, hco⟩
      have hle : ∀ q, (d q : ℕ) ≤ (d' q : ℕ) := by
        intro q
        by_contra hlt
        push_neg at hlt
        exact hp (Finset.prod_eq_zero (Finset.mem_univ q) (hu _ _ (Fin.lt_def.2 hlt)))
      have hsum : ht d = ht d' := by rw [hd, hH d' hco]
      have : ∀ q ∈ Finset.univ, (d q : ℕ) = (d' q : ℕ) :=
        (Finset.sum_eq_sum_iff_of_le fun q _ => hle q).1 hsum
      exact hdd (funext fun q => (Fin.ext (this q (Finset.mem_univ q))).symm)
    · simp
  · have : co d A.v = 0 := by
      by_contra h0; exact hd (hH d h0)
    rw [this, mul_zero]

variable {a : Fin n → ℤ}

lemma US_ofW_eq (W : WeylData L n a) : UpperTriangularOrbitSpan₂ (TensorLowestWeightVector.ofW W) = W.S := by
  have hle : UpperTriangularOrbitSpan₂ (TensorLowestWeightVector.ofW W) ≤ W.S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, -, rfl⟩
    exact W.stab u _ W.vS
  refine (W.irr _ hle (fun g x hx => tensorPowerDetRep_mem_US (TensorLowestWeightVector.ofW W) g x hx)).resolve_left fun h => W.ne ?_
  have := vector_mem_upperTriangularOrbitSpan (TensorLowestWeightVector.ofW W)
  rw [h] at this
  have h2 : W.v ∈ (⊥ : Submodule L (TensorPowerDetModel L n W.m)) := this
  exact (Submodule.mem_bot L).1 h2

lemma heightProjection_mem_span (W : WeylData L n a) (H : ℕ) (hH : ∀ d, co d W.v ≠ 0 → ht d = H) (x : TensorPowerDetModel L n W.m) (hx : x ∈ W.S) :
    HeightProjection W.m H x ∈ Submodule.span L ({W.v} : Set (TensorPowerDetModel L n W.m)) := by
  rw [← US_ofW_eq W] at hx
  refine Submodule.span_induction (p := fun x _ => HeightProjection W.m H x ∈ Submodule.span L ({W.v} : Set (TensorPowerDetModel L n W.m)))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, hu, rfl⟩
    have := Ph_tensorPowerDetRep_upperTriangular (TensorLowestWeightVector.ofW W) H hH u hu
    simp only [TensorLowestWeightVector.ofW] at this
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · simp
  · intro y z _ _ hy hz; rw [map_add]; exact add_mem hy hz
  · intro r y _ hy; rw [map_smul]; exact Submodule.smul_mem _ r hy

def HasRationalCoords (x : TensorPowerDetModel L n m) : Prop := ∀ d, co d x ∈ (algebraMap ℚ L).range

lemma Rt_of_mem_span_tensorPowerLattice {x : TensorPowerDetModel L n m} (hx : x ∈ Submodule.span ℚ (TensorPowerLattice L n m (algebraMap ℚ L).range : Set (TensorPowerDetModel L n m))) :
    HasRationalCoords x := by
  intro d
  refine Submodule.span_induction (p := fun x _ => co d x ∈ (algebraMap ℚ L).range) ?_ ?_ ?_ ?_ hx
  · intro y hy; exact co_int hy d
  · simp
  · intro y z _ _ hy hz; rw [map_add]; exact add_mem hy hz
  · intro q y _ hy
    rw [← algebraMap_smul L q y, map_smul, smul_eq_mul]
    exact mul_mem ⟨q, rfl⟩ hy

lemma HasRationalCoords.mem {x : TensorPowerDetModel L n m} (hx : HasRationalCoords x) :
    x ∈ Submodule.span ℚ (TensorPowerLattice L n m (algebraMap ℚ L).range : Set (TensorPowerDetModel L n m)) :=
  Submodule.subset_span (int_co hx)

lemma v_supp (A : TensorLowestWeightVector L n) (hv : A.v ≠ 0) : ∃ d, co d A.v ≠ 0 := by
  by_contra h
  push_neg at h
  exact hv (ext_co fun d => by rw [h d, map_zero])

lemma rat_low (W : WeylData L n a) : ∃ (vq : TensorPowerDetModel L n W.m) (μ : L), μ ≠ 0 ∧ HasRationalCoords vq ∧ W.v = μ • vq := by
  obtain ⟨d0, hd0⟩ := v_supp (TensorLowestWeightVector.ofW W) W.ne
  have hH : ∀ d, co d W.v ≠ 0 → ht d = ht d0 := fun d hd => ht_eq (TensorLowestWeightVector.ofW W) d d0 hd hd0
  have hPv : HeightProjection W.m (ht d0) W.v = W.v := ext_co fun d => by
    rw [coord_heightProjection]; split_ifs with h
    · rfl
    · by_contra hc; exact h (hH d (Ne.symm hc))
  have hex : ∃ y ∈ ((W.S : Set (TensorPowerDetModel L n W.m)) ∩
      Submodule.span ℚ (TensorPowerLattice L n W.m (algebraMap ℚ L).range : Set (TensorPowerDetModel L n W.m))), HeightProjection W.m (ht d0) y ≠ 0 := by
    by_contra hne
    push_neg at hne
    have hv : W.v ∈ Submodule.span L ((W.S : Set (TensorPowerDetModel L n W.m)) ∩
        Submodule.span ℚ (TensorPowerLattice L n W.m (algebraMap ℚ L).range : Set (TensorPowerDetModel L n W.m))) := by
      rw [← W.rat]; exact W.vS
    have hk : Submodule.span L ((W.S : Set (TensorPowerDetModel L n W.m)) ∩
        Submodule.span ℚ (TensorPowerLattice L n W.m (algebraMap ℚ L).range : Set (TensorPowerDetModel L n W.m))) ≤
        LinearMap.ker (HeightProjection W.m (ht d0)) := Submodule.span_le.2 fun y hy => hne y hy
    have := hk hv
    rw [LinearMap.mem_ker, hPv] at this
    exact W.ne this
  obtain ⟨y, ⟨hyS, hyQ⟩, hy0⟩ := hex
  obtain ⟨t, htv⟩ := Submodule.mem_span_singleton.1 (heightProjection_mem_span W (ht d0) hH y hyS)
  have ht0 : t ≠ 0 := by rintro rfl; rw [zero_smul] at htv; exact hy0 htv.symm
  refine ⟨HeightProjection W.m (ht d0) y, t⁻¹, inv_ne_zero ht0, fun d => ?_, ?_⟩
  · rw [coord_heightProjection]; split_ifs
    · exact Rt_of_mem_span_tensorPowerLattice hyQ d
    · exact zero_mem _
  · rw [← htv, smul_smul, inv_mul_cancel₀ ht0, one_smul]

end ArtinGaloisProofs.LowestWeightTensorModel
