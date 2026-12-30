import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligneRegularity.RegularOfFrame
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.RegularOfSmall
variable {x : LocalCorrespondence.LF}

theorem npow_J {n d : ℕ} (A : Mat n) (B : Mat d) (J : Matrix (Fin n) (Fin d) ℂ) (h : A * J = J * B) (s : ℕ) :
    A ^ s * J = J * B ^ s := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← pow_succ']

theorem regular_of_small {n : ℕ} (U : WD x n) (hU : ArtinGalois.Par.SmallF U) : WeilDeligneDictionary.Regular U := by
  obtain ⟨K, d, V, t, hEss, hsum, -⟩ := hU
  obtain ⟨hn, J, hspanJ, hJ⟩ := hsum
  choose m kk V' hIrr hSp using fun i => (hEss i).1.1
  choose hd j' hj'ρ hj'top hj'span hj'det using fun i => specialRepresentation_structure (V' i) (V i) (hIrr i) (hSp i)
  let LJ : ((i : Fin K) → Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    ∑ i, (Matrix.toLin' (J i)).comp (LinearMap.proj i)
  have hLJ : ∀ y, LJ y = ∑ i, J i *ᵥ y i := by intro y; simp [LJ, LinearMap.sum_apply, Matrix.toLin'_apply]
  have hLJsurj : Function.Surjective LJ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspanJ]
    refine iSup_le fun i => ?_
    rintro u ⟨v, rfl⟩
    refine ⟨Pi.single i v, ?_⟩
    rw [hLJ, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply regular_of_frame U m kk (fun i w => (V' i).ρ w) (fun i => J i * j' i) (fun i => t i - (kk i : ℝ) / 2)
  · exact fun i => (hIrr i).2
  · exact fun i => (hIrr i).1
  · intro i w
    have h1 := hj'det i w
    have h2 := (hEss i).1.2 w
    simp only [Complex.ofReal_zero, mul_zero, nrm_zero, norm_one] at h2
    rw [h2] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero _)).mp h1
  · intro i w
    rw [← Matrix.mul_assoc, (hJ i).2 w, Matrix.smul_mul, Matrix.mul_assoc, hj'ρ, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_assoc, ← nrm_add]
    congr 2
    push_cast; ring
  · intro i
    rw [← Matrix.mul_assoc, npow_J _ _ _ (hJ i).1, Matrix.mul_assoc, hj'top, Matrix.mul_zero]
  · intro u
    obtain ⟨y, rfl⟩ := hLJsurj u
    choose c hc using fun i => hj'span i (y i)
    refine ⟨fun p => c p.1 p.2, ?_⟩
    rw [hLJ, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, npow_J _ _ _ (hJ i).1]
  · rw [hn]; exact Finset.sum_congr rfl fun i _ => hd i
  · intro i j b hb heq
    have hti := abs_lt.mp (hEss i).2
    have htj := abs_lt.mp (hEss j).2
    have hb' : (kk j : ℝ) ≤ b + kk i := by exact_mod_cast (show kk j ≤ b + kk i by omega)
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    linarith

end ArtinGaloisProofs.RegularOfSmall

theorem ArtinGalois.AutomorphicHeckeAnalysis.SmallParameterRegular.regSmall_holds : ArtinGalois.AutomorphicHeckeAnalysis.SmallParameterRegular.RegSmall := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SmallParameterRegular.RegSmall
  intro x n U hU
  exact ArtinGaloisProofs.RegularOfSmall.regular_of_small U hU
