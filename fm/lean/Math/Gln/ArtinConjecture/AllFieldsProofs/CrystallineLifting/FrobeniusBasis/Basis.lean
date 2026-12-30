import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusBasis
open PadicHodge
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {N : ℕ}

theorem small_zero_iff_mem_range_algebraMap {y : BmaxPlusWithCoefficients p A} : IsPowMultipleOfAmax p A 0 y ↔ y ∈ (algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A)).range :=
  ⟨fun ⟨z, hz⟩ => ⟨z, by simpa using hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, by simpa using hz.symm⟩⟩

theorem small_zero_image_ainf (r : AinfWithCoefficients p A) : IsPowMultipleOfAmax p A 0 (rB p A r) := small_zero_iff_mem_range_algebraMap.2 ⟨_, rfl⟩

theorem small_zero_matrix_mul {X Y : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} (hX : ∀ i j, IsPowMultipleOfAmax p A 0 (X i j))
    (hY : ∀ i j, IsPowMultipleOfAmax p A 0 (Y i j)) (i j : Fin N) : IsPowMultipleOfAmax p A 0 ((X * Y) i j) := by
  simp only [small_zero_iff_mem_range_algebraMap] at *
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hX i k) (hY k j)

variable (A) in
theorem exists_t_eq_mu_mul : ∃ u : BmaxPlusWithCoefficients p A, IsPowMultipleOfAmax p A 0 u ∧ tB p A = rB p A (iR p A (mu p)) * u := by
  obtain ⟨u, -, e⟩ := log_unit (A := A) (untilt_epsilonRoot_pow_eq_one_and_ne_one (p := p)).1
  refine ⟨algebraMap _ _ u, small_zero_iff_mem_range_algebraMap.2 ⟨u, rfl⟩, ?_⟩
  show algebraMap _ _ (cM p A (tC p)) = _
  rw [tC, e, map_mul]
  rfl

theorem frobenius_mu_one_eq_mu : (mφ p A).R (iR p A (mu1 p)) = iR p A (mu p) := by
  rw [Mor.morphism_map_ainf]
  show iR p A (φA (mu1 p)) = _
  rw [mu1, mu, map_sub, frobenius_teichmuller_ainf₂, map_one]

theorem frob (hA : Coef p A) (m b₀ : ℕ) (Z Y 𝒜 : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)) (Xm : GL (Fin N) (BmaxPlusWithCoefficients p A))
    (Am : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)) (hZ : Z.map (mφ p A).R = Z * 𝒜)
    (hY : Z * Y = iR p A (mu1 p) ^ m • (1 : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)))
    (hX : (𝒜.map (rB p A)).map (mφ p A).B * Xm.val.map (mφ p A).B = Xm.val * Am)
    (b1 : ∀ i j, IsPowMultipleOfAmax p A 0 ((p : BmaxPlusWithCoefficients p A) ^ b₀ * Xm.val i j))
    (b2 : ∀ i j, IsPowMultipleOfAmax p A 0 ((p : BmaxPlusWithCoefficients p A) ^ b₀ * Xm⁻¹.val i j)) :
    ((Z.map (mφ p A).R).map (rB p A) * Xm.val).map (mφ p A).B = (Z.map (mφ p A).R).map (rB p A) * Xm.val * Am ∧
    ∃ P' : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A),
      P' * ((Z.map (mφ p A).R).map (rB p A) * Xm.val) = tB p A ^ m • (1 : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)) ∧
      (∀ i j, IsPowMultipleOfAmax p A 0 ((p : BmaxPlusWithCoefficients p A) ^ b₀ * ((Z.map (mφ p A).R).map (rB p A) * Xm.val) i j)) ∧
      ∀ i j, IsPowMultipleOfAmax p A 0 ((p : BmaxPlusWithCoefficients p A) ^ b₀ * P' i j) := by
  obtain ⟨u, hu, ht⟩ := exists_t_eq_mu_mul (p := p) A
  set F := (Z.map (mφ p A).R).map (rB p A) with hF
  set G := (Y.map (mφ p A).R).map (rB p A) with hG
  set μ := rB p A (iR p A (mu p)) with hμ
  have sF : ∀ i j, IsPowMultipleOfAmax p A 0 (F i j) := fun i j => small_zero_image_ainf _
  have sG : ∀ i j, IsPowMultipleOfAmax p A 0 (G i j) := fun i j => small_zero_image_ainf _
  have nd : μ ∈ nonZeroDivisors (BmaxPlusWithCoefficients p A) := by
    have := (PadicHodge.max A hA).t_nzd
    rw [ht] at this
    exact (mul_mem_nonZeroDivisors.1 this).1
  have FG : F * G = μ ^ m • (1 : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)) := by
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A) => M.map ((rB p A).comp (mφ p A).R)) hY
    simp only [Matrix.map_mul] at h
    rw [hF, hG, Matrix.map_map, Matrix.map_map]
    refine h.trans ?_
    ext i j
    by_cases e : i = j <;> simp [Matrix.one_apply, e, frobenius_mu_one_eq_mu, hμ]
  have GF : G * F = μ ^ m • (1 : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)) := by
    have hd : F.det ∈ nonZeroDivisors (BmaxPlusWithCoefficients p A) := by
      have := congrArg Matrix.det FG
      rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, ← pow_mul] at this
      exact (mul_mem_nonZeroDivisors.1 (this ▸ pow_mem nd _)).1
    have h0 : F * (G * F - μ ^ m • (1 : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A))) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, FG, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, sub_self]
    have h1 : F.det • (G * F - μ ^ m • (1 : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A))) = 0 := by
      have := congrArg (F.adjugate * ·) h0
      simpa [← Matrix.mul_assoc, Matrix.adjugate_mul] using this
    refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
    have h2 := congrFun (congrFun h1 i) j
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h2
    exact (mul_right_mem_nonZeroDivisors_eq_zero_iff hd).1 ((mul_comm _ _).trans h2)
  refine ⟨?_, u ^ m • (Xm⁻¹.val * G), ?_, fun i j => ?_, fun i j => ?_⟩
  · have hφ : F.map (mφ p A).B = F * (𝒜.map (rB p A)).map (mφ p A).B := by
      have h : (Z.map (rB p A)).map (mφ p A).B = F := by
        ext i j; simp [hF, Mor.morphism_map_toBmax]
      conv_lhs => rw [hF, hZ, Matrix.map_mul, Matrix.map_mul, h]
    rw [Matrix.map_mul, hφ, Matrix.mul_assoc, hX, Matrix.mul_assoc]
  · rw [smul_mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G, GF, smul_mul_assoc, one_mul, mul_smul_comm,
      Units.inv_mul, smul_smul, ht, mul_pow, mul_comm (u ^ m)]
  · have h : (p : BmaxPlusWithCoefficients p A) ^ b₀ * (F * Xm.val) i j = (F * ((p : BmaxPlusWithCoefficients p A) ^ b₀ • Xm.val)) i j := by
      rw [mul_smul_comm, Matrix.smul_apply, smul_eq_mul]
    rw [h]
    exact small_zero_matrix_mul sF (fun a c => by simpa using b1 a c) i j
  · have h : (p : BmaxPlusWithCoefficients p A) ^ b₀ * (u ^ m • (Xm⁻¹.val * G)) i j =
        u ^ m * (((p : BmaxPlusWithCoefficients p A) ^ b₀ • Xm⁻¹.val) * G) i j := by
      rw [smul_mul_assoc, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    rw [h, small_zero_iff_mem_range_algebraMap]
    exact mul_mem (pow_mem (small_zero_iff_mem_range_algebraMap.1 hu) m) (small_zero_iff_mem_range_algebraMap.1 (small_zero_matrix_mul (fun a c => by simpa using b2 a c) sG i j))

theorem lattice (hA : Coef p A) (m : ℕ) (Z Y 𝒜 : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)) (Xm : GL (Fin N) (BmaxPlusWithCoefficients p A))
    (hZ : Z.map (mφ p A).R = Z * 𝒜)
    (hY : Z * Y = iR p A (mu1 p) ^ m • (1 : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A))) :
    ((Z.map (mφ p A).R).map (rB p A) * Xm.val * Xm⁻¹.val).map (iota p A) = Z.map (coeffAinfToBdRPlus p A) * 𝒜.map (coeffAinfToBdRPlus p A) ∧
      IsUnit (Z.map (coeffAinfToBdRPlus p A)) := by
  have hD := PadicHodge.drs A hA
  refine ⟨?_, ?_⟩
  · obtain ⟨ι, hι, e⟩ := hD.iota
    rw [Matrix.mul_assoc, Units.mul_inv, mul_one, hZ, Matrix.map_map, ← e,
      show (⇑ι ∘ ⇑(rB p A)) = ⇑(coeffAinfToBdRPlus p A) from funext hι.1, Matrix.map_mul]
  · have h := congrArg (fun M : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A) => M.map (coeffAinfToBdRPlus p A)) hY
    simp only [Matrix.map_mul] at h
    obtain ⟨c, hc⟩ := hD.mu1.pow m
    refine IsUnit.of_mul_eq_one (((c⁻¹ : (BdRPlusWithCoefficients p A)ˣ) : BdRPlusWithCoefficients p A) • Y.map (coeffAinfToBdRPlus p A)) ?_
    rw [mul_smul_comm, h]
    ext i j
    by_cases e : i = j <;> simp [Matrix.one_apply, e, ← hc]

theorem isUnit_idem {R : Type} [CommRing R] {x y : R} (hx : x * x = x) (hs : x + y = 1)
    {C : Matrix (Fin N) (Fin N) R} (hC : IsUnit C) :
    IsUnit (x • C + y • (1 : Matrix (Fin N) (Fin N) R)) := by
  obtain ⟨C, rfl⟩ := hC
  have e : y = 1 - x := eq_sub_of_add_eq' hs
  refine IsUnit.of_mul_eq_one (x • C⁻¹.val + y • (1 : Matrix (Fin N) (Fin N) R)) ?_
  subst e
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Units.mul_inv, one_mul, mul_one, smul_smul]
  have h0 : (1 - x) * x = 0 := by rw [sub_mul, one_mul, hx, sub_self]
  have h1 : x * (1 - x) = 0 := by rw [mul_sub, mul_one, hx, sub_self]
  have h2 : (1 - x) * (1 - x) = 1 - x := by rw [sub_mul, one_mul, h1, sub_zero]
  simp only [smul_add, smul_smul, hx, h0, h1, h2, zero_smul, add_zero, zero_add]
  rw [← add_smul, hs, one_smul]

theorem isUnit_companion {R : Type} [CommRing R] {n : ℕ} (a : Fin (n + 1) → R) (ha : IsUnit (a (Fin.last n))) :
    IsUnit (Matrix.of fun i j : Fin (n + 1) => if i.val = 0 then a j else if i.val = j.val + 1 then 1 else 0) := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro y
  obtain ⟨c, hc⟩ := ha
  refine ⟨Fin.snoc (fun i => y i.succ) (((c⁻¹ : Rˣ) : R) * (y 0 - ∑ i : Fin n, a i.castSucc * y i.succ)), ?_⟩
  funext i
  cases i using Fin.cases with
  | zero =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, ← hc]
  | succ j =>
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single j.castSucc]
    · simp
    · intro k _ hk
      have : j.val ≠ k.val := fun e => hk (Fin.ext e.symm)
      simp [this]
    · simp

end ArtinAllFieldsProofs.FrobeniusBasis
end
