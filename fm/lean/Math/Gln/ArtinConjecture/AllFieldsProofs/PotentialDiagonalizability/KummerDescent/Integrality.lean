import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerDescent.KummerInvariance
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusIterationDescent
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E]

theorem int_mono (u z : Fl p) (M K : ℕ) (r : Cfl p)
    (h : algebraMap (Fl p) (Cfl p) z = algebraMap (Fl p) (Cfl p) (u ^ M) * r) :
    algebraMap (Fl p) (Cfl p) (u ^ K * z) = algebraMap (Fl p) (Cfl p) (u ^ (M + K)) * r := by
  rw [map_mul, h, pow_add, map_mul]; ring

theorem int_one (u : Fl p) (hu : u ≠ 0) (hu1 : nF u < 1) (t : OE E ⊗[ℤ_[p]] WittVectorsOfTilt p) :
    ∃ N : ℕ, ∀ ψ : SpecialFibreComponents E, ∃ z : Fl p,
      algebraMap (Fl p) (Cfl p) z = algebraMap (Fl p) (Cfl p) (u ^ N) * wittTensorReduction ψ t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ => ⟨0, by simp⟩⟩
  | tmul a w =>
    obtain ⟨x, y, hy, e⟩ := IsFractionRing.div_surjective (A := Fl p) (WittVector.constantCoeff w)
    have y0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos y0) hu1
    have hd : y ∣ u ^ N := (tilt_dvd_iff_nF_le _ _).2 (by rw [tiltNorm_pow₃]; exact hN.le)
    obtain ⟨q, hq⟩ := hd
    refine ⟨N, fun ψ => ⟨ψ a * x * q, ?_⟩⟩
    have ey : algebraMap (Fl p) (Cfl p) y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    have e2 : wittTensorReduction ψ (a ⊗ₜ[ℤ_[p]] w) = algebraMap (Fl p) (Cfl p) (ψ a) * WittVector.constantCoeff w := by
      unfold wittTensorReduction
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      rfl
    rw [e2, ← e, hq]
    simp only [map_mul]
    field_simp
  | add s t hs ht =>
    obtain ⟨N1, h1⟩ := hs
    obtain ⟨N2, h2⟩ := ht
    refine ⟨N1 + N2, fun ψ => ?_⟩
    obtain ⟨z1, e1⟩ := h1 ψ
    obtain ⟨z2, e2⟩ := h2 ψ
    refine ⟨u ^ N2 * z1 + u ^ N1 * z2, ?_⟩
    rw [map_add, int_mono u z1 N1 N2 _ e1, int_mono u z2 N2 N1 _ e2, map_add, Nat.add_comm N2 N1, mul_add]

theorem int_pow (u : Fl p) (hu : u ≠ 0) (hu1 : nF u < 1) (Y : Matrix (Fin n) (Fin n) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p)) :
    ∃ N : ℕ, ∀ (ψ : SpecialFibreComponents E) (a b : Fin n), ∃ z : Fl p,
      algebraMap (Fl p) (Cfl p) z = algebraMap (Fl p) (Cfl p) (u ^ N) * (Y.map (wittTensorReduction ψ)) a b := by
  choose Nf hf using fun (a b : Fin n) => int_one u hu hu1 (Y a b)
  refine ⟨∑ a, ∑ b, Nf a b, fun ψ a b => ?_⟩
  obtain ⟨z, hz⟩ := hf a b ψ
  have hle : Nf a b ≤ ∑ a, ∑ b, Nf a b :=
    (Finset.single_le_sum (f := fun b => Nf a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, Nf a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨u ^ K * z, ?_⟩
  rw [hK, int_mono u z _ K _ hz, Matrix.map_apply]

end ArtinAllFieldsProofs.FrobeniusIterationDescent
