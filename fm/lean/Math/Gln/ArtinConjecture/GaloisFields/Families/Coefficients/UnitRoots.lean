import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Statement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Continuity

set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescendedFormCoefficients
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

theorem mulVec_norm {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] (M : Matrix n n (Ql p))
    (hM : ∀ i j, ‖M i j‖ ≤ 1) (v : n → Ql p) : ‖M *ᵥ v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg v) fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hM i j)).trans (norm_le_pi_norm v j)

theorem root_norm {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] (M N : Matrix n n (Ql p))
    (hMN : N * M = 1) (hM : ∀ i j, ‖M i j‖ ≤ 1) (hN : ∀ i j, ‖N i j‖ ≤ 1) (z : Ql p) (hz : z ≠ 0)
    (h : M.charpolyRev.eval z⁻¹ = 0) : ‖z‖ = 1 := by
  have hd : (1 - z⁻¹ • M).det = 0 := by
    rw [← h, Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases e : i = j <;> simp [Matrix.one_apply, e] <;> ring
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero] at h0
  have e1 : M *ᵥ v = z • v := by
    conv_rhs => rw [h0]
    rw [smul_inv_smul₀ hz]
  have e2 : z • (N *ᵥ v) = v := by rw [← Matrix.mulVec_smul, ← e1, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
  have hp : 0 < ‖v‖ := norm_pos_iff.2 hv
  have a1 := mulVec_norm M hM v
  rw [e1, norm_smul] at a1
  have a2 : ‖v‖ ≤ ‖z‖ * ‖v‖ := by
    calc ‖v‖ = ‖z‖ * ‖N *ᵥ v‖ := by rw [← norm_smul, e2]
      _ ≤ ‖z‖ * ‖v‖ := mul_le_mul_of_nonneg_left (mulVec_norm N hN v) (norm_nonneg _)
  exact le_antisymm (le_of_mul_le_mul_right (by linarith) hp) (le_of_mul_le_mul_right (by linarith) hp)

theorem pow_one_int {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (Ql p))
    (hM : ∀ i j, ‖M i j‖ ≤ 1) : ∀ (e : ℕ) i j, ‖(M ^ e) i j‖ ≤ 1
  | 0, i, j => by by_cases e : i = j <;> simp [Matrix.one_apply, e]
  | e + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (pow_one_int M hM e i k) (norm_nonneg _) (hM k j)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem mat_int (hψ : ∀ g ∈ Gal (D.kF ⊔ A.M), ‖(A.ψ g).val 0 0‖ = 1) (g : AbsGaloisRat) (i j : Fin B.p) :
    ‖ArtinGaloisProofs.DescentLocalParameters.mat A 1 g i j‖ ≤ 1 := by
  simp only [ArtinGaloisProofs.DescentLocalParameters.mat]
  split
  · rw [ArtinGaloisProofs.DescentLocalParameters.ent_eq, MonoidHom.one_apply, Units.val_one, mul_one]
    exact (hψ _ ‹_›).le
  · simp

theorem roots_unit (hψ : ∀ g ∈ Gal (D.kF ⊔ A.M), ‖(A.ψ g).val 0 0‖ = 1) {g : AbsGaloisRat} (hg : g ∈ Gal D.K) (e : ℕ)
    (he : e ≠ 0) {a : Multiset ℂ} (h : hp B (a.map (· ^ e)) = A.Pol 1 (g ^ e))
    (z : ℂ) (hz : z ∈ a) (hz0 : z ≠ 0) : ‖B.iC.symm z‖ = 1 := by
  have hge : g ^ e ∈ Gal D.K := pow_mem hg e
  have hw : B.iC.symm (z ^ e) ≠ 0 := by simpa [he] using hz0
  have h0 : (hp B (a.map (· ^ e))).eval (B.iC.symm (z ^ e))⁻¹ = 0 := by
    rw [hp, eval_multiset_prod]
    refine Multiset.prod_eq_zero ?_
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp]
    exact ⟨z, hz, by simp [hz0]⟩
  rw [h] at h0
  have hN : ArtinGaloisProofs.DescentLocalParameters.mat A 1 (g ^ e)⁻¹ * ArtinGaloisProofs.DescentLocalParameters.mat A 1 (g ^ e) = 1 := by
    rw [← ArtinGaloisProofs.DescentLocalParameters.mat_mul A 1 _ hge, inv_mul_cancel, ArtinGaloisProofs.DescentLocalParameters.mat_one]
  have hv : A.Pol 1 (g ^ e) = (ArtinGaloisProofs.DescentLocalParameters.mat A 1 (g ^ e)).charpolyRev :=
    congrArg Matrix.charpolyRev (ArtinGaloisProofs.DescentLocalParameters.rho_val A 1 hge)
  rw [hv] at h0
  have := root_norm _ _ hN (mat_int A hψ _) (mat_int A hψ _) _ hw h0
  rw [map_pow, norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) he).1 this

end ArtinGaloisProofs.DescendedFormCoefficients
