import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.RationalTensors
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeFiniteness
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.LatticeIntegralStability

variable {B : Base}

lemma norm_p_lt : ‖(B.p : Ql B.p)‖ < 1 := by
  have : (B.p : Ql B.p) = ((B.p : ℚ_[B.p]) : Ql B.p) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

lemma p_mem (k : ℕ) : (B.p : Ql B.p) ^ k ∈ Zbp B :=
  mem_Zbp.2 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) norm_p_lt.le)

lemma pow_mono (z : Ql B.p) {k k' : ℕ} (h : k ≤ k') : ‖(B.p : Ql B.p) ^ k' * z‖ ≤ ‖(B.p : Ql B.p) ^ k * z‖ := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt.le h) (norm_nonneg _)

lemma pow_norm (z : Ql B.p) : ∃ k : ℕ, ‖(B.p : Ql B.p) ^ k * z‖ ≤ 1 := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hp : 0 < ‖(B.p : Ql B.p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 B.fp.out.ne_zero)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos one_pos hz') norm_p_lt
  refine ⟨k, ?_⟩
  rw [norm_mul, norm_pow]
  rw [lt_div_iff₀ hz'] at hk
  exact hk.le

lemma pow_norm_fin {ι : Type} [Fintype ι] (z : ι → Ql B.p) : ∃ k : ℕ, ∀ i, ‖(B.p : Ql B.p) ^ k * z i‖ ≤ 1 := by
  choose k hk using fun i => pow_norm (z i)
  exact ⟨∑ i, k i, fun i => (pow_mono _ (Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i))).trans (hk i)⟩

lemma pow_smul_mem {M : Type} [AddCommGroup M] [Module (Ql B.p) M] (P : Submodule (Zbp B) M) (k : ℕ) {x : M}
    (hx : x ∈ P) : ((B.p : Ql B.p) ^ k) • x ∈ P :=
  P.smul_mem ⟨_, p_mem k⟩ hx

lemma zsmul_mem {M : Type} [AddCommGroup M] [Module (Ql B.p) M] (P : Submodule (Zbp B) M) {a : Ql B.p}
    (ha : a ∈ Zbp B) {x : M} (hx : x ∈ P) : a • x ∈ P :=
  P.smul_mem ⟨a, ha⟩ hx

lemma exists_pow_smul_mem_tensorPowerLattice (n m : ℕ) (x : TensorPowerDetModel (Ql B.p) n m) : ∃ k : ℕ, ((B.p : Ql B.p) ^ k) • x ∈ TensorPowerLattice (Ql B.p) n m (Zbp B) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    choose kq hkq using fun q : Fin m => pow_norm_fin (show Fin n → Ql B.p from f (.inl q))
    obtain ⟨ku, hku⟩ := pow_norm (show Ql B.p from f (.inr ()))
    obtain ⟨k0, hk0⟩ := pow_norm r
    let K := ∑ q, kq q + ku
    have hq : ∀ q, kq q ≤ K := fun q =>
      (Finset.single_le_sum (fun j _ => Nat.zero_le (kq j)) (Finset.mem_univ q)).trans (Nat.le_add_right _ _)
    have hgen : PiTensorProduct.tprod (Ql B.p) (fun j => ((B.p : Ql B.p) ^ K) • f j) ∈ TensorPowerLattice (Ql B.p) n m (Zbp B) := by
      refine Submodule.subset_span ⟨fun j => ((B.p : Ql B.p) ^ K) • f j, fun q t => ?_, ?_, rfl⟩
      · exact mem_Zbp.2 ((pow_mono _ (hq q)).trans (hkq q t))
      · exact mem_Zbp.2 ((pow_mono _ (Nat.le_add_left ku _)).trans hku)
    refine ⟨k0 + K * (m + 1), ?_⟩
    have e : PiTensorProduct.tprod (Ql B.p) (fun j => ((B.p : Ql B.p) ^ K) • f j) =
        ((B.p : Ql B.p) ^ (K * (m + 1))) • PiTensorProduct.tprod (Ql B.p) f := by
      rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ]
      simp [pow_mul]
    rw [smul_smul, pow_add, mul_assoc, mul_comm _ r, ← mul_assoc, ← smul_smul, ← e]
    exact zsmul_mem _ (mem_Zbp.2 hk0) hgen
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [smul_add, pow_add, mul_comm, mul_smul, mul_comm, mul_smul]
    exact Submodule.add_mem _ (pow_smul_mem _ _ ha) (pow_smul_mem _ _ hb)

end ArtinGaloisProofs.CoefficientLatticeFiniteness
