import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.WeilPairingData
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.GaloisEquivariance

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace WeilPairingProduct

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians Matrix

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T T' : ThetaVarietyData K Ω)

theorem fst_cl (A : (T.prod T').M) : jFst T T' (cl (T.prod T') A) = cl T A.1 := rfl
theorem snd_cl (A : (T.prod T').M) : jSnd T T' (cl (T.prod T') A) = cl T' A.2 := rfl

theorem fst_inl (a : ThetaQuotientGroup T) : jFst T T' (jInl T T' a) = a := by
  induction a using QuotientAddGroup.induction_on with | H X => rfl
theorem fst_inr (b : ThetaQuotientGroup T') : jFst T T' (jInr T T' b) = 0 := by
  induction b using QuotientAddGroup.induction_on with | H X => rfl
theorem snd_inl (a : ThetaQuotientGroup T) : jSnd T T' (jInl T T' a) = 0 := by
  induction a using QuotientAddGroup.induction_on with | H X => rfl
theorem snd_inr (b : ThetaQuotientGroup T') : jSnd T T' (jInr T T' b) = b := by
  induction b using QuotientAddGroup.induction_on with | H X => rfl

theorem decomp (z : ThetaQuotientGroup (T.prod T')) : z = jInl T T' (jFst T T' z) + jInr T T' (jSnd T T' z) := by
  induction z using QuotientAddGroup.induction_on with
  | H X =>
    have e : X = ((X.1, 0) : T.M × T'.M) + ((0, X.2) : T.M × T'.M) := Prod.ext (by simp) (by simp)
    conv_lhs => rw [e]
    rfl

theorem eq_zero_iff (z : ThetaQuotientGroup (T.prod T')) : z = 0 ↔ jFst T T' z = 0 ∧ jSnd T T' z = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩
    rw [decomp T T' z, h1, h2, map_zero, map_zero, add_zero]

variable {T T'}

theorem weilPairing_prod₂ (n : ℕ) (A B : (T.prod T').M) (hA : n • A.1 ∈ T.Λ) (hA' : n • A.2 ∈ T'.Λ)
    (hB : n • B.1 ∈ T.Λ) (hB' : n • B.2 ∈ T'.Λ) :
    (T.prod T').ee n A B = T.ee n A.1 B.1 * T'.ee n A.2 B.2 := by
  have h1 : n • A ∈ (T.prod T').Λ := AddSubgroup.mem_prod.2 ⟨hA, hA'⟩
  have h2 : n • B ∈ (T.prod T').Λ := AddSubgroup.mem_prod.2 ⟨hB, hB'⟩
  simp only [ThetaVarietyData.ee, ThetaVarietyData.χx, dif_pos h1, dif_pos h2, dif_pos hA, dif_pos hA', dif_pos hB, dif_pos hB',
    ThetaProductGaloisEquivariance.chiv_prod_eq_mul]
  exact mul_div_mul_comm (_ : Ω) _ _ _

theorem tors {l : ℕ} [Fact l.Prime] {n : Type} (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (hker : ∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) (j : ℕ) (x : n → ℤ_[l]) (A : T.M)
    (hA : ι (((l : ℚ_[l]) ^ j)⁻¹ • fun i => (x i : ℚ_[l])) = cl T A) : l ^ j • A ∈ T.Λ := by
  rw [← QuotientAddGroup.eq_zero_iff]
  have hne : ((l : ℚ_[l]) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have : ((l ^ j • A : T.M) : ThetaQuotientGroup T) = ι ((l ^ j : ℕ) • (((l : ℚ_[l]) ^ j)⁻¹ • fun i => (x i : ℚ_[l]))) := by
    rw [map_nsmul, hA]; rfl
  rw [this, hker]
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [mul_inv_cancel_left₀ hne]
  exact (x i).2

end WeilPairingProduct
end G
end PadicSections
