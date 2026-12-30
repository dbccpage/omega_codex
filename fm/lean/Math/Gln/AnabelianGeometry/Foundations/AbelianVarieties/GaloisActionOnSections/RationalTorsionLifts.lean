import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.RationalRatios

namespace PadicSections.G.RationalTorsionLifts

open PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem chi_neg (T : ThetaVarietyData K Ω) {w : T.M} (hw : w ∈ T.Λ) (X : T.M) : T.χx (-w) X = (T.χx w X)⁻¹ := by
  simp only [ThetaVarietyData.χx, dif_pos hw, dif_pos (T.Λ.neg_mem hw), ThetaVarietyData.χv]
  have e : (⟨-w, T.Λ.neg_mem hw⟩ : T.Λ) = -⟨w, hw⟩ := rfl
  rw [e, map_neg, AddMonoidHom.neg_apply, toMul_neg, Units.val_inv_eq_inv_val]

theorem key_id {q0 q0i QY QaX QAb QX QA r bA bB : Ω} {N a : ℕ} (hq0 : q0 ≠ 0)
    (H1 : QY * q0 = (bA * bB) ^ a * QaX * QAb) (H2 : QaX * q0 ^ N = QX ^ N * q0) (H3 : r * QAb = QA)
    (H4 : q0i ^ N * q0 ^ N = 1) : r * QY = QA * q0i ^ N * bA ^ a * QX ^ N * bB ^ a := by
  apply mul_right_cancel₀ (mul_ne_zero hq0 (pow_ne_zero N hq0))
  linear_combination (r * q0 ^ N) * H1 + ((bA * bB) ^ a * QAb * r) * H2 + ((bA * bB) ^ a * QX ^ N * q0) * H3
    - (QA * bA ^ a * QX ^ N * bB ^ a * q0) * H4

theorem basis_ex (hC0 : C0) (hDv : Dv) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {a : ℕ} (hpa : ¬ p ∣ a) :
    ∀ x : T.TorsionQuotient a, ∃ B, ∃ hB : B ∈ T.TorsionPreimageSubgroup a,
      (QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup a) : T.TorsionQuotient a) = x ∧ T.IsFixedOverSubfield (k0 K k Ω) B := by
  intro x
  obtain ⟨⟨X0, hX0⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hcl := (hC0 p K k Ω hp hU).1
  have hfl := (hDv p K k Ω hp hU h T hT a hpa).2.2 X0 hX0
  obtain ⟨y, hy, hF⟩ := hT.o6b _ hcl X0 hfl
  have hyT : y ∈ T.TorsionPreimageSubgroup a := by show a • y ∈ T.Λ; exact T.Λ.nsmul_mem hy a
  refine ⟨X0 + y, (T.TorsionPreimageSubgroup a).add_mem hX0 hyT, ?_, hF⟩
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  simpa using T.Λ.neg_mem hy

end PadicSections.G.RationalTorsionLifts
