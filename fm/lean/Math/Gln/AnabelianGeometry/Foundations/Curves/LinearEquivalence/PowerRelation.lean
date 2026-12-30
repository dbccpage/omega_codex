import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Constants

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

theorem partner_inf_delta (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (hA : ∀ g : Gal ka₂ K₂ l, ActsAs ka₂ K₂ l g 0 ↔ ActsAs ka₁ K₁ l (al g) 0)
    (H : Subgroup (Gal ka₂ K₂ l)) :
    partner al (H ⊓ Delta ka₂ K₂ l) = partner al H ⊓ Delta ka₁ K₁ l := by
  have hD : partner al (Delta ka₂ K₂ l) = Delta ka₁ K₁ l := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (mem_delta_iff_actsAs_zero₂ _).2 ((hA g).1 ((mem_delta_iff_actsAs_zero₂ g).1 hg))
    · intro hy
      refine ⟨al.symm y, (mem_delta_iff_actsAs_zero₂ _).2 ((hA _).2 ?_), ?_⟩
      · have : al (al.symm y) = y := al.apply_symm_apply y
        rw [this]; exact (mem_delta_iff_actsAs_zero₂ y).1 hy
      · exact al.apply_symm_apply y
  unfold partner at *
  rw [Subgroup.map_inf_eq _ _ _ al.toMulEquiv.injective, hD]

end

section
variable {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
  [Field K₁] [Field K₂] {l : ℕ}

theorem kummerRelation_one_one_pow (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l)
    (z' : ℕ → M ka₁ K₁ l) (hz : IsPrimitiveRootSystem l z) (hz' : IsPrimitiveRootSystem l z') (hl : l.Prime)
    (hl₁ : (l : ka₁) ≠ 0) (hl₂ : (l : ka₂) ≠ 0) (S : Subgroup (Gal ka₂ K₂ l))
    (hS : ∀ g ∈ S, g ∈ Delta ka₂ K₂ l) (hS' : ∀ g ∈ S, al g ∈ Delta ka₁ K₁ l)
    (c : M ka₁ K₁ l) (hc : c ∈ Fix (partner al S)) (hc0 : c ≠ 0) :
    PrimePowerKummerRelation al z z' S 1 1 (c ^ l) := by
  refine ⟨one_ne_zero, pow_ne_zero _ hc0, ?_⟩
  intro g hg y y' hy hy' i hgi
  rw [pow_one] at hy hy'
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hl.ne_zero] at hy; exact zero_ne_one hy
  have hgy : g y = y := hS g hg y (rootOfUnity_mem_constSet l hl hl₂ y hy)
  have hzi : z 1 ^ i = 1 := by
    rw [hgy] at hgi
    have : (z 1 ^ i - 1) * y = 0 := by rw [sub_mul, ← hgi]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hy0
  have hdvd : l ^ 1 ∣ i := ((hz 1).1.pow_eq_one_iff_dvd i).1 hzi
  have hz'i : z' 1 ^ i = 1 := ((hz' 1).1.pow_eq_one_iff_dvd i).2 hdvd
  rw [hz'i, one_mul]
  have hy'0 : y' ≠ 0 := by
    rintro rfl; rw [zero_pow hl.ne_zero] at hy'; exact pow_ne_zero _ hc0 hy'.symm
  set e := y' * c⁻¹ with he
  have he1 : e ^ l = 1 := by rw [he, mul_pow, hy', inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hc0)]
  have hy'e : y' = c * e := by rw [he]; field_simp
  have hag : al g ∈ partner al S := ⟨g, hg, rfl⟩
  have hc1 : al g c = c := (IntermediateField.mem_fixedField_iff _ _).1 hc _ hag
  have he2 : al g e = e := hS' g hg e (rootOfUnity_mem_constSet l hl hl₁ e he1)
  rw [hy'e, map_mul, hc1, he2]

end

end G
end PadicSections

end
