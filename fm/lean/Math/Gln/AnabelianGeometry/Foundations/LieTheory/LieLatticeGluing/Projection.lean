import Gln.AnabelianGeometry.Foundations.LieTheory.LieLatticeGluing.LieLatticeData

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {p : ℕ} [Fact p.Prime] {F F0 AA : Type} [Field F] [Algebra ℤ_[p] F] [Algebra ℚ_[p] F]
    [IsScalarTower ℤ_[p] ℚ_[p] F] [Field F0] [Algebra ℤ_[p] F0] [Algebra ℚ_[p] F0]
    [IsScalarTower ℤ_[p] ℚ_[p] F0] [Ring AA] [Algebra ℤ_[p] AA] {n : ℕ}

theorem mem_padicLieLatticeSpan_iff {D : PadicLieLatticePair p F F0 AA n} {v : Matrix (Fin n) (Fin n) F} :
    v ∈ PadicLieLatticeSpan D ↔ ∃ s : ℤ_[p], s ≠ 0 ∧ ∃ x ∈ D.L, algebraMap ℤ_[p] F s • v = D.f1 x := Iff.rfl

theorem HzkGlPr_key (D : PadicLieLatticePair p F F0 AA n) {v : Matrix (Fin n) (Fin n) F} {s t : ℤ_[p]}
    (hs : s ≠ 0) (ht : t ≠ 0) {x y : AA} (hx : x ∈ D.L) (hy : y ∈ D.L)
    (h1 : algebraMap ℤ_[p] F s • v = D.f1 x) (h2 : algebraMap ℤ_[p] F t • v = D.f1 y) :
    (algebraMap ℤ_[p] F0 s)⁻¹ • D.f2 x = (algebraMap ℤ_[p] F0 t)⁻¹ • D.f2 y := by
  have hz := D.inj _ (padicLieLatticePair_smul_sub_smul_mem D hx hy s t) (by
    rw [map_sub, D.h1, D.h1, ← h1, ← h2, smul_smul, smul_smul, mul_comm, sub_self])
  rw [map_sub, D.h2, D.h2, sub_eq_zero] at hz
  have hs0 := algebraMap_padicInt_ne_zero (K := F0) hs
  have ht0 := algebraMap_padicInt_ne_zero (K := F0) ht
  calc (algebraMap ℤ_[p] F0 s)⁻¹ • D.f2 x
      = (algebraMap ℤ_[p] F0 s)⁻¹ • ((algebraMap ℤ_[p] F0 t)⁻¹ •
          (algebraMap ℤ_[p] F0 t • D.f2 x)) := by rw [inv_smul_smul₀ ht0]
    _ = (algebraMap ℤ_[p] F0 s)⁻¹ • ((algebraMap ℤ_[p] F0 t)⁻¹ •
          (algebraMap ℤ_[p] F0 s • D.f2 y)) := by rw [hz]
    _ = (algebraMap ℤ_[p] F0 t)⁻¹ • D.f2 y := by
      rw [smul_smul, smul_smul]; congr 1; field_simp

def LieSpanProjectionFun (D : PadicLieLatticePair p F F0 AA n) (v : PadicLieLatticeSpan D) : Matrix (Fin 2) (Fin 2) F0 :=
  (algebraMap ℤ_[p] F0 (mem_padicLieLatticeSpan_iff.1 v.2).choose)⁻¹ • D.f2 (mem_padicLieLatticeSpan_iff.1 v.2).choose_spec.2.choose

theorem lieSpanProjectionFun_eq (D : PadicLieLatticePair p F F0 AA n) (v : PadicLieLatticeSpan D) {s : ℤ_[p]} (hs : s ≠ 0)
    {x : AA} (hx : x ∈ D.L) (h : algebraMap ℤ_[p] F s • (v : Matrix (Fin n) (Fin n) F) = D.f1 x) :
    LieSpanProjectionFun D v = (algebraMap ℤ_[p] F0 s)⁻¹ • D.f2 x := by
  have hc := (mem_padicLieLatticeSpan_iff.1 v.2).choose_spec
  have hc2 := hc.2.choose_spec
  exact HzkGlPr_key D hc.1 hs hc2.1 hx hc2.2 h

def LieSpanProjection (D : PadicLieLatticePair p F F0 AA n) : PadicLieLatticeSpan D →ₗ⁅ℚ_[p]⁆ Matrix (Fin 2) (Fin 2) F0 where
  toFun := LieSpanProjectionFun D
  map_add' v w := by
    obtain ⟨s, hs, x, hx, hv⟩ := mem_padicLieLatticeSpan_iff.1 v.2
    obtain ⟨t, ht, y, hy, hw⟩ := mem_padicLieLatticeSpan_iff.1 w.2
    have hs0 := algebraMap_padicInt_ne_zero (K := F0) hs
    have ht0 := algebraMap_padicInt_ne_zero (K := F0) ht
    rw [lieSpanProjectionFun_eq D (v + w) (mul_ne_zero hs ht) (D.add _ (D.smul t _ hx) _ (D.smul s _ hy))
      (by show _ • ((v : Matrix (Fin n) (Fin n) F) + w) = _
          rw [map_add, D.h1, D.h1, ← hv, ← hw, map_mul]; module),
      lieSpanProjectionFun_eq D v hs hx hv, lieSpanProjectionFun_eq D w ht hy hw, map_add, D.h2, D.h2, map_mul, smul_add,
      smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> field_simp
  map_smul' a v := by
    obtain ⟨s, hs, x, hx, hv⟩ := mem_padicLieLatticeSpan_iff.1 v.2
    obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective ℤ_[p] a
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    have hs0 := algebraMap_padicInt_ne_zero (K := F0) hs
    have hcF := algebraMap_padicInt_ne_zero (K := F) hc0
    have hcF0 := algebraMap_padicInt_ne_zero (K := F0) hc0
    rw [lieSpanProjectionFun_eq D (a • v) (mul_ne_zero hc0 hs) (D.smul b _ hx) (by
      show _ • (a • (v : Matrix (Fin n) (Fin n) F)) = _
      rw [show a • (v : Matrix (Fin n) (Fin n) F) =
        algebraMap ℚ_[p] F a • (v : Matrix (Fin n) (Fin n) F) from (algebraMap_smul F a _).symm,
        ← hbc, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, D.h1,
        ← hv, smul_smul, smul_smul, map_mul]
      congr 1; field_simp), lieSpanProjectionFun_eq D v hs hx hv, RingHom.id_apply, D.h2,
      ← algebraMap_smul F0 a, ← hbc, map_div₀, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, smul_smul, smul_smul, map_mul]
    congr 1; field_simp
  map_lie' {v w} := by
    obtain ⟨s, hs, x, hx, hv⟩ := mem_padicLieLatticeSpan_iff.1 v.2
    obtain ⟨t, ht, y, hy, hw⟩ := mem_padicLieLatticeSpan_iff.1 w.2
    have hs0 := algebraMap_padicInt_ne_zero (K := F0) hs
    have ht0 := algebraMap_padicInt_ne_zero (K := F0) ht
    show LieSpanProjectionFun D ⁅v, w⁆ = ⁅LieSpanProjectionFun D v, LieSpanProjectionFun D w⁆
    rw [lieSpanProjectionFun_eq D ⁅v, w⁆ (mul_ne_zero hs ht) (D.lie _ hx _ hy) (by
      rw [LieSubalgebra.coe_bracket, Ring.lie_def, map_sub, map_mul D.f1, map_mul D.f1, ← hv, ← hw,
        smul_mul_smul_comm, smul_mul_smul_comm, map_mul, smul_sub, mul_comm (algebraMap ℤ_[p] F t)]),
      lieSpanProjectionFun_eq D v hs hx hv, lieSpanProjectionFun_eq D w ht hy hw, Ring.lie_def, map_sub,
      map_mul D.f2, map_mul D.f2, smul_mul_smul_comm, smul_mul_smul_comm, smul_sub, map_mul,
      mul_inv, mul_comm (algebraMap ℤ_[p] F0 t)⁻¹]

end

end Hzk
end G
end PadicSections
