import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ShiftedDegreeIdentity

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace EvaluationRingHom

def sc (a : ℚ) : ℚ →+ ℚ := AddMonoidHom.mulLeft a⁻¹

theorem sc_inj {a : ℚ} (ha : 0 < a) : Function.Injective (sc a) := by
  intro x y h
  simp only [sc, AddMonoidHom.coe_mulLeft] at h
  exact mul_left_cancel₀ (inv_ne_zero ha.ne') h

theorem sc_le {a : ℚ} (ha : 0 < a) (x y : ℚ) : sc a x ≤ sc a y ↔ x ≤ y := by
  simp only [sc, AddMonoidHom.coe_mulLeft]
  exact mul_le_mul_iff_of_pos_left (inv_pos.2 ha)

def thR {k R : Type} [Field k] [CommRing R] [Algebra k R] {a : ℚ} (ha : 0 < a) : HahnSeries ℚ k →+* HahnSeries ℚ R where
  toFun x := (HahnSeries.embDomainRingHom (sc a) (sc_inj ha) (sc_le ha) x).map (algebraMap k R)
  map_one' := by
    rw [map_one]; ext r; simp [HahnSeries.coeff_one]
  map_mul' x y := by
    rw [map_mul]; exact HahnSeries.map_mul ((algebraMap k R : k →+* R) : k →ₙ+* R)
  map_zero' := by rw [map_zero]; ext r; simp
  map_add' x y := by rw [map_add]; ext r; simp

theorem thR_coeff {k R : Type} [Field k] [CommRing R] [Algebra k R] {a : ℚ} (ha : 0 < a) (x : HahnSeries ℚ k) (r : ℚ) :
    (thR (R := R) ha x).coeff r = algebraMap k R (x.coeff (a * r)) := by
  have hr : r = sc a (a * r) := by simp [sc, ← mul_assoc, inv_mul_cancel₀ ha.ne']
  change ((HahnSeries.embDomainRingHom (sc a) (sc_inj ha) (sc_le ha) x).map (algebraMap k R)).coeff r = _
  rw [HahnSeries.map_coeff]
  congr 1
  conv_lhs => rw [hr]
  exact HahnSeries.embDomain_coeff

variable {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L]
  {R : Type} [CommRing R] [Algebra k R] (T : UnitRootTestData ka K k) (D : DualNodeData k L T.m)

theorem th_eq (hq' : 0 < (Nat.card ka : ℚ)) (l : ℕ) (f : L) :
    (DualNodeData.th T D l f : HahnSeries ℚ R) = thR (pow_pos hq' l) (D.θ f) := by
  have hs : ∃ y : HahnSeries ℚ R, ∀ r : ℚ, y.coeff r = algebraMap k R ((D.θ f).coeff ((Nat.card ka : ℚ) ^ l * r)) :=
    ⟨thR (pow_pos hq' l) (D.θ f), fun r => thR_coeff _ _ r⟩
  have h := Classical.epsilon_spec hs
  ext r
  rw [thR_coeff]
  exact h r

end EvaluationRingHom
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
