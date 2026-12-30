import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.OneParameterLines
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis

namespace ProPGrothendieck.SO.A.B
open Multiplicative
theorem exists_pow_mul_oneParameter_eq_conj_mul {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {s : MulAut Y.Q} {q u : ℤ_[p]ˣ} (tp : IsInfiniteTwistedPairMultiplier τ s q u) {n : ℕ} {g : Y.Q} {υ : Multiplicative ℤ_[p] →* MulAut Y.Q}
    (cυ : Continuous fun z : Multiplicative ℤ_[p] × Y.Q => υ z.1 z.2) (υ1 : υ (.ofAdd 1) = τ (.ofAdd 1) ^ n * MulAut.conj g) (m : ℕ) :
    ∃ η : Y.Q, s ^ m * υ (.ofAdd 1) = MulAut.conj η * υ (.ofAdd ((q ^ m : ℤ_[p]ˣ) : ℤ_[p])) * s ^ m := by
  obtain ⟨cτ, hs, -, rel, -⟩ := tp
  have : (In Y).Normal := ⟨by rintro _ ⟨y, rfl⟩ k; exact ⟨k y, MulEquiv.ext fun z => by simp⟩⟩
  let π := QuotientGroup.mk' (In Y)
  have e : ∀ {a b}, a * b⁻¹ ∈ In Y ↔ π a = π b := fun {a b} => by rw [← div_eq_mul_inv]; exact QuotientGroup.eq_iff_div_mem.symm
  have a : ∀ z, π (υ z) = π (τ (z ^ n)) := fun z => e.1 (mul_inv_mem_inner_of_one (a := υ) (b := τ.comp (powMonoidHom n)) cυ (cτ.comp ((continuous_pow n).prodMap continuous_id))
    (by rw [υ1, ← map_pow]; exact this.conj_mem _ ⟨g, rfl⟩ _) z)
  have b : ∀ z, π (s * τ (ofAdd z) * s⁻¹) = π (τ (ofAdd (q * z))) := fun z => e.1 (mul_inv_mem_inner_of_one (a := (MulAut.conj s).toMonoidHom.comp τ) (b := τ.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft q.1)))
    (hs.1.comp (cτ.comp (continuous_id.prodMap (C.continuous_inv_mulAut_of_t2 hs.1)))) (cτ.comp ((continuous_const_mul q.1).prodMap continuous_id)) (by simpa using rel) (ofAdd z))
  have c : ∀ (m : ℕ) z, π (s ^ m) * π (τ (ofAdd z)) * (π (s ^ m))⁻¹ = π (τ (ofAdd ((q ^ m).1 * z))) := fun m => m.rec (by simp) fun m i z => by
    rw [pow_succ, pow_succ, Units.val_mul, mul_assoc (q ^ m).1, ← i, ← b, map_mul, map_mul, map_mul, map_inv]; group
  obtain ⟨η, h⟩ := e.2 (show π (s ^ m * υ (ofAdd 1) * (s ^ m)⁻¹) = π (υ (ofAdd (q ^ m).1)) by
    rw [map_mul, map_mul, map_inv, a, a, ← ofAdd_nsmul, ← ofAdd_nsmul, c, nsmul_one, nsmul_eq_mul, mul_comm])
  exact ⟨η, by rw [h]; group⟩
end ProPGrothendieck.SO.A.B
