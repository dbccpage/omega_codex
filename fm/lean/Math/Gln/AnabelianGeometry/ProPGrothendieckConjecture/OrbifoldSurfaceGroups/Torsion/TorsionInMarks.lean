import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsMarks

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem key_ofAdd_eq_conj_ofAdd_mul {p : ℕ} [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D] [Pf D] (m c : Multiplicative ℤ_[p] →ₜ* D) (u : ℤ_[p]) (x : D)
    (h : x * m (ofAdd u) * x⁻¹ = c (ofAdd 1)) (t : ℤ_[p]) : c (ofAdd t) = x * m (ofAdd (t * u)) * x⁻¹ := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun t => c (ofAdd t) = x * m (ofAdd (t * u)) * x⁻¹) t
    (isClosed_eq (c.continuous.comp continuous_ofAdd) ((continuous_const.mul (m.continuous.comp
      (continuous_ofAdd.comp (continuous_id.mul continuous_const)))).mul continuous_const)) fun a => ?_
  rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, ← conj_pow, h, ← map_pow, ← ofAdd_nsmul, nsmul_one]
theorem torsionInMarksLemma_of (hT : OrbifoldQuotientLemma2) : TorsionInMarksLemma := by
  intro p _ g n P D _ _ _ _ _ _ S φ a m hP hN h0 hm
  obtain ⟨-, t1, -, t2, -⟩ := hT p g n P D S φ a hP hN h0
  choose u hu using hm
  choose x hx using fun i => isConj_iff.1 (hu i)
  have k (i) (t : Multiplicative ℤ_[p]) : φ (S.c i t) = x i * m i (ofAdd (toAdd t * u i)) * (x i)⁻¹ :=
    key_ofAdd_eq_conj_ofAdd_mul (m i) (φ.comp (S.c i)) (u i) (x i) (hx i) (toAdd t)
  have k' (i) (t : Multiplicative ℤ_[p]) : φ (S.c i (ofAdd (toAdd t * ((u i)⁻¹ : ℤ_[p]ˣ)))) = x i * m i t * (x i)⁻¹ := by
    rw [k, toAdd_ofAdd, Units.inv_mul_cancel_right, ofAdd_toAdd]
  refine ⟨fun z hz => ?_, fun i i' q t t' h h1 => ?_⟩
  · obtain ⟨i, q, t, rfl⟩ := t1 z hz
    refine ⟨i, φ q * x i, ofAdd (toAdd t * u i), ?_⟩
    rw [map_mul, map_mul, map_inv, k]
    group
  · obtain ⟨Q, hQ⟩ := hP.1 (x i' * q * (x i)⁻¹)
    obtain ⟨rfl, r, hr⟩ := t2 i i' Q (ofAdd (toAdd t * ((u i)⁻¹ : ℤ_[p]ˣ))) (ofAdd (toAdd t' * ((u i')⁻¹ : ℤ_[p]ˣ)))
      (by rw [map_mul, map_mul, map_inv, k', k', hQ, ← h]; group) (by rw [k']; simpa using h1)
    refine ⟨rfl, ofAdd (toAdd r * u i), ?_⟩
    rw [hQ, k] at hr
    simpa using hr
end ProPGrothendieck.OrbifoldSurfaceGroup
