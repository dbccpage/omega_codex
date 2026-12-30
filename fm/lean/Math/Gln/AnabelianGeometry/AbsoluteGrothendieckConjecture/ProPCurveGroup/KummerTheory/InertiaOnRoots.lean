import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω]

theorem exists_root_eq_uniformiserRoot_pow_mul_unit {O : ValuationSubring Ω} {V : Place k M} (hO : O.comap (algebraMap M Ω) = V.1) {t : M}
    (ht : IsUnif V t) {N : ℕ} (hN : 0 < N) {s : Ω} (hs : s ^ N = algebraMap M Ω t) {f : M} (hf : f ≠ 0)
    {r : Ω} (hr : r ^ N = algebraMap M Ω f) :
    ∃ w : Ω, O.valuation w = 1 ∧ (∃ u : M, w ^ N = algebraMap M Ω u) ∧ r = s ^ ord V f * w := by
  have ht0 : t ≠ 0 := ht.1
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [zero_pow hN.ne'] at hs
    exact (map_ne_zero_iff _ (algebraMap M Ω).injective).2 ht0 hs.symm
  have htn : t ^ ord V f ≠ 0 := zpow_ne_zero _ ht0
  have hu0 : f / t ^ ord V f ≠ 0 := div_ne_zero hf htn
  have hou : ord V (f / t ^ ord V f) = 0 := by
    rw [ord_div V hf htn, ord_zpow, ord_unif V ht, mul_one, sub_self]
  have hwN : (r / s ^ ord V f) ^ N = algebraMap M Ω (f / t ^ ord V f) := by
    rw [div_pow, hr, map_div₀, map_zpow₀, ← hs]
    congr 1
    rw [← zpow_natCast (s ^ ord V f), ← zpow_mul, ← zpow_natCast s N, ← zpow_mul, mul_comm]
  have hvu : O.valuation (algebraMap M Ω (f / t ^ ord V f)) = 1 := by
    have h1 : algebraMap M Ω (f / t ^ ord V f) ∈ O := by
      rw [← ValuationSubring.mem_comap, hO]; exact (mem_iff_ord V _).2 hou.ge
    have h2 : (algebraMap M Ω (f / t ^ ord V f))⁻¹ ∈ O := by
      rw [← map_inv₀, ← ValuationSubring.mem_comap, hO]
      exact (mem_iff_ord V _).2 (by rw [ord_inv, hou, neg_zero])
    exact (valuation_eq_one_iff_mem_and_inv_mem₆ O ((map_ne_zero_iff _ (algebraMap M Ω).injective).2 hu0)).2 ⟨h1, h2⟩
  have hvw : O.valuation (r / s ^ ord V f) = 1 := by
    have h1 : O.valuation (r / s ^ ord V f) ^ N = 1 := by rw [← map_pow, hwN, hvu]
    rcases lt_trichotomy (O.valuation (r / s ^ ord V f)) 1 with h | h | h
    · exact absurd h1 (ne_of_lt (pow_lt_one₀ zero_le h hN.ne'))
    · exact h
    · exact absurd h1 (ne_of_gt (one_lt_pow₀ h hN.ne'))
  refine ⟨_, hvw, ⟨_, hwN⟩, ?_⟩
  field_simp

variable [IsGalois M Ω] [IsAlgClosed Ω]

theorem canonicalGenerator_apply_root (p : ℕ) [Fact p.Prime] {ε : ℕ → k} {V : Place k M} {O : ValuationSubring Ω}
    {γ : Ω ≃ₐ[M] Ω} (hγ : NuO p ε V O γ) {e : ℕ} {f : M} (hf : f ≠ 0) {r : Ω}
    (hr : r ^ p ^ e = algebraMap M Ω f) : γ r = algebraMap k Ω (ε e) ^ ord V f * r := by
  have hN : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) hN
  obtain ⟨w, hw1, ⟨u, hu⟩, hrw⟩ := exists_root_eq_uniformiserRoot_pow_mul_unit hγ.1.1 ht hN hs hf hr
  have hγs : γ s = algebraMap k Ω (ε e) * s := by
    rw [IsScalarTower.algebraMap_apply k M Ω]; exact hγ.2 t e s ht hs
  have hγw : γ w = w := stabiliser_fixes_root_of_unit hγ.1.1 hN hw1 hγ.1.2 (by rw [hu, AlgEquiv.commutes])
  rw [hrw, map_mul, map_zpow₀, hγs, hγw, mul_zpow, mul_assoc]

theorem inertia_fixes_root_of_dvd_ord {O : ValuationSubring Ω} {V : Place k M} (hO : O.comap (algebraMap M Ω) = V.1)
    {δ : Ω ≃ₐ[M] Ω} (hδ : stabilisesValuationRing O δ) {N : ℕ} (hN : 0 < N) {f : M} (hf : f ≠ 0) (hd : (N : ℤ) ∣ ord V f)
    {r : Ω} (hr : r ^ N = algebraMap M Ω f) : δ r = r := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) hN
  obtain ⟨w, hw1, ⟨u, hu⟩, hrw⟩ := exists_root_eq_uniformiserRoot_pow_mul_unit hO ht hN hs hf hr
  obtain ⟨q, hq⟩ := hd
  have hsq : s ^ ord V f = algebraMap M Ω (t ^ q) := by
    rw [hq, zpow_mul, zpow_natCast, hs, map_zpow₀]
  rw [hrw, map_mul, hsq, AlgEquiv.commutes, stabiliser_fixes_root_of_unit hO hN hw1 hδ (by rw [hu, AlgEquiv.commutes])]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
