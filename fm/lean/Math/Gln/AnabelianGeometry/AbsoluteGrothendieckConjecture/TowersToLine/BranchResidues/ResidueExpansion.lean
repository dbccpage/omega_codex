import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormKillingGenerator

namespace AbsoluteGrothendieck.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem algebraMap_mem_place₂ (b : Place k F) (c : k) : algebraMap k F c ∈ b.1 := b.2.1 c

theorem natCast_mem_place (b : Place k F) (N : ℕ) : (N : F) ∈ b.1 := by
  rw [← map_natCast (algebraMap k F) N]
  exact algebraMap_mem_place₂ b _

theorem exists_expansion_in_uniformiser (b : Place k F) {t : F} (ht : IsUnif b t) : ∀ (N : ℕ) (z : F), z ∈ b.1 →
    ∃ q z' : F, z' ∈ b.1 ∧ q ∈ b.1 ∧ dx k F q / dx k F t ∈ b.1 ∧ z = q + t ^ N * z' := by
  have hdx := dx_ne_zero_of_uniformiser b ht
  have ht0 : t ≠ 0 := ht.1
  have htm : t ∈ b.1 := (b.1.valuation_le_one_iff _).1 ht.2.1.le
  intro N
  induction N with
  | zero => intro z hz; exact ⟨0, z, hz, zero_mem b.1, by simp, by simp⟩
  | succ N ih =>
    intro z hz
    obtain ⟨q, z', hz', hq, hdq, rfl⟩ := ih z hz
    obtain ⟨c, hc⟩ := exists_value_thm b hz'
    have hvt : b.1.valuation t ≠ 0 := by simpa using ht0
    have hw : (z' - algebraMap k F c) / t ∈ b.1 := by
      rw [← b.1.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hvt)]
      exact ht.2.2 _ hc
    refine ⟨q + algebraMap k F c * t ^ N, (z' - algebraMap k F c) / t, hw, ?_, ?_, ?_⟩
    · exact add_mem hq (mul_mem (algebraMap_mem_place₂ b c) (pow_mem htm N))
    · have e : dx k F (q + algebraMap k F c * t ^ N) / dx k F t =
          dx k F q / dx k F t + algebraMap k F c * ((N : F) * t ^ (N - 1)) := by
        rw [map_add, ← Algebra.smul_def, (dx k F).map_smul, Derivation.leibniz_pow, Algebra.smul_def,
          nsmul_eq_mul, smul_eq_mul]
        field_simp
        try ring
      rw [e]
      exact add_mem hdq (mul_mem (algebraMap_mem_place₂ b c)
        (mul_mem (natCast_mem_place b N) (pow_mem htm _)))
    · field_simp
      ring

theorem dx_div_dx_uniformiser_mem (b : Place k F) {t z : F} (ht : IsUnif b t) (hz : z ∈ b.1) :
    dx k F z / dx k F t ∈ b.1 := by
  have hdx := dx_ne_zero_of_uniformiser b ht
  have ht0 : t ≠ 0 := ht.1
  have htm : t ∈ b.1 := (b.1.valuation_le_one_iff _).1 ht.2.1.le
  obtain ⟨s, hs0, hs⟩ := dlog_exists_mul_dx_mem b
  obtain ⟨N, hN⟩ := cutex_arch b t (s * dx k F t) ht.2.1 (mul_ne_zero hs0 hdx)
  obtain ⟨q, z', hz', -, hdq, rfl⟩ := exists_expansion_in_uniformiser b ht (N + 1) z hz
  have e : dx k F (q + t ^ (N + 1) * z') / dx k F t = dx k F q / dx k F t +
      (((N : F) + 1) * t ^ N * z' + t * (t ^ N / (s * dx k F t)) * (s * dx k F z')) := by
    rw [map_add, Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  rw [e]
  refine add_mem hdq (add_mem ?_ ?_)
  · refine mul_mem (mul_mem ?_ (pow_mem htm N)) hz'
    exact add_mem (natCast_mem_place b N) (one_mem b.1)
  · refine mul_mem (mul_mem htm ?_) (hs z' hz')
    have hpos : 0 < b.1.valuation (s * dx k F t) := zero_lt_iff.2 (by simpa using mul_ne_zero hs0 hdx)
    rw [← b.1.valuation_le_one_iff, map_div₀, div_le_one₀ hpos, map_pow]
    exact hN

end
end
end AbsoluteGrothendieck.TowerFormsPoints.S8
