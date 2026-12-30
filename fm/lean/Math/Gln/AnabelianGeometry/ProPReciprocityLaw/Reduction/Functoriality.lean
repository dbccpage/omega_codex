import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Domination

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction
open Matrix Family Rosati Fock

section
variable {d d' d'' : ℕ} {μ : (Fin d → ℚ) → ℝ} {μ' : (Fin d' → ℚ) → ℝ} {μ'' : (Fin d'' → ℚ) → ℝ}
  {α : Matrix (Fin d') (Fin d) ℚ}

variable (μ μ' α) in
def HasLipschitzMultiple : Prop := ∃ N : ℕ, N ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, μ' (N • α *ᵥ x) ≤ C * μ x

namespace HasLipschitzMultiple

theorem mul {β} (hβ : HasLipschitzMultiple μ' μ'' β) (hα : HasLipschitzMultiple μ μ' α) :
    HasLipschitzMultiple μ μ'' (β * α) := by
  obtain ⟨⟨N, hN, C, hC, H⟩, N', hN', C', hC', H'⟩ := And.intro hβ hα
  refine ⟨N * N', by positivity, C * C', by positivity, fun x => ?_⟩
  grw [mul_smul, ← mulVec_mulVec, ← mulVec_smul β N', H, H', mul_assoc]

theorem add {β} (flat : IsFlat μ') (hα : HasLipschitzMultiple μ μ' α) (hβ : HasLipschitzMultiple μ μ' β) :
    HasLipschitzMultiple μ μ' (α + β) := by
  obtain ⟨⟨N, hN, C, hC, H⟩, N', hN', C', hC', H'⟩ := And.intro hα hβ
  refine ⟨N * N', by positivity, 2 * (N' ^ 2 * C + N ^ 2 * C'), by positivity, fun x => ?_⟩
  rw [show (N * N') • (α + β) *ᵥ x = N' • N • α *ᵥ x + N • N' • β *ᵥ x by rw [add_mulVec]; module]
  grw [flat.add_le, flat.nsmul_le N' (N • α *ᵥ x), flat.nsmul_le N (N' • β *ᵥ x), H, H']
  exact le_of_eq (by ring)

theorem of_exists (flat : IsFlat μ')
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∃ n : Fin d → ℤ, μ' (α *ᵥ (x + Int.cast ∘ n)) ≤ C * μ x) :
    HasLipschitzMultiple μ μ' α := by
  obtain ⟨⟨C, hC, H⟩, N, hN, H'⟩ := And.intro h (exists_nsmul_mulVec_eq α)
  refine ⟨N, hN, N ^ 2 * C, by positivity, fun x => ?_⟩
  obtain ⟨n, hn⟩ := H x
  obtain ⟨m, hm⟩ := H' n
  rw [← flat.periodic _ m, ← hm, ← smul_add, ← mulVec_add, mul_assoc]
  grw [flat.nsmul_le, hn]

theorem isLipschitz {φ : Matrix (Fin d') (Fin d) ℤ} (h : HasLipschitzMultiple μ μ' (φ.map Int.cast))
    (flat : IsFlat μ') (div : ∀ N ≠ 0, IsDivisible μ N) : IsLipschitz μ μ' φ := by
  obtain ⟨N, hN, C, hC, H⟩ := h
  obtain ⟨C', H'⟩ := div N hN
  refine ⟨C * C', fun x => ?_⟩
  obtain ⟨n, hn⟩ := H' x
  grw [mul_assoc, ← hn, ← H]
  rw [mulVec_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hN), mulVec_add,
    ← flat.periodic _ (φ *ᵥ n)]
  exact (congrArg (μ' <| _ + ·) (funext ((Int.castRingHom ℚ).map_mulVec φ n))).le

def subalgebra (flat : IsFlat μ) : Subalgebra ℚ (Matrix (Fin d) (Fin d) ℚ) where
  carrier := {α | HasLipschitzMultiple μ μ α}
  mul_mem' := mul
  add_mem' := add flat
  algebraMap_mem' c := ⟨c.den, c.den_nz, c.num ^ 2, by positivity, fun x =>
    le_of_eq_of_le (congrArg μ (by ext; simp [Algebra.algebraMap_eq_smul_one, smul_mulVec, ← mul_assoc]))
      (flat.zsmul_le c.num x)⟩

end HasLipschitzMultiple
end

theorem Fock.IsNormalised.exists_tropicalTheta_le {p g g' : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}
    {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {B f α} (h : IsNormalised ι Ω B f)
    (hP : Parallelogram) (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω) (hΩ' : IsPeriodMatrix Ω')
    (hα : IsRationalHom Ω Ω' α) (hB : αᵀ * riemannForm ℚ g' * α + B = riemannForm ℚ g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∃ n : Fin (g + g) → ℤ,
      tropicalTheta ι Ω' (α *ᵥ (x + Int.cast ∘ n)) ≤ C * tropicalTheta ι Ω x := by
  obtain ⟨θ, hθ, -, le⟩ := exists_isNormalised ι hP hp hΩ'
  obtain ⟨M, hM, H⟩ := (hB ▸ (hθ.pullback hα).mul h).exists_exp_le hP hp hΩ
  refine ⟨M ^ 2, by positivity, fun x => (H x).imp fun n hn => ?_⟩
  grw [Pi.mul_apply, map_mul, norm_mul, h.norm_le, mul_one, pullback_toReal, le] at hn
  rw [Real.exp_le_exp, neg_le_neg_iff, mulVec_smul] at hn
  grw [← hn, ← (hP p g' ι Ω' hp hΩ').1.nsmul_le]
  exact (congrArg _ (by match_scalars; field_simp)).le

theorem functoriality_of (h : Parallelogram) : Functoriality := by
  intro p g _ ι Ω hp hΩ
  obtain ⟨θ, hθ, -⟩ := exists_isNormalised ι h hp hΩ
  have div (N) (hN : N ≠ 0) : IsDivisible (tropicalTheta ι Ω) N := by
    have hα : IsRationalHom Ω Ω ((N⁻¹ : ℚ) • 1) := IsRationalHom.one.smul _
    obtain ⟨C, -, H⟩ := ((hθ.pullback hα).pow (N * N - 1)).exists_tropicalTheta_le h hp hΩ hΩ hα <| by
      rw [← succ_nsmul', Nat.sub_one_add_one (by positivity), ← Nat.cast_smul_eq_nsmul ℚ]
      simp [mul_smul, hN]
    exact ⟨C, by simpa only [smul_mulVec, one_mulVec] using H⟩
  refine ⟨div, fun g' Ω' φ hΩ' hφ => ?_⟩
  have flat := (h p g ι Ω hp hΩ).1
  have flat' := (h p g' ι Ω' hp hΩ').1
  obtain ⟨θ', hθ', -⟩ := exists_isNormalised ι h hp hΩ'
  obtain ⟨u, hu, ⟨v, hv⟩, H⟩ := exists_cayley hΩ.1 hΩ'.1 hφ
  have hα := ((IsRationalHom.of_isHom hφ).mul hu).smul 4
  have hβ : (2 : ℚ) • u - 1 ∈ endomorphisms Ω := sub_mem (Subalgebra.smul_mem _ hu _) (one_mem _)
  let S := HasLipschitzMultiple.subalgebra flat
  have h₁ := HasLipschitzMultiple.of_exists flat' ((hθ.pullback hβ).exists_tropicalTheta_le h hp hΩ hΩ' hα H)
  have h₂ : (2 : ℚ) • u - 1 ∈ S := HasLipschitzMultiple.of_exists flat
    ((hθ'.pullback hα).exists_tropicalTheta_le h hp hΩ hΩ hβ ((add_comm _ _).trans H))
  have h₃ : v ∈ S := mem_of_mul_eq_one (by simpa using S.smul_mem (S.add_mem h₂ S.one_mem) 2⁻¹) hv
  exact HasLipschitzMultiple.isLipschitz (by simpa [Matrix.mul_assoc, hv] using h₁.mul (S.smul_mem h₃ 4⁻¹)) flat' div

end MainClauses.AnabelianReciprocity.ProP.Reduction
