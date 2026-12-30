import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G
namespace UniformizerNotPthPower

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem charP {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) : CharP C.F p := by
  haveI := hU.1
  exact charP_of_injective_algebraMap (algebraMap K C.F).injective p

theorem const_pow {p : ℕ} (hp : p.Prime) {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (c : Ω) :
    ∃ b : C.F, algebraMap Ω C.F c = b ^ p := by
  haveI := hU.2.2.1
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
  exact ⟨algebraMap Ω C.F z, by rw [← map_pow, hz]⟩

theorem unif_not_pow {p : ℕ} (hp : p.Prime) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    (V : B.HPlace Ω F) (τ : F) (hτ : B.IsUnif V τ) : ¬ ∃ e : F, τ = e ^ p := by
  rintro ⟨e, rfl⟩
  have h0 : V.1.valuation (e ^ p) ≠ 0 := B.Voc_unif_ne_zero V hτ
  have he0 : V.1.valuation e ≠ 0 := by
    intro h; apply h0; rw [map_pow, h, zero_pow hp.ne_zero]
  have hlt : V.1.valuation e < 1 := by
    by_contra h
    push_neg at h
    have := hτ.1
    rw [map_pow] at this
    exact absurd (one_le_pow₀ h : 1 ≤ V.1.valuation e ^ p) (not_le.2 this)
  have hle := hτ.2 e hlt
  rw [map_pow] at hle
  have hp1 : p = (p - 1) + 1 := (Nat.succ_pred_eq_of_pos hp.pos).symm
  have h1 : V.1.valuation e ^ (p - 1) < 1 := pow_lt_one₀ zero_le' hlt (by have := hp.two_le; omega)
  rw [hp1, pow_succ] at hle
  have h2 : V.1.valuation e ^ (p - 1) * V.1.valuation e < 1 * V.1.valuation e :=
    mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 he0)
  rw [one_mul] at h2
  exact absurd hle (not_le.2 h2)

theorem exists_t0 {p : ℕ} (hp : p.Prime) {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hGn : ∀ V : C.CurvePlace₂, ∃ t ∈ C.F₀, t ∈ V.1 ∧ B.IsUnif V (t - algebraMap Ω C.F (C.vl V t))) :
    ∃ t₀ ∈ C.F₀, ¬ ∃ e : C.F, t₀ = e ^ p := by
  haveI := charP hU C
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht, -, hu⟩ := hGn C.inf
  refine ⟨t, ht, ?_⟩
  rintro ⟨e, rfl⟩
  obtain ⟨b, hb⟩ := const_pow hp hU C (C.vl C.inf (e ^ p))
  apply unif_not_pow hp C.inf _ hu
  exact ⟨e - b, by rw [hb, sub_pow_char]⟩

end UniformizerNotPthPower
end PadicSections.G
