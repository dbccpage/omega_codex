import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Idempotent

open NumberField Matrix
noncomputable section
namespace MumfordTateTateForms.LU

theorem exists_integral_eigenvector {p : ℕ} [Fact p.Prime] {K L ν : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Fintype ν] [DecidableEq ν]
    (k : IntermediateField ℚ_[p] ℂ_[p]) (io : K →+* ℂ_[p]) (hk : ∀ x, io x ∈ k) (ψ : L →ₐ[K] Matrix ν ν K) (s : L →+* ℂ_[p]) (lam : ν → ℂ_[p])
    (m : ∀ a, lam a ∈ k ∧ ‖lam a‖ ≤ 1) (n : lam ≠ 0) (d : Fintype.card ν = Module.finrank K L) (h : ∀ x, s (algebraMap K L x) = io x)
    (e : ∀ x, lam ᵥ* (ψ x).map io = s x • lam) : (∀ x, s x ∈ k) ∧ ∃ (g : ν → 𝓞 L) (c : ℂ_[p]), c ∈ k ∧ ‖c‖ ≤ 1 ∧ (∀ a, lam a = c * s (g a)) ∧
      ∀ x a, ∑ a', ψ x a' a • (g a' : L) = x * g a := by
  classical
  have ev : ∀ y b, ∑ a', lam a' * io (ψ y a' b) = s y * lam b := fun y b => by
    simpa [Matrix.vecMul, dotProduct] using congrFun (e y) b
  obtain ⟨a1, ha1⟩ := Function.ne_iff.mp n
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_max_image Finset.univ (fun a => ‖lam a‖) ⟨a1, Finset.mem_univ _⟩
  have hpos : 0 < ‖lam a₀‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr ha1) (ha₀ a1 (Finset.mem_univ _))
  have h0 : lam a₀ ≠ 0 := norm_pos_iff.mp hpos
  have hs1 : ∀ y, s y ∈ k := fun y => by
    have h1 : s y = (∑ a', lam a' * io (ψ y a' a₀)) / lam a₀ := by
      rw [ev y a₀, mul_div_assoc, div_self h0, mul_one]
    rw [h1]
    exact div_mem (sum_mem fun a' _ => mul_mem (m a').1 (hk _)) (m a₀).1
  let T : L →ₗ[K] (ν → K) :=
    { toFun := fun y a' => ψ y a' a₀
      map_add' := fun y z => by funext a'; simp [map_add]
      map_smul' := fun c y => by funext a'; simp [map_smul] }
  have hTinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun y hy => ?_
    have h2 : ∀ a', ψ y a' a₀ = 0 := fun a' => congrFun hy a'
    have h3 := ev y a₀
    simp only [h2, map_zero, mul_zero, Finset.sum_const_zero] at h3
    exact (map_eq_zero s).mp ((mul_eq_zero.mp h3.symm).resolve_right h0)
  haveI : FiniteDimensional K L :=
    Module.finite_of_finrank_pos (by rw [← d]; exact Fintype.card_pos_iff.mpr ⟨a₀⟩)
  have hTsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card, d])).mp hTinj
  choose xx hxx using fun a => hTsurj (Pi.single a 1)
  have hla : ∀ a, lam a = s (xx a) * lam a₀ := fun a => by
    have h1 := ev (xx a) a₀
    have h2 : ∀ a', ψ (xx a) a' a₀ = (Pi.single a (1 : K) : ν → K) a' := fun a' => by
      have h := congrFun (hxx a) a'
      exact h
    simp only [h2] at h1
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_apply, hb])
      (fun h => absurd (Finset.mem_univ a) h)] at h1
    simpa using h1
  have hxn : ∀ a, ‖s (xx a)‖ ≤ 1 := fun a => by
    have h3 := ha₀ a (Finset.mem_univ a)
    rw [hla a, norm_mul] at h3
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hpos
  obtain ⟨σ, g, hσ, hg⟩ := exists_common_unit_denominator s xx hxn
  have hσ0 : s σ ≠ 0 := by
    intro h5
    rw [h5, norm_zero] at hσ
    exact zero_ne_one hσ
  have hc0 : lam a₀ / s σ ≠ 0 := div_ne_zero h0 hσ0
  have hl : ∀ a, lam a = lam a₀ / s σ * s (g a) := fun a => by
    rw [← hg a, map_mul, hla a]
    field_simp
  refine ⟨hs1, g, lam a₀ / s σ, div_mem (m a₀).1 (hs1 _), ?_, hl, ?_⟩
  · rw [norm_div, hσ, div_one]
    exact (m a₀).2
  · intro y a
    apply s.injective
    apply mul_left_cancel₀ hc0
    rw [map_sum, Finset.mul_sum, map_mul]
    calc ∑ a', lam a₀ / s σ * s (ψ y a' a • (g a' : L))
        = ∑ a', lam a' * io (ψ y a' a) :=
          Finset.sum_congr rfl fun a' _ => by rw [Algebra.smul_def, map_mul, h, hl a']; ring
      _ = s y * lam a := ev y a
      _ = lam a₀ / s σ * (s y * s (g a)) := by rw [hl a]; ring

end MumfordTateTateForms.LU
