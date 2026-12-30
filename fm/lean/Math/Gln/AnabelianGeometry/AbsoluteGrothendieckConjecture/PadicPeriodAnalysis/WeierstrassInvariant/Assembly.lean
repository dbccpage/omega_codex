import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeRepresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem iota_int (y : ℤ_[p]) : ‖S.ι y‖ ≤ 1 := by
  refine PadicInt.denseRange_natCast.induction_on y
    (isClosed_le (continuous_norm.comp S.ι_cont) continuous_const) fun n => ?_
  show ‖S.ι (n : ℤ_[p])‖ ≤ 1
  rw [map_natCast]; exact IsUltrametricDist.norm_natCast_le_one Cp n

theorem kappa_le_of_twisted_approximation (hN : W4Norm S) (hT : openSubgroupLatticeActionStatement S) (H : Subgroup G) (hH : IsOpen (H : Set G))
    (A : ℝ) (hA : 0 < A) :
    ∃ ν0 : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ (a : padicRationalSpace p S.h) (ν : ℕ), ν0 ≤ ν →
      (p : ℚ_[p]) ^ ν • a ∈ S.T → (p : ℚ_[p]) ^ (ν - 1) • a ∉ S.T → ∀ ε' : ℝ,
      (∀ j, ∃ o ∈ S.C, ‖o - S.c j a‖ ≤ A ∧ ∀ σ ∈ H, S.act σ a - a ∈ S.T →
        ‖S.ι (S.chi σ : ℤ_[p]) * σ • o - o‖ ≤ A * ε') →
      κ ≤ ε' := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set ρH : H →* ((Fin S.h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin S.h → ℤ_[p])) := (latticeRepresentation S).comp H.subtype
    with hρH
  have hρcont : ∀ v, Continuous fun σ : H => ρH σ v :=
    fun v => (latticeRepresentation_cont S v).comp continuous_subtype_val
  have hρDe : ∀ σ : H, (σ : G) ∈ S.De → ρH σ = 1 := fun σ hσ => latticeRepresentation_eq_one_of_fixes S σ hσ
  obtain ⟨cT, hcT⟩ := hT H hH S.h ρH hρcont hρDe
  obtain ⟨k, hk⟩ := act_sub_self_mem_T S hN
  obtain ⟨δ, hδ, hlow⟩ := c_lower S hN
  set D : ℝ := (p : ℝ) ^ ((k : ℝ) + cT) with hD
  have hDpos : 0 < D := Real.rpow_pos_of_pos hp0 _
  obtain ⟨N, hN'⟩ := pow_unbounded_of_one_lt (A / δ) hp1
  refine ⟨N + 1, δ / (D * A), div_pos hδ (mul_pos hDpos hA), ?_⟩
  intro a ν hν hTa hnT ε' ho
  obtain ⟨j, hj⟩ := hlow a ν (by omega) hTa hnT
  obtain ⟨o, hoC, hoc, hoσ⟩ := ho j
  have hpν : (p : ℝ) ^ N ≤ (p : ℝ) ^ ν := pow_le_pow_right₀ hp1.le (by omega)
  have hpνpos : 0 < (p : ℝ) ^ ν := pow_pos hp0 ν
  have hup : ‖o‖ ≤ (p : ℝ) ^ (((ν + k : ℕ) : ℝ) + cT) * (A * ε') := by
    refine hcT (ν + k) o hoC (A * ε') fun σ hρ _ => ?_
    have hσa : S.act σ a - a ∈ S.T := hk σ ν a hρ hTa
    exact hoσ σ σ.2 hσa
  have hAlt : A < δ * (p : ℝ) ^ ν := by
    have : A / δ < (p : ℝ) ^ ν := lt_of_lt_of_le hN' hpν
    rwa [div_lt_iff₀ hδ, mul_comm] at this
  have hlo : δ * (p : ℝ) ^ ν ≤ ‖o‖ := by
    have hne : ‖o - S.c j a‖ ≠ ‖S.c j a‖ := ne_of_lt (lt_of_le_of_lt hoc (lt_of_lt_of_le hAlt hj))
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    rw [sub_add_cancel] at this
    rw [this]; exact hj.trans (le_max_right _ _)
  have hsplit : (p : ℝ) ^ (((ν + k : ℕ) : ℝ) + cT) = (p : ℝ) ^ ν * D := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_add hp0]; congr 1; push_cast; ring
  have hmain : δ ≤ D * A * ε' := by
    have h1 := hlo.trans hup
    rw [hsplit] at h1
    have h2 : (p : ℝ) ^ ν * δ ≤ (p : ℝ) ^ ν * (D * A * ε') := by linarith
    exact le_of_mul_le_mul_left h2 hpνpos
  rw [div_le_iff₀ (mul_pos hDpos hA)]; linarith

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
