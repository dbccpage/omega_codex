import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Parametrization
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.TorsionBasis
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.CompatibleDivision
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Statement

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace TateParametrizationKerRange

open PadicSections.G.TorsionCoordinateMap PadicSections.G.TateModuleParametrization

variable {G : Type} [AddCommGroup G] {l : ℕ} [hl : Fact l.Prime] {d : ℕ}

theorem iota_ker (X : Fin d → ℕ → G) (hX0 : ∀ i, X i 0 = 0) (hXs : ∀ i j, l • X i (j + 1) = X i j)
    (hXt : ∀ i j, l ^ j • X i j = 0)
    (hind : ∀ (J : ℕ) (a : Fin d → ℤ), ∑ i, a i • X i J = 0 → ∀ i, (l : ℤ) ^ J ∣ a i)
    (v : Fin d → ℚ_[l]) : iota X hXs hXt v = 0 ↔ ∀ i, ‖v i‖ ≤ 1 := by
  constructor
  · intro h0
    obtain ⟨J, hJ⟩ := good_ex v
    have h2 : parametrizationAtLevel X J v = 0 := by
      rw [← torsionParametrization_eq X hXs hXt v hJ]
      exact h0
    unfold parametrizationAtLevel at h2
    rw [dif_pos hJ] at h2
    unfold psi at h2
    let W : Fin d → ℤ_[l] := fun i => ⟨_, hJ i⟩
    have h3 : ∑ i, (((W i).appr J : ℕ) : ℤ) • X i J = 0 := by
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [natCast_zsmul]
    intro i
    obtain ⟨c, hc⟩ := hind J _ h3 i
    have hmem : W i ∈ Ideal.span {(l : ℤ_[l]) ^ J} := by
      have hs := PadicInt.appr_spec J (W i)
      have ha : (((W i).appr J : ℕ) : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ J} := by
        refine Ideal.mem_span_singleton.2 ⟨(c : ℤ_[l]), ?_⟩
        have := congrArg (fun z : ℤ => (z : ℤ_[l])) hc
        simpa using this
      have := Ideal.add_mem _ hs ha
      simpa using this
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at hmem
    have h4 : ‖(l : ℚ_[l]) ^ J * v i‖ ≤ (l : ℝ) ^ (-(J : ℤ)) := hmem
    rw [padic_norm_prime_pow_mul₂, zpow_neg, zpow_natCast] at h4
    have hpos : (0 : ℝ) < ((l : ℝ) ^ J)⁻¹ := inv_pos.2 (pow_pos (by exact_mod_cast hl.out.pos) J)
    have : ((l : ℝ) ^ J)⁻¹ * ‖v i‖ ≤ ((l : ℝ) ^ J)⁻¹ * 1 := by rwa [mul_one]
    exact le_of_mul_le_mul_left this hpos
  · intro hv
    have hg : good 0 v := by
      rw [good_iff]
      simpa using hv
    show torsionParametrization X v = 0
    rw [torsionParametrization_eq X hXs hXt v hg]
    unfold parametrizationAtLevel
    rw [dif_pos hg]
    exact psi_zero X hX0 _

theorem iota_range (X : Fin d → ℕ → G) (hXs : ∀ i j, l • X i (j + 1) = X i j)
    (hXt : ∀ i j, l ^ j • X i j = 0)
    (hsurj : ∀ (J : ℕ) (y : G), l ^ J • y = 0 → ∃ a : Fin d → ℕ, y = ∑ i, a i • X i J) (y : G) :
    y ∈ (iota X hXs hXt).range ↔ ∃ j : ℕ, l ^ j • y = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨J, hJ⟩ := good_ex v
    refine ⟨J, ?_⟩
    show l ^ J • torsionParametrization X v = 0
    rw [torsionParametrization_eq X hXs hXt v hJ]
    unfold parametrizationAtLevel
    rw [dif_pos hJ]
    exact psi_tors X hXt J _
  · rintro ⟨J, hJ⟩
    obtain ⟨a, rfl⟩ := hsurj J y hJ
    have hne : ((l : ℚ_[l]) ^ J) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
    let v : Fin d → ℚ_[l] := fun i => ((l : ℚ_[l]) ^ J)⁻¹ * (a i : ℚ_[l])
    have hv' : ∀ i, (l : ℚ_[l]) ^ J * v i = (a i : ℚ_[l]) := fun i => by
      simp only [v]
      rw [mul_inv_cancel_left₀ hne]
    have hg : good J v := fun i => by
      rw [hv' i]
      exact (a i : ℤ_[l]).2
    refine ⟨v, ?_⟩
    show torsionParametrization X v = _
    rw [torsionParametrization_eq X hXs hXt v hg]
    unfold parametrizationAtLevel
    rw [dif_pos hg]
    unfold psi
    refine Finset.sum_congr rfl fun i _ => ?_
    apply smul_congr (hXt i J) (⟨_, hg i⟩ : ℤ_[l])
    · exact PadicInt.appr_spec J _
    · have : (⟨_, hg i⟩ : ℤ_[l]) = (a i : ℤ_[l]) := Subtype.ext (hv' i)
      rw [this, sub_self]
      exact Ideal.zero_mem _

theorem pa : PadicSections.G.TateModuleExistenceStatement.DivisibleGroupPrimaryTorsionStructure := by
  intro G _ l _ d hdiv hc
  have hc1 : Nat.card {x : G // l • x = 0} = l ^ d := by
    have := hc 1
    simpa using this
  obtain ⟨e, he, hind1⟩ := PadicSections.G.PrimeTorsionBasis.basis_l G l d hc1
  have hXs := PadicSections.G.TorsionBasisLift.lift_succ hdiv e he
  have hXt := PadicSections.G.TorsionBasisLift.lift_tors hdiv e he
  have hind := PadicSections.G.TorsionBasisLift.indep hdiv e he hind1
  have hsurj : ∀ (J : ℕ) (y : G), l ^ J • y = 0 →
      ∃ a : Fin d → ℕ, y = ∑ i, a i • PadicSections.G.TorsionBasisLift.lift hdiv e i J := fun J y hy => by
    obtain ⟨a, -, h⟩ := PadicSections.G.TorsionBasisLift.surj hdiv e he hind1 (Fact.out : l.Prime).pos J (hc J) y hy
    exact ⟨a, h⟩
  exact ⟨iota _ hXs hXt, iota_ker _ (fun i => rfl) hXs hXt hind, iota_range _ hXs hXt hsurj⟩

end TateParametrizationKerRange
end G
end PadicSections
