import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.CoefficientVector

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem zp_mem_FF (S : gaussFieldSetting p CC) (a : ℤ_[p]) : S.zp a ∈ S.FF := by
  have hcl : IsClosed {b : ℤ_[p] | S.zp b ∈ S.FF} := (isClosed_FF S).preimage S.zp_cont
  refine PadicInt.denseRange_natCast.induction_on a hcl ?_
  intro n
  simp only [Set.mem_setOf_eq, map_natCast]
  exact natCast_mem S.FF n

theorem et_hom_smul {K : Subfield CC} {P : isometricAutFixing K → ℤ_[p]} (hP : Hom K P) (a : ℤ_[p]) :
    Hom K (fun σ => a * P σ) := by
  have h := et_hom_lin hP hP a 0
  simp only [zero_mul, add_zero] at h
  exact h

theorem kummer_decomposition_linear_combination {S : gaussFieldSetting p CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]}
    {P Q : isometricAutFixing S.FF → ℤ_[p]} {β γ : Fin S.g → CC} {x' y' : CC}
    (hP : ∀ σ : isometricAutFixing S.FF, S.zp (P σ) = ∑ j, β j * S.zp (κ j σ) + (σ.1 x' - x'))
    (hQ : ∀ σ : isometricAutFixing S.FF, S.zp (Q σ) = ∑ j, γ j * S.zp (κ j σ) + (σ.1 y' - y'))
    (a b : ℤ_[p]) (σ : isometricAutFixing S.FF) :
    S.zp (a * P σ + b * Q σ) = ∑ j, (S.zp a * β j + S.zp b * γ j) * S.zp (κ j σ) +
      (σ.1 (S.zp a * x' + S.zp b * y') - (S.zp a * x' + S.zp b * y')) := by
  rw [map_add, map_mul, map_mul, hP σ, hQ σ, map_add, map_mul, map_mul, isometricAut_fixes_zp, isometricAut_fixes_zp]
  have e1 : ∑ j, (S.zp a * β j + S.zp b * γ j) * S.zp (κ j σ) =
      S.zp a * ∑ j, β j * S.zp (κ j σ) + S.zp b * ∑ j, γ j * S.zp (κ j σ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1]
  ring

end AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

end
