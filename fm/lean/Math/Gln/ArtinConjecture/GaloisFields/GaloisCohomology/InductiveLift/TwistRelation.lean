import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.Annihilation
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section rel
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

theorem red_rel (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) {j : ℕ}
    (σv : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + 2 * S.ν + S.m))) (ρ' : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.ν + S.m)))
    (zp : Matrix (Fin p) (Fin p) (GradedQuotientModule S 𝔟)) (h : G)
    (hrel : (push (Ideal.Quotient.factor
        (filtrationIdeal_antitone S 𝔟 (show j + S.ν + S.m ≤ j + 2 * S.ν + S.m by omega))) σv h).val =
        op ((FiltrationIdeal₂ S 𝔟 (j + S.ν)).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.ν + S.m))))
          (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree (j + S.ν)) zp) * (ρ' h).val) :
    (push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + 2 * S.ν + S.m by omega))) σv h).val =
      op ((FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))))
        (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree j) (p ^ S.ν • zp)) *
      (push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + S.ν + S.m by omega))) ρ' h).val := by
  have hkj : j ≤ j + S.ν := Nat.le_add_right _ _
  have h2 := congrArg (fun X => X.map (Ideal.Quotient.factor
    (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + S.ν + S.m by omega)))) hrel
  simp only [Matrix.map_mul] at h2
  have e1 := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 (show j + S.ν + S.m ≤ j + 2 * S.ν + S.m by omega))
    (filtrationIdeal_antitone S 𝔟 (show j + S.m ≤ j + S.ν + S.m by omega)) σv) h
  rw [← e1]
  simp only [push, generalLinearGroup_map_val] at h2 ⊢
  rw [h2]
  congr 1
  refine op_map _ _ ((FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m)))) _
    (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree j) (p ^ S.ν • zp)) fun a b => ?_
  show Ideal.Quotient.factor _ (io S 𝔟 (j + S.ν) (zp a b)) = io S 𝔟 j ((p ^ S.ν • zp) a b)
  rw [factor_io_eq_io_nsmul S 𝔟 hkj, Matrix.smul_apply, show j + S.ν - j = S.ν by omega]

theorem twist_rel (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) {j : ℕ} (hj : S.m ≤ j)
    (ρ'' τ1 σv1 : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.m))) (z zp : Matrix (Fin p) (Fin p) (GradedQuotientModule S 𝔟)) (h : G)
    (h1 : (ρ'' h).val = op ((FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))))
      (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree j) z) * (τ1 h).val)
    (h2 : (σv1 h).val = op ((FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))))
      (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree j) (p ^ S.ν • zp)) * (τ1 h).val) :
    (ρ'' h).val = op ((FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))))
      (entrywiseAddEquiv (n := p) (gradedModuleAddEquiv S 𝔟 hfree j) (z - p ^ S.ν • zp)) * (σv1 h).val := by
  rw [h1, h2, ← mul_assoc, ← op_add _ (Jk_mul_Jk_eq_bot S 𝔟 (by omega)), ← map_add, sub_add_cancel]

end rel
end ArtinGaloisProofs.LiftingIterationStep
