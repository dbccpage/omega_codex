import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ResidueFormula.DivisorImage
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LimitDifferential.LevelData
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.ClassOfProduct
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D ℂ_[l] K)

theorem principalUnit_prod_and_unitClass_prod (hN1 : N1) {ι : Type} (s : Finset ι) (u : ι → K) (hu : ∀ q ∈ s, U1 (u q)) :
    U1 (∏ q ∈ s, u q) ∧ C.toCe.cl (∏ q ∈ s, u q) = ∑ q ∈ s, C.toCe.cl (u q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨oneUnit_one, by simp [unitClass_one_eq_zero C]⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun q hq => hu q (Finset.mem_insert_of_mem hq))
    have hua := hu a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨oneUnit_mul₂ C _ _ hua h1, ?_⟩
    rw [unit_class_mul C hN1 _ _ (isUnit_of_oneUnit₂ C _ hua) (isUnit_of_oneUnit₂ C _ h1), h2]

end D
section T
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}

theorem exists_points_levelDatum_prod (hN1 : N1) (hW1 : W1) (S : Sv P r) (z : S.Z) (hz : S.at z 0 = 0) (n : ℕ) :
    ∃ (N : ℕ) (y : Fin (r + 1) × Fin N → ℂ_[l]) (x y' : S.K), (∀ q, ‖y q‖ < 1) ∧
      S.at z n = ∑ q : Fin (r + 1) × Fin N, S.C.toCe.cl (S.C.pt q.1 (y q)) ∧
      IsLevelDatum S.C z n (∏ q : Fin (r + 1) × Fin N, S.C.pt q.1 (y q)) x y' := by
  have hg : S.at z n ∈ S.C.toCe.G 1 := (z.1 n).2
  obtain ⟨t, hth, ht1, -, hgt⟩ := (((hN1 S.K S.C.toCe).2.2 1 zero_le_one).1 (S.at z n)).mp hg
  obtain ⟨N, hN, hWN⟩ := hW1 r (IntegerSubring₃ k) S.D
  have hAlg : IsAlgClosed (⊤ : Subfield ℂ_[l]) := IsAlgClosed.of_ringEquiv _ _ Subfield.topEquiv.symm
  obtain ⟨y, hy, hprod⟩ := hWN ℂ_[l] S.K S.C ⊤ t hAlg hth ht1 (fun j i => Subfield.mem_top _)
  set y' : Fin (r + 1) × Fin N → ℂ_[l] := fun q => y q.1 q.2
  have hy1 : ∀ q, ‖y' q‖ < 1 := by
    intro q
    by_contra hc
    have h1 : 1 ≤ ‖y' q‖ := not_lt.mp hc
    have h2 : 1 ≤ ‖y' q‖ ^ N := one_le_pow₀ h1
    exact absurd (lt_of_le_of_lt (h2.trans (hy q.1 q.2).2) ht1) (lt_irrefl _)
  have hpe : (1 + t) = ∏ q : Fin (r + 1) × Fin N, S.C.pt q.1 (y' q) := by
    rw [hprod, ← Finset.univ_product_univ, Finset.prod_product]
  have hpu : ∀ q ∈ (Finset.univ : Finset (Fin (r + 1) × Fin N)), U1 (S.C.pt q.1 (y' q)) :=
    fun q _ => lt_of_le_of_lt (norm_pt_sub_one_le S.C.toLr q.1 (y' q)) (hy1 q)
  obtain ⟨hU, hcl⟩ := principalUnit_prod_and_unitClass_prod S.C hN1 Finset.univ _ hpu
  have hat : S.at z n = S.C.toCe.cl (∏ q : Fin (r + 1) × Fin N, S.C.pt q.1 (y' q)) := by rw [hgt, hpe]
  have hc : S.C.toCe.cl ((∏ q : Fin (r + 1) × Fin N, S.C.pt q.1 (y' q)) ^ l ^ n) = S.C.toCe.cl 1 := by
    rw [unit_class_pow S.C hN1 _ (isUnit_of_oneUnit₂ S.C _ hU), ← hat, unitClass_one_eq_zero S.C]
    have := prime_pow_smul_level_add S.C z 0 n
    rw [zero_add] at this
    rw [this]; exact hz
  obtain ⟨x, hx, w, hw, ux, uw, he⟩ :=
    ((hN1 S.K S.C.toCe).2.1 _ 1 ((isUnit_of_oneUnit₂ S.C _ hU).pow _) isUnit_one).2.mp hc
  exact ⟨N, y', x, w, hy1, by rw [hat, hcl], hx, hw, hU, ux, uw, hat, by rw [he, one_mul]⟩

end T
end PadicSections.G.LocalCurveModels
