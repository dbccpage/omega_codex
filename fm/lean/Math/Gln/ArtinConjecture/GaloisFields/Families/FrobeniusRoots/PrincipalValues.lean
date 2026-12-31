import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.PrincipalRoots
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂

theorem tower_base {p : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld} (h : Tower p T T' Fs F0 m t) :
    ∀ i ≤ m, F0 ≤ t i := by
  intro i
  induction i with
  | zero => intro _; rw [h.1]
  | succ i ih => intro hi; exact (ih (by omega)).trans (h.2 i (by omega)).1.1

theorem map_sqrt_eq_or_eq_neg₃ (l : ℚ) (s : DworkFamily.St.AbsGaloisRat) : s (ArtinGalois.Data.sq l) = ArtinGalois.Data.sq l ∨ s (ArtinGalois.Data.sq l) = -ArtinGalois.Data.sq l := by
  have hx : ArtinGalois.Data.sq l ^ 2 = algebraMap ℚ DworkFamily.St.Qb l :=
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ DworkFamily.St.Qb l) two_pos)
  have h2 : (s (ArtinGalois.Data.sq l)) ^ 2 = ArtinGalois.Data.sq l ^ 2 := by rw [← map_pow, hx, AlgEquiv.commutes]
  have : (s (ArtinGalois.Data.sq l) - ArtinGalois.Data.sq l) * (s (ArtinGalois.Data.sq l) + ArtinGalois.Data.sq l) = 0 := by
    have e : (s (ArtinGalois.Data.sq l) - ArtinGalois.Data.sq l) * (s (ArtinGalois.Data.sq l) + ArtinGalois.Data.sq l) =
      (s (ArtinGalois.Data.sq l)) ^ 2 - ArtinGalois.Data.sq l ^ 2 := by ring
    rw [e, h2, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem psiPrin : PsiConjugatesPrincipalValues := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 K0 hQ hSol φ hφ a
  set B := K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt
  have hkp : d2.kp ≤ d7.kk := (d7.st2.1.1.trans le_sup_left).trans le_sup_right
  have hkkp : d7.frakKPlus ≤ d9.F :=
    le_sup_left.trans (tower_base d9.tower d9.m le_rfl)
  have hkk : d7.kk ≤ B :=
    sup_le ((le_sup_right.trans le_sup_left).trans le_sup_left) (hkkp.trans (le_sup_right.trans le_sup_left))
  have hMtB : d6.Mt ≤ B := le_sup_right
  set s := d8.s a
  have hs : s ∈ DworkFamily.St.Gal d7.kk := d8.cos.1 a
  have hφi : φ⁻¹ ∈ DworkFamily.St.Gal B := Subgroup.inv_mem _ hφ
  have hφkk : φ⁻¹ ∈ DworkFamily.St.Gal d7.kk := ArtinGaloisProofs.PolarizedExtensionReduction.gal_le hkk hφi
  have hφMt := (d6.hMt φ⁻¹).1 (ArtinGaloisProofs.PolarizedExtensionReduction.gal_le hMtB hφi)
  set g := s⁻¹ * φ⁻¹ * s
  have hgkk : g ∈ DworkFamily.St.Gal d7.kk :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hs) hφkk) hs
  have hskp : s ∈ DworkFamily.St.Gal d2.kp := ArtinGaloisProofs.PolarizedExtensionReduction.gal_le hkp hs
  have hsikp : s⁻¹ ∈ DworkFamily.St.Gal d2.kp := Subgroup.inv_mem _ hskp
  have hc1 : d6.c 1 = 0 := by
    have := d6.cocyc 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [mul_one] at this
    have hω : (d2.ω 1 : ZMod p) = 1 := by simp [I2.ω, ArtinGalois.Data.quad]
    rw [hω, one_mul] at this
    exact left_eq_add.1 this
  have hcg : d6.c g = 0 := by
    have e : g = s⁻¹ * (φ⁻¹ * s) := by simp [g, mul_assoc]
    rw [e, d6.cocyc _ hsikp _ (Subgroup.mul_mem _ hφMt.1 hskp), d6.cocyc _ hφMt.1 _ hskp, hφMt.2.1, hφMt.2.2]
    have h0 := d6.cocyc _ hsikp _ hskp
    rw [inv_mul_cancel, hc1] at h0
    simp only [zero_add, Int.cast_one, one_mul]
    exact h0.symm
  have hωg : d2.ω g = 1 := by
    have hφx : φ⁻¹ (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) := by
      have := hφMt.2.2
      simp only [I2.ω, ArtinGalois.Data.quad] at this
      by_contra h; rw [if_neg h] at this; exact absurd this (by decide)
    have hgx : g (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) := by
      have eg : g (ArtinGalois.Data.sq (d2.l1 : ℚ)) = s⁻¹ (φ⁻¹ (s (ArtinGalois.Data.sq (d2.l1 : ℚ)))) := rfl
      rw [eg]
      rcases map_sqrt_eq_or_eq_neg₃ (d2.l1 : ℚ) s with h | h
      · rw [h, hφx]
        conv_lhs => rw [← h]
        exact AlgEquiv.symm_apply_apply s _
      · rw [h, map_neg, hφx]
        rw [← h]
        exact AlgEquiv.symm_apply_apply s _
    simp [I2.ω, ArtinGalois.Data.quad, hgx]
  have hgMt : g ∈ DworkFamily.St.Gal d6.Mt := (d6.hMt g).2 ⟨ArtinGaloisProofs.PolarizedExtensionReduction.gal_le hkp hgkk, hcg, hωg⟩
  have hgM : g ∈ DworkFamily.St.Gal d6.M := (d6.hM g).2 ⟨ArtinGaloisProofs.PolarizedExtensionReduction.gal_le hkp hgkk, hcg⟩
  have hgkM : g ∈ DworkFamily.St.Gal d7.frakKCompositumM := ArtinGaloisProofs.PolarizedExtensionReduction.gal_sup hgkk hgM
  exact d8.hψ.2.1 g hgkM

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
