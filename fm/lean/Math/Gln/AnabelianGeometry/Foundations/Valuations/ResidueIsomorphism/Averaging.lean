import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueIsomorphism.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueIsomorphism.AveragingLemma

noncomputable section

namespace PadicSections
namespace G

open B

theorem residueAveraging_holds : ResidueAveraging := by
  intro _ _ p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ _ S _ _ O _ _ W hW hSt Sb _ hin ρ _ hsurj hred
    X H _ hHo hHn hHX a haH hres
  classical
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  obtain ⟨e, he⟩ := towerGroup_open_normal_index_eq_pow k₁ L A l (Set.range S) hl H hHn hHo
  have hdvd : (H.subgroupOf X).index ∣ l ^ e := he ▸ Subgroup.relIndex_dvd_index_of_le hHX
  have hp0 : ((p : ℕ) : twT k₁ L A l (Set.range S)) = 0 := by
    rw [← map_natCast (algebraMap L (twT k₁ L A l (Set.range S))), ← map_natCast (algebraMap k₁ L),
      CharP.cast_eq_zero, map_zero, map_zero]
  have hcop : Nat.Coprime (l ^ e) p := Nat.Coprime.pow_left e ((Nat.coprime_primes hl hp).2 hpl.symm)
  have hu : ((l ^ e : ℕ) : twT k₁ L A l (Set.range S)) * ((Nat.gcdA (l ^ e) p : ℤ) : twT k₁ L A l (Set.range S)) = 1 := by
    have h2 := Nat.gcd_eq_gcd_ab (l ^ e) p
    rw [hcop] at h2
    have h3 := congrArg (fun z : ℤ => (z : twT k₁ L A l (Set.range S))) h2
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_one, Int.cast_one] at h3
    rw [hp0, zero_mul, add_zero] at h3
    exact h3.symm
  have hst : ∀ σ ∈ X, ∀ y ∈ W, σ y ∈ W := fun σ _ y hy => (hSt σ y).2 hy
  have hHa : ∀ h ∈ H, h (a : twT k₁ L A l (Set.range S)) = a := fun h hh =>
    (IntermediateField.mem_fixedField_iff _ _).1 haH h hh
  let r : W →+* AlgebraicClosure (IsLocalRing.ResidueField W) :=
    (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
      (IsLocalRing.residue W)
  have hr : ∀ σ ∈ X, ∀ h : σ (a : twT k₁ L A l (Set.range S)) ∈ W, r ⟨σ a, h⟩ = r ⟨a, a.2⟩ := by
    intro σ hσ h
    obtain ⟨τ, rfl⟩ := hsurj σ
    have hτ : τ ∈ X.comap ρ := hσ
    have hfix := (IntermediateField.mem_fixedField_iff _ _).1 hres τ hτ
    have := hred τ a h
    rw [hfix] at this
    exact this.symm
  obtain ⟨a', hfx, hra⟩ := exists_invariant_of_image_invariant X H W hst (a : twT k₁ L A l (Set.range S)) a.2 hHa
    (l ^ e) hdvd (pow_ne_zero _ hl.ne_zero) _ hu r hr
  exact ⟨a', (IntermediateField.mem_fixedField_iff _ _).2 hfx, hra⟩

end G
end PadicSections
