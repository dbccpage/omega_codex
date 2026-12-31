import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.ResidueMap

noncomputable section

namespace PadicSections
namespace G
namespace DegreeCardinality

open IntermediateField Polynomial

theorem fin_card {F : Type} [Field F] (N : ℕ) (hN : 1 < N) (h : ∀ x : F, x ^ N = x) :
    Finite F ∧ Nat.card F ≤ N := by
  classical
  set P : F[X] := X ^ N - X with hPdef
  have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hN
  have hroot : ∀ x, x ∈ P.roots := fun x =>
    (mem_roots hP).2 (by simp [P, IsRoot, h x])
  have hfin : Finite F := Set.finite_univ_iff.1
    ((P.roots.toFinset.finite_toSet).subset (fun x _ => Multiset.mem_toFinset.2 (hroot x)))
  letI := Fintype.ofFinite F
  refine ⟨hfin, ?_⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  calc (Finset.univ : Finset F).card ≤ P.natDegree :=
        Polynomial.card_le_degree_of_subset_roots (fun x _ => hroot x)
    _ = N := FiniteField.X_pow_card_sub_X_natDegree_eq F hN

theorem uqadeg_holds : OpenSubgroupUniqueness.UnramifiedPlaceDegreeFormula := by
  intro p ka K _ _ _ _ _ hK H hO u hu hI d f g hd hg hf hgf hmin
  have hp : p.Prime := CharP.char_is_prime ka p
  set M : IntermediateField K (HE.Cl K) := OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H with hMdef
  have hfixM : ∀ σ ∈ H, ∀ x : M, σ (x : HE.Cl K) = x := fun σ hσ x =>
    (mem_fixedField_iff H _).1 (IntermediateField.mem_inf.1 x.2).1 σ hσ
  have hd1 : 1 ≤ d := hg.1
  have hN1 : 1 < p ^ (d * f) := Nat.one_lt_pow (by positivity) hp.one_lt
  have hgfF := HR.frobenius_pow_mul_degree p g u d hg f hf
  have h1 : ∀ x : IsLocalRing.ResidueField (u.comap (algebraMap M (HE.Cl K))),
      x ^ (p ^ (d * f)) = x := by
    intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff, comap_valuation_lt_one_iff_map]
    have ha' : algebraMap M (HE.Cl K) (a : M) ∈ u := a.2
    have key := hgfF.2.2 _ ha'
    have hfx : (g ^ f) (algebraMap M (HE.Cl K) (a : M)) = algebraMap M (HE.Cl K) (a : M) :=
      hfixM _ hgf a
    rw [hfx, Valuation.map_sub_swap] at key
    simpa using key
  obtain ⟨hfin, hle⟩ := fin_card _ hN1 h1
  have hkv : Finite (IsLocalRing.ResidueField (HE.below u)) :=
    Nat.finite_of_card_ne_zero (by rw [hd]; exact (pow_pos hp.pos d).ne')
  letI : Algebra (IsLocalRing.ResidueField (HE.below u))
      (IsLocalRing.ResidueField (u.comap (algebraMap M (HE.Cl K)))) :=
    (IsLocalRing.ResidueField.map (InertiaResidueHom.resHom M u)).toAlgebra
  have : Module.Finite (IsLocalRing.ResidueField (HE.below u))
      (IsLocalRing.ResidueField (u.comap (algebraMap M (HE.Cl K)))) := Module.Finite.of_finite
  set m := Module.finrank (IsLocalRing.ResidueField (HE.below u))
      (IsLocalRing.ResidueField (u.comap (algebraMap M (HE.Cl K)))) with hm
  have hcard : Nat.card (IsLocalRing.ResidueField (u.comap (algebraMap M (HE.Cl K)))) =
      p ^ (d * m) := by
    rw [Module.natCard_eq_pow_finrank (K := IsLocalRing.ResidueField (HE.below u)), hd, ← pow_mul]
  have hm1 : 1 ≤ m := Module.finrank_pos
  have hmf : m ≤ f := by
    have h2 : p ^ (d * m) ≤ p ^ (d * f) := hcard ▸ hle
    have h3 := (Nat.pow_le_pow_iff_right hp.one_lt).1 h2
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have : Algebra.IsAlgebraic M (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) M
  obtain ⟨σ, hσs, hσf⟩ := FrobeniusAbovePlace.frob_over (F := M) (L := HE.Cl K) u 1
  let h : HE.GK K := σ.restrictScalars K
  have hH : h ∈ H := mem_of_fixes_separableFixedField H hO h (fun x hx => σ.commutes ⟨x, hx⟩)
  have hgm := HR.frobenius_pow_mul_degree p g u d hg m hm1
  have hI2 := InertiaResidueHom.inert_of_same u h (g ^ m) (p ^ (d * m))
    ⟨hσs, fun a ha => by
      have := hσf a ha
      rw [hcard, pow_one] at this
      exact this⟩ ⟨hgm.2.1, hgm.2.2⟩
  have hgmH : g ^ m ∈ H := by
    have := H.mul_mem hH (hI _ hI2)
    rwa [mul_inv_cancel_left] at this
  have hfm : f ≤ m := by
    by_contra hc
    exact hmin m hm1 (Nat.lt_of_not_le hc) hgmH
  rw [hcard, le_antisymm hmf hfm]

end DegreeCardinality
end G
end PadicSections
