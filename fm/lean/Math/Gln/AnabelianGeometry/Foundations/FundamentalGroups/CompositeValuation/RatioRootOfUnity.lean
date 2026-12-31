import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.TameCharacter
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.ConstantResidues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.ResidueCharacteristic

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Polynomial

theorem eq_one_of_pow_eq_one_of_linearOrdered {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {g : Γ} {m : ℕ} (hm : m ≠ 0)
    (h : g ^ m = 1) : g = 1 := by
  rcases lt_trichotomy g 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 hm))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hm))

theorem exists_const_mem_valuation_sub_lt_one {k1 : Type} [Field k1] [IsAlgClosed k1] {l n : ℕ} (a : Fin n → Option k1)
    (O : ValuationSubring k1) (x : Option (IsLocalRing.ResidueField O))
    (w : ValuationSubring (MarkedLineTower l a))
    (hw : ∀ h : RatFunc k1, algebraMap _ (MarkedLineTower l a) h ∈ w ↔ h ∈ gaussCompositeValuationSet O x) :
    ∀ z ∈ w, ∃ c : k1, cM l a c ∈ w ∧ w.valuation (z - cM l a c) < 1 := by
  intro z hz
  obtain ⟨o, ho, h⟩ := exists_const_valuation_sub_lt_one a O x w hw z hz
  exact ⟨o, (hw _).2 (algebraMap_mem_gaussCompositeValuationSet O x ⟨o, ho⟩), h⟩

theorem residueCocycle_eq_residue_root_of_unity {k1 : Type} [Field k1] [IsAlgClosed k1] {l n : ℕ} (a : Fin n → Option k1)
    (O : ValuationSubring k1) (x : Option (IsLocalRing.ResidueField O))
    (w : ValuationSubring (MarkedLineTower l a))
    (hw : ∀ h : RatFunc k1, algebraMap _ (MarkedLineTower l a) h ∈ w ↔ h ∈ gaussCompositeValuationSet O x)
    (p : ℕ) [hp : Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    (σ : MarkedLineGaloisGroup l a) (hσ : keepsValuationRing w σ) (b : MarkedLineTower l a) (hb : b ≠ 0) :
    ∃ η : k1, η ∈ O ∧ (∃ m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧ η ^ m = 1) ∧
      residueCocycle w σ b = residueOrZero w (cM l a η) := by
  classical
  have hR := exists_const_mem_valuation_sub_lt_one a O x w hw
  have hy := mem_of_valuation_eq_one w (valuation_apply_div_self_eq_one w σ hσ b hb)
  obtain ⟨o, hoO, ho⟩ := exists_const_valuation_sub_lt_one a O x w hw _ hy
  have hco : cM l a o ∈ w := (hw _).2 (algebraMap_mem_gaussCompositeValuationSet O x ⟨o, hoO⟩)
  have hX : residueCocycle w σ b = residueOrZero w (cM l a o) := (residueOrZero_eq_iff w hy hco).2 ho
  obtain ⟨N, hN1, hNb⟩ := exists_pow_apply_eq_self₃ σ b
  have hXN : residueCocycle w σ b ^ N = 1 := by
    rw [← residueCocycle_pow w hR hσ hb N]
    unfold residueCocycle; rw [hNb, div_self hb, residueOrZero_one₂]
  obtain ⟨s, m, hpm, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : N ≠ 0) p hp.out.ne_one
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hNm; omega
    · exact h
  have := charP_residueField_composite a O x w hw p
  have hXm : residueCocycle w σ b ^ m = 1 := by
    have h1 : (residueCocycle w σ b ^ m - 1) ^ (p ^ s) = 0 := by
      rw [sub_pow_char_pow, one_pow, ← pow_mul, mul_comm, ← hNm, hXN, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.1 h1)
  set q : k1[X] := X ^ m - 1
  have hqm : q.Monic := monic_X_pow_sub_C 1 (by omega)
  have hsplit := (IsAlgClosed.splits q).eq_prod_roots_of_monic hqm
  have hroot : ∀ η ∈ q.roots, η ^ m = 1 := by
    intro η hη
    have := (mem_roots hqm.ne_zero).1 hη
    simpa [q, sub_eq_zero] using this
  set κ : k1 →+* MarkedLineTower l a := (algebraMap (RatFunc k1) (MarkedLineTower l a)).comp (algebraMap k1 (RatFunc k1))
  have hκ : ∀ c, κ c = cM l a c := fun c => rfl
  have hprod : κ o ^ m - 1 = (q.roots.map (fun η => κ o - κ η)).prod := by
    have h1 := congrArg (fun P => (P.map κ).eval (κ o)) hsplit
    simp only [q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      eval_sub, eval_pow, eval_X, eval_one] at h1
    rw [h1, Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro η _
    simp
  have hηw : ∀ η ∈ q.roots, w.valuation (κ η) = 1 := by
    intro η hη
    refine eq_one_of_pow_eq_one_of_linearOrdered (by omega : m ≠ 0) ?_
    rw [← map_pow, ← map_pow, hroot η hη, map_one, map_one]
  by_contra hcon
  push Not at hcon
  have hall : ∀ η ∈ q.roots, w.valuation (κ o - κ η) = 1 := by
    intro η hη
    have hmem : κ o - κ η ∈ w := sub_mem hco (mem_of_valuation_eq_one w (hηw η hη))
    have hle := (ValuationSubring.valuation_le_one_iff w _).2 hmem
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have hηO : η ∈ O := by
      rw [← ValuationSubring.valuation_le_one_iff]
      refine le_of_eq (eq_one_of_pow_eq_one_of_linearOrdered (by omega : m ≠ 0) ?_)
      rw [← map_pow, hroot η hη, map_one]
    refine hcon η hηO ⟨m, hm1, ?_, hroot η hη⟩ ?_
    · intro hd; exact hpm hd
    · rw [hX]
      exact (residueOrZero_eq_iff w hco (mem_of_valuation_eq_one w (hηw η hη))).2 hlt
  have hv1 : w.valuation (κ o ^ m - 1) = 1 := by
    rw [hprod, map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro g hg
    obtain ⟨η, hη, rfl⟩ := Multiset.mem_map.1 hg
    exact hall η hη
  have hv2 : w.valuation (κ o ^ m - 1) < 1 := by
    change w.valuation (cM l a o ^ m - 1) < 1
    rw [← residueOrZero_eq_iff w (pow_mem hco m) (one_mem w), residueOrZero_pow w hco, residueOrZero_one₂,
      ← hX, hXm]
  exact absurd hv1 (ne_of_lt hv2)

end HR
end G
end PadicSections
