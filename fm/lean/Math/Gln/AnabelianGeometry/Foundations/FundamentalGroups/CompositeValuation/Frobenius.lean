import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.PullbackOverPoint
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.LocalRingStable
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTwist.FrobeniusPower

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B Polynomial

theorem pow_pow_mul_eq_self {k : Type} [Field k] {p e : ℕ} {c : k} (h : c ^ (p ^ e) = c) (m : ℕ) :
    c ^ (p ^ (e * m)) = c := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem exists_common_frobenius_exponent {k : Type} [Field k] (p : ℕ) (hfin : ∀ c : k, ∃ e, 1 ≤ e ∧ c ^ (p ^ e) = c)
    (s : Finset k) : ∃ E, 1 ≤ E ∧ ∀ c ∈ s, ∀ m, c ^ (p ^ (E * m)) = c := by
  classical
  choose e he1 he using hfin
  refine ⟨∏ c ∈ s, e c, Finset.one_le_prod' (fun c _ => he1 c), fun c hc m => ?_⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem e hc
  rw [hr, mul_assoc]; exact pow_pow_mul_eq_self (he c) _

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}

theorem aut_pow_fixes_coordinate_and_const (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (q : ℕ) (hT : FixesLineCoordinate l a ph)
    (hP : ∀ c, ph (cM l a c) = cM l a (c ^ q)) (m : ℕ) :
    FixesLineCoordinate l a (ph ^ m) ∧ ∀ c, (ph ^ m) (cM l a c) = cM l a (c ^ (q ^ m)) := by
  induction m with
  | zero => exact ⟨rfl, fun c => by simp⟩
  | succ m ih =>
    refine ⟨?_, fun c => ?_⟩
    · show (ph ^ (m + 1)) (tM l a) = tM l a
      rw [pow_succ', RingAut.mul_apply, ih.1]; exact hT
    · rw [pow_succ', RingAut.mul_apply, ih.2, hP, ← pow_mul, ← pow_succ]

theorem isFrobenius_of_fixes_coordinate [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hfin : ∀ c : k, ∃ e, 1 ≤ e ∧ c ^ (p ^ e) = c) (d : ℕ) (hd : 1 ≤ d)
    (ha : ∀ i, Option.map (fun x => x ^ (p ^ d)) (a i) = a i)
    (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (hT : FixesLineCoordinate l a ph) (hP : ActsAsPowOnConstants l a (p ^ d) ph) :
    twFrob (p ^ d) ph := by
  classical
  set gt : k ≃+* k := iterateFrobeniusEquiv k p d
  have hgt : ∀ c, gt c = c ^ (p ^ d) := fun c => iterateFrobeniusEquiv_apply k p d c
  have hc : ∀ c, ph (cM l a c) = cM l a (gt c) := fun c => by rw [hgt]; exact hP c
  have hfix : ∀ i, Option.map gt (a i) = a i := fun i => by
    have h1 := ha i
    cases h : a i with
    | none => rfl
    | some v =>
      rw [h] at h1
      simp only [Option.map_some, Option.some.injEq] at h1 ⊢
      rw [hgt]; exact h1
  have hT' : FixesLineCoordinate l a ph.symm := by
    unfold FixesLineCoordinate at hT ⊢; conv_lhs => rw [← hT]
    simp
  have hc' : ∀ c, ph.symm (cM l a c) = cM l a (gt.symm c) := by
    intro c; apply ph.injective; rw [hc]; simp
  have hfix' : ∀ i, Option.map gt.symm (a i) = a i := fun i => by
    conv_lhs => rw [← hfix i]
    cases a i <;> simp
  refine ⟨⟨d, hd, by rw [ringChar.eq k p]⟩, fun x => exists_aut_algebraMap_ratFunc_eq ph gt hT hc x,
    fun x => exists_aut_algebraMap_ratFunc_eq ph.symm gt.symm hT' hc' x, fun c => ?_, fun x => ?_, fun W => ?_⟩
  · show ph (cM l a c) = cM l a c ^ (p ^ d)
    rw [hP c]; simp [cM]
  ·
    obtain ⟨E, hE, hEc⟩ := exists_common_frobenius_exponent p hfin (x.num.coeffs ∪ x.denom.coeffs)
    obtain ⟨hTE, hcE⟩ := aut_pow_fixes_coordinate_and_const ph (p ^ d) hT hP E
    set gE : k ≃+* k := iterateFrobeniusEquiv k p (d * E)
    have hgE : ∀ c, (ph ^ E) (cM l a c) = cM l a (gE c) := fun c => by
      rw [hcE, ← pow_mul]
      simp [gE, iterateFrobeniusEquiv_apply, iterateFrobenius_def]
    have hfixP : ∀ P : k[X], (∀ c ∈ P.coeffs, c ∈ x.num.coeffs ∪ x.denom.coeffs) →
        P.map (gE : k →+* k) = P := by
      intro P hP'
      ext i
      rw [coeff_map]
      by_cases h0 : P.coeff i = 0
      · rw [h0, map_zero]
      · show (iterateFrobeniusEquiv k p (d * E)) (P.coeff i) = P.coeff i
        rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, mul_comm d E]
        exact hEc _ (hP' _ (coeff_mem_coeffs h0)) d
    have hper : (ph ^ E) (algebraMap _ (MarkedLineTower l a) x) = algebraMap _ (MarkedLineTower l a) x := by
      conv_lhs => rw [← RatFunc.num_div_denom x]
      rw [map_div₀, map_div₀, map_algebraMap_polynomial_markedLineTower (ph ^ E) gE hTE hgE, map_algebraMap_polynomial_markedLineTower (ph ^ E) gE hTE hgE,
        hfixP _ (fun c hc => Finset.mem_union_left _ hc), hfixP _ (fun c hc => Finset.mem_union_right _ hc),
        ← map_div₀, RatFunc.num_div_denom]
    have hper' : Function.IsPeriodicPt ph E (algebraMap _ (MarkedLineTower l a) x) := by
      unfold Function.IsPeriodicPt Function.IsFixedPt
      rw [← towerRingEquiv_pow_apply_eq_iterate]; exact hper
    apply ((Finset.range E).image (fun m => (⇑ph)^[m] (algebraMap _ (MarkedLineTower l a) x))).finite_toSet.subset
    rintro y ⟨m, rfl⟩
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨m % E, Nat.mod_lt _ (by omega), hper'.iterate_mod_apply m⟩
  · constructor
    · exact twOverSet_comap_of_fixed_point ph gt hT hc hfix W
    · intro h
      have := twOverSet_comap_of_fixed_point ph.symm gt.symm hT' hc' hfix' _ h
      have he : (W.comap ph.toRingHom).comap ph.symm.toRingHom = W := by
        ext y; simp [ValuationSubring.mem_comap]
      rwa [he] at this

end HR
end G
end PadicSections
