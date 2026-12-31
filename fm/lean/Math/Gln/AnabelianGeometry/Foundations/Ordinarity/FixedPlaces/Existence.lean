import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.FixedPlaces.SinglePoleFunction
import Gln.AnabelianGeometry.Foundations.Ordinarity.FixedPlaces.FixedZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero

universe u

namespace PadicSections
namespace O

open PadicSections.B PadicSections.V Polynomial

theorem exists_finset_card_eq_pow_fixed (q : ℕ) (k : Type u) [Field k] [IsAlgClosed k] [CharP k q] (hq : q.Prime)
    {m : ℕ} (hm : 0 < m) :
    ∃ R : Finset k, R.card = q ^ m ∧ ∀ y ∈ R, y ^ (q ^ m) = y := by
  classical
  have h1 : 1 < q ^ m := Nat.one_lt_pow hm.ne' hq.one_lt
  have hsep := galois_poly_separable (K := k) q (q ^ m) (dvd_pow_self q hm.ne')
  have hdeg := FiniteField.X_pow_card_sub_X_natDegree_eq k h1
  have hne : (X ^ (q ^ m) - X : k[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; omega
  refine ⟨(X ^ (q ^ m) - X : k[X]).roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      hdeg]
  · intro y hy
    rw [Multiset.mem_toFinset, mem_roots hne] at hy
    simpa [sub_eq_zero] using hy

theorem TExPts_of (iB : CurveBasicProperties.{u}) (iRR : RiemannRochAlgClosed.{u}) (iL : LangSemilinearFixedVectorsSpan.{u}) :
    CoprimePeriodPlacesExist.{u} := by
  classical
  intro q k F _ _ _ _ _ hq hk hF pi s hs hpi hgen P0 hP0 g hg hgq Z hZ
  obtain ⟨⟨g', hg'⟩, hu, hdiv, -, -, hdeg1, -⟩ := iB k F hF
  have hgg : g = g' := isGenus_unique₁₄ hg hg'
  have hdp := principalDegreeZeroOfBaseFacts_holds iB iRR k F hF
  obtain ⟨w, hpw, hw1, hw0⟩ := exists_fixed_function_pole_order_odd iB iRR iL q k F hq hF pi s hs hpi P0 hP0 g hg
  have e : (2 * g + 1 - 1 : ℤ) = 2 * g := by ring
  rw [← e] at hw0
  have hn : (1 : ℤ) ≤ 2 * g + 1 := by omega
  have hodd : Odd (2 * g + 1) := ⟨g, rfl⟩
  set Zs := hZ.toFinset with hZs
  obtain ⟨l, hl1, hlp⟩ := Nat.exists_infinite_primes (2 * q + Zs.card + 1)
  have hl : Nat.Coprime l (2 * q) := (Nat.Prime.coprime_iff_not_dvd hlp).2 fun h =>
    absurd (Nat.le_of_dvd (by have := hq.two_le; omega) h) (by omega)
  obtain ⟨R, hRc, hR⟩ := exists_finset_card_eq_pow_fixed q k hq (Nat.mul_pos hs hlp.pos)
  have hex : ∀ y ∈ R, ∃ V : HPlace k F, V.1.valuation (w - algebraMap k F y) < 1 ∧
      ∃ b : ℕ, 0 < b ∧ Nat.Coprime b (2 * q) ∧ (HPlace.push pi)^[b] V = V := by
    intro y hy
    have hy' : y ^ ((q ^ s) ^ l) = y := by rw [← pow_mul]; exact hR y hy
    exact exists_zero_fixed_by_coprime_iterate hu hdiv hdp hdeg1 hn hodd hw1 hw0 hq hgq pi (q ^ s) hpi hpw hl hy'
  have : Nonempty (HPlace k F) := ⟨P0⟩
  choose! f hf using hex
  by_cases h : ∃ y ∈ R, f y ∉ Z
  · obtain ⟨y, hy, hyZ⟩ := h
    exact ⟨f y, hyZ, (hf y hy).2⟩
  · exfalso
    push Not at h
    have hle : R.card ≤ Zs.card := Finset.card_le_card_of_injOn f
      (fun y hy => by rw [Finset.mem_coe, hZs, Set.Finite.mem_toFinset]; exact h y hy)
      (fun y hy y' hy' hyy => const_eq_of_valuation_sub_lt_one₁₀ (f y) w (hf y hy).1 (hyy ▸ (hf y' hy').1))
    have h2 : 1 < q := hq.one_lt
    have h3 : l < q ^ (s * l) := by
      calc l < 2 ^ l := Nat.lt_two_pow_self
        _ ≤ q ^ l := Nat.pow_le_pow_left hq.two_le l
        _ ≤ q ^ (s * l) := Nat.pow_le_pow_right hq.pos (Nat.le_mul_of_pos_left l hs)
    omega

end O
end PadicSections
