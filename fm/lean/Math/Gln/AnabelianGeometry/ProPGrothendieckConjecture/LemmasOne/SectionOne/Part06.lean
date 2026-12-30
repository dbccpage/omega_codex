import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.LiftExistence
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.LowCoefficientBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.ClosedSubring
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientMap

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open PadicSections.G.LocalCurveModels PadicSections.G.LtL_L1_A PadicSections.G.LtL_L1_B PadicSections.G.LtL_L1_C Filter
section
variable {K : Type} [CommRing K]
theorem legendre_translate_two_torsion (lam α β s p q : K) (hα : α * (α - 1) * (α - lam) = 0) (hβ : β = 3 * α ^ 2 - 2 * (1 + lam) * α + lam) (hs : (p - α) * s = 1)
    (hc : q ^ 2 = p * (p - 1) * (p - lam)) : (-(β * q * s ^ 2)) ^ 2 = (α + β * s) * (α + β * s - 1) * (α + β * s - lam) := by
  linear_combination (β ^ 2 * s ^ 4) * hc + (β ^ 3 * s ^ 3 + (3 * α - 1 - lam) * β ^ 2 * s ^ 2 * ((p - α) * s + 1) +
    β ^ 2 * s * ((p - α) ^ 2 * s ^ 2 + (p - α) * s + 1)) * hs + (β ^ 2 * s ^ 4 - 1) * hα + (β * s - β ^ 2 * s ^ 4 * (p - α)) * hβ
variable (d : K →+ K) (hL : ∀ x y, d (x * y) = x * d y + y * d x)
include hL
theorem derivation_one_eq_zero : d 1 = 0 := by
  have := hL 1 1
  rw [mul_one, one_mul] at this
  linear_combination -this
theorem legendre_regular_form_at_point (lam iD i2 p q u v : K) (hl : d lam = 0) (hD : lam ^ 2 * (lam - 1) ^ 2 * iD = 1) (h2 : 2 * i2 = 1) (hc : q ^ 2 = p * (p - 1) * (p - lam))
    (bez : u * (p * (p - 1) * (p - lam)) + v * (3 * p ^ 2 - 2 * (1 + lam) * p + lam) = lam ^ 2 * (lam - 1) ^ 2) :
    d p = 2 * q * (iD * (u * q * i2 * d p + v * d q)) ∧ d q = (3 * p ^ 2 - 2 * (1 + lam) * p + lam) * (iD * (u * q * i2 * d p + v * d q)) := by
  have h1 := derivation_one_eq_zero d hL
  have e := congrArg d hc
  simp only [pow_two, hL, map_sub, h1, hl] at e
  have hd : 2 * q * d q = (3 * p ^ 2 - 2 * (1 + lam) * p + lam) * d p := by linear_combination e
  constructor
  · linear_combination (-(iD * u * q ^ 2 * d p)) * h2 + (-(iD * v)) * hd + (-(iD * u * d p)) * hc + (-(iD * d p)) * bez + (-d p) * hD
  · linear_combination (iD * u * q * i2) * hd + (-(iD * u * q ^ 2 * d q)) * h2 + (-(iD * u * d q)) * hc + (-(iD * d q)) * bez + (-d q) * hD
theorem derivation_add_mul_inverse_eq (α β s p q ω : K) (hdα : d α = 0) (hdβ : d β = 0) (hs : (p - α) * s = 1) (hp : d p = 2 * q * ω) :
    d (α + β * s) = 2 * (-(β * q * s ^ 2)) * ω := by
  have h1 := derivation_one_eq_zero d hL
  have e := congrArg d hs
  simp only [hL, map_sub, hdα, h1] at e
  rw [map_add, hL, hdα, hdβ]
  linear_combination (β * s) * e - (β * d s) * hs - (β * s ^ 2) * hp
theorem derivation_neg_mul_sub_eq_on_legendre_curve (lam α β s p q ω : K) (hα : α * (α - 1) * (α - lam) = 0) (hβ : β = 3 * α ^ 2 - 2 * (1 + lam) * α + lam) (hdα : d α = 0) (hs : (p - α) * s = 1)
    (hc : q ^ 2 = p * (p - 1) * (p - lam)) (hp : d p = 2 * q * ω) (hq : d q = (3 * p ^ 2 - 2 * (1 + lam) * p + lam) * ω) :
    d (-(q * s)) - (α + β * s) * ω = -(p * ω) := by
  have h1 := derivation_one_eq_zero d hL
  have e := congrArg d hs
  simp only [hL, map_sub, hdα, h1] at e
  rw [map_neg, hL]
  linear_combination (q * d s + ω * (2 * (3 * α ^ 2 - 2 * (1 + lam) * α + lam) * s + 2 * (3 * α - 1 - lam) * (p - α) * s + (p - α) * (2 * (p - α) * s - 1))) * hs -
    (q * s) * e + (q * s ^ 2) * hp - s * hq + (2 * s ^ 2 * ω) * hc + (2 * s ^ 2 * ω) * hα - (s * ω) * hβ
end
section
variable {K : Type} [NormedCommRing K]
theorem norm_mul_le_of_le_of_le_one {z w : K} {ε : ℝ} (hz : ‖z‖ ≤ ε) (hw : ‖w‖ ≤ 1) : ‖z * w‖ ≤ ε :=
  (norm_mul_le z w).trans ((mul_le_of_le_one_right (norm_nonneg z) hw).trans hz)
theorem norm_mul_le_of_le_one_of_le {z w : K} {ε : ℝ} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ ε) : ‖w * z‖ ≤ ε := mul_comm z w ▸ norm_mul_le_of_le_of_le_one hz hw
theorem ultrametric_norm_add_le_of_le₂ (hU : IsUltrametricDist K) {z w : K} {ε : ℝ} (hz : ‖z‖ ≤ ε) (hw : ‖w‖ ≤ ε) : ‖z + w‖ ≤ ε :=
  (IsUltrametricDist.norm_add_le_max z w).trans (max_le hz hw)
theorem norm_legendre_equation_le_of_close (hU : IsUltrametricDist K) (h1 : ‖(1 : K)‖ ≤ 1) (lam a b a' b' : K) (ε : ℝ) (hl : ‖lam‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (ha' : ‖a'‖ ≤ 1)
    (hb' : ‖b'‖ ≤ 1) (da : ‖a' - a‖ ≤ ε) (db : ‖b' - b‖ ≤ ε) (h : b ^ 2 = a * (a - 1) * (a - lam)) : ‖b' ^ 2 - a' * (a' - 1) * (a' - lam)‖ ≤ ε := by
  let Bl := ClosedUnitBallSubring₅ hU h1
  have hl : lam ∈ Bl := hl
  have ha : a ∈ Bl := ha
  have hb : b ∈ Bl := hb
  have ha' : a' ∈ Bl := ha'
  have hb' : b' ∈ Bl := hb'
  have w1 : b' + b ∈ Bl := Bl.add_mem hb' hb
  have w2 : -(a' ^ 2 + a' * a + a ^ 2 - (1 + lam) * (a' + a) + lam) ∈ Bl := Bl.neg_mem (Bl.add_mem (Bl.sub_mem (Bl.add_mem (Bl.add_mem (Bl.pow_mem ha' 2) (Bl.mul_mem ha' ha))
    (Bl.pow_mem ha 2)) (Bl.mul_mem (Bl.add_mem Bl.one_mem hl) (Bl.add_mem ha' ha))) hl)
  have e : b' ^ 2 - a' * (a' - 1) * (a' - lam) = (b' - b) * (b' + b) + (a' - a) * -(a' ^ 2 + a' * a + a ^ 2 - (1 + lam) * (a' + a) + lam) := by
    linear_combination h
  rw [e]
  exact ultrametric_norm_add_le_of_le₂ hU (norm_mul_le_of_le_of_le_one db w1) (norm_mul_le_of_le_of_le_one da w2)
end
section
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K]
theorem exists_inverse_series_without_polar_part (L : Lr r S K) (T : Subring S) (Q : LaurentCoefficientFamily r S) (hneg : ∀ j n, n < 0 → Q j n = 0) (hQ1 : ∀ j n, ‖Q j n‖ ≤ 1)
    (hQT : ∀ j n, Q j n ∈ T) (hu : ∀ j, ∃ v ∈ T, Q j 0 * v = 1 ∧ ‖v‖ ≤ 1) :
    ∃ y : K, L.of Q * y = 1 ∧ ‖y‖ ≤ 1 ∧ (∀ j n, L.co y j n ∈ T) ∧ ∀ j n, n < 0 → L.co y j n = 0 := by
  have hU : IsUltrametricDist S := L.ul.1
  choose v hvT hv1 hvn using hu
  let φ : Fin (r + 1) → PowerSeries T := fun j => PowerSeries.mk fun n => ⟨Q j n, hQT j n⟩
  let u : Fin (r + 1) → Tˣ := fun j => ⟨⟨Q j 0, hQT j 0⟩, ⟨v j, hvT j⟩, Subtype.ext (by simpa using hv1 j),
    Subtype.ext (by simpa [mul_comm] using hv1 j)⟩
  have hcφ : ∀ j, PowerSeries.constantCoeff (φ j) = ((u j : Tˣ) : T) := fun j => by
    simp [φ, u]
  let V : LaurentCoefficientFamily r S := fun j n => if 0 ≤ n then ((PowerSeries.coeff n.toNat (PowerSeries.invOfUnit (φ j) (u j)) : T) : S) else 0
  have hV1 : ∀ j n, ‖V j n‖ ≤ 1 := by
    intro j n
    simp only [V]
    split_ifs
    · exact norm_coeff_invOfUnit_le_one T hU (φ j) (u j) (fun m => by simpa [φ] using hQ1 j m) (by simpa [u] using hvn j) _
    · simp
  have hcoQ : L.co (L.of Q) = Q := boundedLaurentRing_coeff_of L Q ⟨1, hQ1⟩ fun j => tendsto_atBot_zero_of_neg_eq_zero _ (hneg j)
  have hcoV : L.co (L.of V) = V := boundedLaurentRing_coeff_of L V ⟨1, hV1⟩ fun j => tendsto_atBot_zero_of_neg_eq_zero _ fun n hn => by simp [V, not_le.mpr hn]
  refine ⟨L.of V, ?_, (L.nr _ 1 zero_le_one).mpr fun j i => by rw [hcoV]; exact hV1 j i, fun j n => by
    rw [hcoV]; simp only [V]; split_ifs
    · exact Subtype.property _
    · exact T.zero_mem, fun j n hn => by rw [hcoV]; simp [V, not_le.mpr hn]⟩
  apply boundedLaurentRing_ext L
  funext j n
  rw [boundedLaurentRing_coeff_one]
  have hs := L.mu (L.of Q) (L.of V) j n
  rw [hcoQ, hcoV] at hs
  refine hs.unique ?_
  by_cases hn : n < 0
  · rw [if_neg (by omega)]
    have : (fun i => Q j i * V j (n - i)) = fun _ => 0 := by
      funext i
      by_cases hi : i < 0
      · rw [hneg j i hi, zero_mul]
      · have h' : ¬ (0 ≤ n - i) := by omega
        simp only [V, if_neg h', mul_zero]
    rw [this]; exact hasSum_zero
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    have hsum : HasSum (fun i => Q j i * V j ((N : ℤ) - i))
        (∑ i ∈ (Finset.range (N + 1)).map Nat.castEmbedding, Q j i * V j ((N : ℤ) - i)) := hasSum_sum_of_ne_finset_zero (by
        intro i hi
        simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, not_exists, not_and] at hi
        by_cases h0 : i < 0
        · simp [hneg j i h0]
        · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h0)
          have : N < k := by by_contra hk; exact hi k (by omega) rfl
          have h' : ¬ (0 ≤ (N : ℤ) - k) := by omega
          simp only [V, if_neg h', mul_zero])
    convert hsum using 1
    rw [Finset.sum_map]
    have key := congrArg (fun p => ((PowerSeries.coeff N p : T) : S)) (PowerSeries.mul_invOfUnit (φ j) (u j) (hcφ j))
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at key
    have key' : (∑ x ∈ Finset.range N.succ, ((PowerSeries.coeff x (φ j) : T) : S) *
        ((PowerSeries.coeff (N - x) (PowerSeries.invOfUnit (φ j) (u j)) : T) : S)) = if N = 0 then 1 else 0 := by
      have k2 := key
      push_cast at k2
      rw [k2]; split_ifs <;> simp
    simp only [Nat.cast_eq_zero]
    rw [← key']
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.castEmbedding_apply]
    have hk' : k ≤ N := by simp at hk; omega
    have e : ((N : ℤ) - (k : ℤ)) = ((N - k : ℕ) : ℤ) := by push_cast [Nat.cast_sub hk']; ring
    simp [V, φ, e]
theorem co_zero_mul_of_polar_part_eq_zero (L : Lr r S K) {x y : K} (hx : po (L.co x) = 0) (hy : po (L.co y) = 0) (j : Fin (r + 1)) : L.co (x * y) j 0 = L.co x j 0 * L.co y j 0 := by
  simpa using coeff_mul_eq_sum_antidiagonal_of_polar_eq_zero L hx hy j 0
end
end ProPGrothendieck.ProPGrothendieckLemmas
