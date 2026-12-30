import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.CyclotomicPower
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenTwist.TwistedFrobenius
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem slope_bound_twist (C : ArtinAllFields.EF.Const p) (w : ℕ) (𝒦 : PadicCoeffField p) (V : LRep p C.N)
    (hU : ArtinAllFields.EF.EveryFieldAutomorphy.Unbroken C w 𝒦 V) (k : ℕ) :
    ∃ (f : ℕ) (A : Matrix (Fin C.N) (Fin C.N) (Qp p)), EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup f ∧
      EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup (fun g => (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (epsPow k g)⁻¹) * V g) f A ∧
      ∀ s ≤ A.charpoly.roots, 0 < s.card → s.card < C.N →
        ‖s.prod‖ ^ 2 < (p : ℝ) ^ ((f : ℤ) * ((w : ℤ) + 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin C.N => i.val < s.card), (C.h i - (k : ℤ)))) := by
  obtain ⟨-, -, f, A, hRD, hFm, hsl⟩ := hU
  have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set c : Qp p := ((p : Qp p) ^ f) ^ k with hc_def
  have hc : c ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp0)
  refine ⟨f, c • A, hRD, ArtinAllFieldsProofs.CyclotomicTwistFrobenius.frobenius_matrix_cyclotomic_twist_inv _ V f A hFm k, ?_⟩
  intro s hs hpos hlt
  rw [ArtinAllFieldsProofs.CyclotomicTwistFrobenius.roots_charpoly_smul A c hc] at hs
  set s' := s.map fun x => c⁻¹ * x with hs'
  have hss : s'.map (fun x => c * x) = s := by
    rw [hs', Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id s]
    exact Multiset.map_congr rfl fun x _ => by simp [← mul_assoc, mul_inv_cancel₀ hc]
  have hs'le : s' ≤ A.charpoly.roots := by
    have h := Multiset.map_le_map (f := fun x => c⁻¹ * x) hs
    rw [Multiset.map_map] at h
    have hid : Multiset.map ((fun x => c⁻¹ * x) ∘ fun x => c * x) A.charpoly.roots = A.charpoly.roots := by
      conv_rhs => rw [← Multiset.map_id A.charpoly.roots]
      exact Multiset.map_congr rfl fun x _ => by simp [← mul_assoc, inv_mul_cancel₀ hc]
    rwa [hid] at h
  have hcard : s'.card = s.card := Multiset.card_map _ _
  have h1 := hsl s' hs'le (hcard ▸ hpos) (hcard ▸ hlt)
  rw [hcard] at h1
  have hprod : s.prod = c ^ s.card * s'.prod := by
    rw [← hcard]
    conv_lhs => rw [← hss]
    have := Multiset.prod_map_mul (m := s') (f := fun _ => c) (g := fun x => x)
    simp only [Multiset.map_const', Multiset.prod_replicate, Multiset.map_id'] at this
    exact this
  have hnc : ‖c‖ = ((p : ℝ) ^ (f * k))⁻¹ := by
    rw [hc_def, norm_pow, norm_pow, PeriodModulesAndTowers.SenRamifiedTowerTraces.norm_p, ← pow_mul, inv_pow]
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin C.N => i.val < s.card), (C.h i - (k : ℤ)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin C.N => i.val < s.card), C.h i) - (s.card : ℤ) * k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right hlt.le, nsmul_eq_mul]
  rw [hprod, norm_mul, norm_pow, hnc, hsum]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e : (f : ℤ) * ((w : ℤ) + 2 * ((∑ i ∈ Finset.univ.filter (fun i : Fin C.N => i.val < s.card), C.h i) -
      (s.card : ℤ) * k)) = (f : ℤ) * ((w : ℤ) + 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin C.N => i.val < s.card), C.h i) -
      ((2 * (f * k) * s.card : ℕ) : ℤ) := by
    push_cast; ring
  have hq : ((((p : ℝ) ^ (f * k))⁻¹) ^ s.card) ^ 2 = ((p : ℝ) ^ (2 * (f * k) * s.card))⁻¹ := by
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul]; ring_nf
  rw [e, zpow_sub₀ hp.ne', zpow_natCast, mul_pow, hq, div_eq_mul_inv]
  have h2 := mul_lt_mul_of_pos_right h1 (inv_pos.mpr (pow_pos hp (2 * (f * k) * s.card)))
  linarith
end ArtinAllFieldsProofs.PotentialDiagonalisability
