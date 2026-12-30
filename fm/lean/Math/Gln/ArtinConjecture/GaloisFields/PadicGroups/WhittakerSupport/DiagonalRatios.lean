import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.SuperdiagonalCharacter
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TorusConjugationUnipotent
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem conjSuperdiagonalSum_single (t : Fin n → x.Kˣ) (c : x.K) (j0 l0 : Fin n) (y : x.K) :
    sdS t c (Matrix.single j0 l0 y) =
      if j0.val + 1 = l0.val then (t j0 : x.K) * (c * y) * ((t l0 : x.K))⁻¹ else 0 := by
  unfold sdS
  rw [Finset.sum_eq_single j0, Finset.sum_eq_single l0]
  · simp
  · intro j _ hj; simp [Matrix.single_apply, hj.symm, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Matrix.single_apply]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; exact hi h2.1.symm) | simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem map_single_O (j0 l0 : Fin n) (y : OO x) :
    (Matrix.single j0 l0 y : IntegralLocalMatrix x n).map (fun y => (y : x.K)) = Matrix.single j0 l0 (y : x.K) := by
  ext i j; simp [Matrix.single_apply]; split_ifs <;> simp

theorem trace_single {k : Type} [Field k] (B : Matrix (Fin n) (Fin n) k) (j0 l0 : Fin n) (c : k) :
    trace (B * Matrix.single j0 l0 c) = B l0 j0 * c := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem map_single_res (j0 l0 : Fin n) (y : OO x) :
    (Matrix.single j0 l0 y : IntegralLocalMatrix x n).map (IsLocalRing.residue (OO x)) =
      Matrix.single j0 l0 (IsLocalRing.residue (OO x) y) := by
  ext i j; simp [Matrix.single_apply]; split_ifs <;> simp

theorem circ_one {ψ : AddChar x.K Circle} {a : x.K} (h : (ψ a : ℂ) = 1) : ψ a = 1 := by
  ext; simpa using h

theorem bounds {e : ℕ} (he : 2 ≤ e) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (hψ₀ : ψ₀ ≠ 1)
    (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (hβ : Irreducible β.charpoly) (ψ : AddChar x.K Circle)
    (hψ1 : ∀ a : x.K, ‖a‖ ≤ 1 → ψ a = 1) (a1 : x.K) (ha1 : ‖a1‖ ≤ x.q) (ha1' : ψ a1 ≠ 1) (t : Fin n → x.Kˣ)
    (H : ∃ β' : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x), β'.charpoly = β.charpoly ∧ ∀ X : IntegralLocalMatrix x n,
      (∀ i j, j ≤ i → X i j = 0) →
      (ψ (sdS t ((ϖ : x.K) ^ (e - 1)) (X.map (fun y => (y : x.K)))) : ℂ)
        = ψ₀ (trace (β' * X.map (IsLocalRing.residue _)))) :
    ∀ (i : Fin n) (hi : i.val + 1 < n), ‖((t i : x.K) / (t ⟨i.val + 1, hi⟩ : x.K))‖ = (x.q : ℝ) ^ e := by
  obtain ⟨β', hcp, hK⟩ := H
  intro i hi
  set i1 : Fin n := ⟨i.val + 1, hi⟩
  have hii1 : i < i1 := by rw [Fin.lt_def]; show i.val < i.val + 1; omega
  set r : x.K := (t i : x.K) / (t i1 : x.K)
  have hq := one_lt_q (x := x)
  have hqpos := q_pos (x := x)
  have hϖn := norm_unif' hϖ
  have hϖ0 : (ϖ : x.K) ≠ 0 := ϖ.ne_zero
  have hsingle : ∀ (j0 l0 : Fin n) (y : OO x), j0 < l0 →
      (ψ (if j0.val + 1 = l0.val then (t j0 : x.K) * ((ϖ : x.K) ^ (e - 1) * (y : x.K)) * ((t l0 : x.K))⁻¹
        else 0) : ℂ) = ψ₀ (β' l0 j0 * IsLocalRing.residue (OO x) y) := by
    intro j0 l0 y hjl
    have := hK (Matrix.single j0 l0 y) (fun a b hab => by
      simp only [Matrix.single_apply]
      split_ifs with hh
      · exfalso; obtain ⟨rfl, rfl⟩ := hh; exact absurd hab (not_le.2 hjl)
      · rfl)
    rw [map_single_O, conjSuperdiagonalSum_single, map_single_res, trace_single] at this
    exact this
  have hr0 : r ≠ 0 := div_ne_zero (t i).ne_zero (t i1).ne_zero
  have hub : ‖r‖ ≤ (x.q : ℝ) ^ e := by
    by_contra hgt
    have hge : (x.q : ℝ) ^ (e + 1) ≤ ‖r‖ := by
      have h1 := SymplecticTransfer.norm_lt_zpow_iff (v := x.v) r (e : ℤ)
      have h2 : ¬ ‖r‖ < SymplecticTransfer.qv x.v ^ ((e : ℤ) + 1) := fun h => hgt (by
        have := h1.1 h; rw [zpow_natCast] at this; exact this)
      push Not at h2
      rw [show ((e : ℤ) + 1) = ((e + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at h2
      exact h2
    set c : x.K := a1 * (t i1 : x.K) * ((t i : x.K))⁻¹ * (((ϖ : x.K) ^ e))⁻¹
    have hc : ‖c‖ ≤ 1 := by
      have hrn : ‖r‖ = ‖(t i : x.K)‖ / ‖(t i1 : x.K)‖ := norm_div _ _
      have hti : (0 : ℝ) < ‖(t i : x.K)‖ := norm_pos_iff.2 (t i).ne_zero
      have hti1 : (0 : ℝ) < ‖(t i1 : x.K)‖ := norm_pos_iff.2 (t i1).ne_zero
      have hce : ‖c‖ = ‖a1‖ * (x.q : ℝ) ^ e / ‖r‖ := by
        simp only [c, norm_mul, norm_inv, norm_pow, hϖn, inv_pow, inv_inv, hrn]
        field_simp
      rw [hce, div_le_one (lt_of_lt_of_le (by positivity) hge)]
      calc ‖a1‖ * (x.q : ℝ) ^ e ≤ (x.q : ℝ) * (x.q : ℝ) ^ e :=
            mul_le_mul_of_nonneg_right ha1 (by positivity)
        _ = (x.q : ℝ) ^ (e + 1) := by ring
        _ ≤ ‖r‖ := hge
    have hcO : c ∈ OO x := (SymplecticTransfer.mem_int_iff _).2 hc
    have := hsingle i i1 (ϖO hϖ * ⟨c, hcO⟩) hii1
    have hres : IsLocalRing.residue (OO x) (ϖO hϖ * ⟨c, hcO⟩) = 0 := by
      rw [RingHom.map_mul, residue_ϖO hϖ, zero_mul]
    rw [if_pos rfl, hres, mul_zero, AddChar.map_zero_eq_one] at this
    apply ha1'
    have e1 : (t i : x.K) * ((ϖ : x.K) ^ (e - 1) * (((ϖO hϖ * ⟨c, hcO⟩ : OO x)) : x.K)) * ((t i1 : x.K))⁻¹ = a1 := by
      have hti : (t i : x.K) ≠ 0 := (t i).ne_zero
      have hti1 : (t i1 : x.K) ≠ 0 := (t i1).ne_zero
      have hpe : (ϖ : x.K) ^ (e - 1) * (ϖ : x.K) = (ϖ : x.K) ^ e := by
        rw [← pow_succ]; congr 1; omega
      simp only [c, ϖO, MulMemClass.coe_mul]
      rw [← hpe]
      field_simp
    rw [← e1]; exact circ_one this
  have hlb : ¬ ‖r‖ ≤ (x.q : ℝ) ^ (e - 1) := by
    intro hle
    apply not_irr_of_block β' i hi _ (hcp ▸ hβ)
    intro j0 l0 hj0 hl0
    by_contra hb
    apply hψ₀
    have hall : ∀ y : OO x, ψ₀ (β' l0 j0 * IsLocalRing.residue (OO x) y) = 1 := by
      intro y
      rw [← hsingle j0 l0 y (lt_of_le_of_lt hj0 hl0)]
      split_ifs with hjl
      · have hj : j0 = i := by
          apply le_antisymm hj0
          rw [Fin.le_def]; rw [Fin.lt_def] at hl0; omega
        have hl : l0 = i1 := by
          rw [Fin.ext_iff]; show l0.val = i.val + 1; rw [← hj]; omega
        subst hj; subst hl
        have hn : ‖(t j0 : x.K) * ((ϖ : x.K) ^ (e - 1) * (y : x.K)) * ((t i1 : x.K))⁻¹‖ ≤ 1 := by
          have e1 : ‖(t j0 : x.K) * ((ϖ : x.K) ^ (e - 1) * (y : x.K)) * ((t i1 : x.K))⁻¹‖ =
              ‖r‖ * (‖(ϖ : x.K)‖ ^ (e - 1) * ‖(y : x.K)‖) := by
            simp only [r, norm_mul, norm_inv, norm_div, norm_pow]; ring
          rw [e1, hϖn]
          have hy := norm_O y
          calc ‖r‖ * (((x.q : ℝ))⁻¹ ^ (e - 1) * ‖(y : x.K)‖) ≤ (x.q : ℝ) ^ (e - 1) * (((x.q : ℝ))⁻¹ ^ (e - 1) * 1) := by
                gcongr
            _ = 1 := by rw [mul_one, inv_pow, mul_inv_cancel₀ (by positivity)]
        rw [hψ1 _ hn]; simp
      · rw [AddChar.map_zero_eq_one]; simp
    ext z
    obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective ((β' l0 j0)⁻¹ * z)
    have := hall y
    rw [hy, ← mul_assoc, mul_inv_cancel₀ hb, one_mul] at this
    rw [AddChar.one_apply]; exact this
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow hr0
  have hqv : SymplecticTransfer.qv x.v = (x.q : ℝ) := rfl
  change ‖r‖ = _
  rw [hk, hqv] at hub hlb ⊢
  rw [← zpow_natCast] at hub hlb ⊢
  have h1 := (zpow_le_zpow_iff_right₀ hq).1 hub
  have h2 : ¬ k ≤ ((e - 1 : ℕ) : ℤ) := fun h => hlb ((zpow_le_zpow_iff_right₀ hq).2 h)
  have : k = e := by omega
  rw [this]

end ArtinGaloisProofs.TorusConjugationUnipotent
