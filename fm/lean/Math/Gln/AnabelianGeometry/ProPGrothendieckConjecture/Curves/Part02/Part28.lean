import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.CurveTowers.R
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)}

theorem x1_mv (hT : ∀ a, PadicElementCondition a → a ∈ K) (σ : Qb p ≃ₐ[K] Qb p) {D c : Qb p} {r : ℝ} (v : HasValuationEq D r) (f : σ D = D) (h : ValuationAtLeast₂ c r) : ‖σ c - c‖ < (p : ℝ) ^ (-r) := by
  have D0 := ne_zero_of_hasValuationEq v
  have n : 0 < ‖D‖ := norm_pos_iff.2 D0
  have l := norm_galois_sub_lt_one_of_Te_mem hT σ (y := c / D) (by rw [norm_div, div_le_one n, v]; exact h)
  rwa [map_div₀, f, ← sub_div, norm_div, div_lt_one n, v] at l

theorem x1_two {R : Set (Qb p)} {b : ℕ} (hb : b ≠ 0) (c : R.ncard = p ^ b) (w : Qb p) : ∃ w' ∈ R, w' ≠ w :=
  Set.exists_ne_of_one_lt_ncard (c ▸ Nat.one_lt_pow hb (Fact.out : p.Prime).one_lt) w

theorem x1_eq {R : Set (Qb p)} {r : ℝ} (h : ∀ w ∈ R, ∀ w' ∈ R, w' ≠ w → HasValuationEq (w' - w) r) {z z' : Qb p} (m : z ∈ R) (m' : z' ∈ R) :
    ValuationAtLeast₂ (z' - z) r ∧ (‖z' - z‖ < (p : ℝ) ^ (-r) → z' = z) := by
  by_cases e : z' = z
  · exact ⟨by simp only [e, ValuationAtLeast₂, sub_self, norm_zero]; positivity, fun _ => e⟩
  · exact ⟨(h z m z' m' e).le, fun l => (l.ne (h z m z' m' e)).elim⟩

theorem x1_le (r1 : R.R1) (r2 : R.R2) {E ϖ Z b n d β S Ψ R S₁ Ψ₁ R₁} (ba : Ba K E ϖ) (zp : GaloisSubgroupCondition K Z) (mo : IsModelPolynomialWithSmallRoots K E b n d β S Ψ R) (m1 : IsModelPolynomialWithSmallRoots K E b n d β S₁ Ψ₁ R₁)
    {w z : Qb p} (hw : w ∈ R) (hz : z ∈ R₁) (h : ∀ σ ∈ Z, σ w = w → σ z = z) : K⟮z⟯ ≤ K⟮w⟯ := by
  have := r2_gal (K := K)
  obtain ⟨c, v, -⟩ := r1 p K E ϖ Z b n d β S Ψ R ba zp mo
  obtain ⟨-, v1, -⟩ := r1 p K E ϖ Z b n d β S₁ Ψ₁ R₁ ba zp m1
  obtain ⟨-, -, -, -, τ, tZ, tw, ω, pr, hD⟩ := r2 p K E ϖ Z b n d β S Ψ R ba zp mo w hw
  obtain ⟨μ0, μ1, q2, -⟩ := c2_num ba mo
  rw [adjoin_simple_le_iff, ← InfiniteGalois.fixedField_fixingSubgroup K⟮w⟯, mem_fixedField_iff]
  intro σ hσ
  have sw : σ w = w := (r2_adj _ σ).1 hσ w rfl
  by_contra ne
  have e := h _ (zp.1.conj_mem τ tZ σ⁻¹) (by simp [sw, tw, AlgEquiv.symm_apply_eq])
  have e : τ (σ z) = σ z := by simpa [AlgEquiv.symm_apply_eq] using e
  have vz := (v1 z hz).2.2 _ (c2_orb m1 σ hz) ne
  have f : τ (σ z - z) = σ z - z := by rw [map_sub, e, h τ tZ tw]
  have fx : ∀ y ∈ R, τ y = y := fun y hy => by
    refine (x1_eq (fun w hw => (v w hw).2.2) hy (c2_orb mo τ hy)).2 ?_
    have := x1_mv ba.2.2.1 τ vz f (x1_eq (fun w hw => (v w hw).2.2) hw hy).1
    rwa [map_sub, tw, sub_sub_sub_cancel_right] at this
  obtain ⟨w', hw', ne'⟩ := x1_two mo.1 c w
  obtain ⟨D, mD, eD, -, A, -, vA⟩ := hD w' hw' ne'
  rw [(mem_fixingSubgroup_iff _ _).1 ((r2_adj R τ).2 fx) D mD] at eD
  have d1 : 1 < d := by
    have := mo.2.2.2.2.2.2.2.2.2.2.2.1
    have := Nat.one_lt_pow mo.1 (Fact.out : p.Prime).one_lt
    by_contra l
    have : d ^ 2 ≤ 1 := pow_le_one₀ d.zero_le (not_lt.1 l)
    omega
  have D0 : D = 0 := by
    by_contra D0
    exact pr.ne_one d1 (mul_right_cancel₀ D0 (by rw [← eD, one_mul]))
  have vw := (v w hw).2.2 w' hw' ne'
  simp only [D0, ValuationAtLeast₂, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at vA
  rw [vw, prime_rpow_neg_le_rpow_neg_iff, le_div_iff₀ (by linarith)] at vA
  linarith

theorem x1_of : R.R1 → R.R2 → X1 := by
  intro r1 r2 p _ K E ϖ Z b n d β S Ψ R ba zp mo S₁ Ψ₁ R₁ m1
  refine ⟨fun σ hσ z hz => ?_, fun w hw z hz h => (x1_le r1 r2 ba zp mo m1 hw hz fun σ s => (h σ s).1).antisymm (x1_le r1 r2 ba zp m1 mo hz hw fun σ s => (h σ s).2)⟩
  obtain ⟨c, v, -⟩ := r1 p K E ϖ Z b n d β S Ψ R ba zp mo
  obtain ⟨-, v1, -⟩ := r1 p K E ϖ Z b n d β S₁ Ψ₁ R₁ ba zp m1
  obtain ⟨w, hw, -⟩ := x1_two mo.1 c 0
  obtain ⟨w', hw', ne⟩ := x1_two mo.1 c w
  have vw := (v w hw).2.2 w' hw' ne
  have f : σ (w' - w) = w' - w := by rw [map_sub, hσ w hw, hσ w' hw']
  have q := fun k : ℕ => x1_eq (fun w hw => (v1 w hw).2.2) hz (c2_orb m1 (σ ^ k) hz)
  generalize (n / E : ℝ) / (p ^ b - 1) = r at vw q
  have r0 : 0 < (p : ℝ) ^ (-r) := Real.rpow_pos_of_pos (one_pos.trans r2_p1) _
  have it : ∀ k : ℕ, ‖(σ ^ k) z - z - k * (σ z - z)‖ < (p : ℝ) ^ (-r) := fun k => by
    induction k with
    | zero => simpa using r0
    | succ k ih =>
      convert norm_add_lt_of_lt_of_lt ih (x1_mv ba.2.2.1 σ vw f (q k).1) using 2
      rw [pow_succ', AlgEquiv.mul_apply, map_sub]; push_cast; ring
  refine (q p).2 ?_
  have l : ‖(p : Qb p) * (σ z - z)‖ < (p : ℝ) ^ (-r) := by
    rw [norm_mul, norm_prime_eq_rpow_neg_one₂]
    have a : ‖σ z - z‖ ≤ (p : ℝ) ^ (-r) := by simpa [ValuationAtLeast₂] using (q 1).1
    exact (mul_le_mul_of_nonneg_left a (by positivity)).trans_lt (mul_lt_of_lt_one_left r0 (c2_r1.2 one_pos))
  simpa using norm_add_lt_of_lt_of_lt (it p) l
end ProPGrothendieck.CurveTowers.C
