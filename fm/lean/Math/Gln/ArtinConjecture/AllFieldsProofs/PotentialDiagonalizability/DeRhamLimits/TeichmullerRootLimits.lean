import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BdRPlusTeichmullerLimits
open PadicHodge PadicHodge.G
variable {p : ℕ} [Fact p.Prime]

def Lim (M : IntermediateField ℚ_[p] (Qp p)) (z : BdRPlus p) : Prop :=
  ∀ κ n : ℕ, ∃ a ∈ M, ∃ (r : Ainf p) (d : BdRPlus p), z - fD p a = (p : BdRPlus p) ^ n * aD p r + xiBdRPlus p ^ κ * d

variable {M : IntermediateField ℚ_[p] (Qp p)}

theorem Lim.of_mem {a : Qp p} (ha : a ∈ M) : Lim M (fD p a) :=
  fun _ _ => ⟨a, ha, 0, 0, by simp⟩

theorem Lim.add {z w : BdRPlus p} (hz : Lim M z) (hw : Lim M w) : Lim M (z + w) := by
  intro κ n
  obtain ⟨a, ha, r, d, e⟩ := hz κ n
  obtain ⟨b, hb, r', d', e'⟩ := hw κ n
  exact ⟨a + b, add_mem ha hb, r + r', d + d', by rw [map_add, map_add]; linear_combination e + e'⟩

theorem Lim.neg {z : BdRPlus p} (hz : Lim M z) : Lim M (-z) := by
  intro κ n
  obtain ⟨a, ha, r, d, e⟩ := hz κ n
  exact ⟨-a, neg_mem ha, -r, -d, by rw [map_neg, map_neg]; linear_combination -e⟩

theorem Lim.sub {z w : BdRPlus p} (hz : Lim M z) (hw : Lim M w) : Lim M (z - w) := by
  rw [sub_eq_add_neg]; exact hz.add hw.neg

theorem Lim.mul {z w : BdRPlus p} (hz : Lim M z) (hw : Lim M w) : Lim M (z * w) := by
  intro κ n
  obtain ⟨c, s, t, hc⟩ := D_bdd z κ
  obtain ⟨b, hb, r', d', e'⟩ := hw κ (n + c)
  obtain ⟨c', s', t', hc'⟩ := D_bdd (fD p b) κ
  obtain ⟨a, ha, r, d, e⟩ := hz κ (n + c')
  refine ⟨a * b, mul_mem ha hb, s * r' + s' * r,
    (p : BdRPlus p) ^ n * t * aD p r' + z * d' + (p : BdRPlus p) ^ n * t' * aD p r + fD p b * d, ?_⟩
  rw [map_mul, map_add, map_mul, map_mul]
  linear_combination z * e' + fD p b * e + (p : BdRPlus p) ^ n * aD p r' * hc + (p : BdRPlus p) ^ n * aD p r * hc'

theorem Lim.pow {z : BdRPlus p} (hz : Lim M z) (k : ℕ) : Lim M (z ^ k) := by
  induction k with
  | zero => simpa using Lim.of_mem (M := M) (one_mem M)
  | succ k ih => rw [pow_succ]; exact ih.mul hz

theorem Lim.of_approx {z : BdRPlus p} (h : ∀ κ : ℕ, ∃ q, Lim M q ∧ xiBdRPlus p ^ κ ∣ z - q) : Lim M z := by
  intro κ n
  obtain ⟨q, hq, e, he⟩ := h κ
  obtain ⟨a, ha, r, d, e'⟩ := hq κ n
  exact ⟨a, ha, r, d + e, by linear_combination he + e'⟩

theorem pow_expand {R : Type*} [CommRing R] (q y : R) (m : ℕ) :
    ∃ k : R, (q + y) ^ (m + 1) = q ^ (m + 1) + ((m : R) + 1) * q ^ m * y + k * y ^ 2 := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k * q + ((m : R) + 1) * q ^ m + k * y, ?_⟩
    rw [pow_succ, hk]
    push_cast
    ring

theorem Lim.root {z w : BdRPlus p} {m : ℕ} (hm : 0 < m) (hw : Lim M w) (hzw : z ^ m = w) (h1 : xiBdRPlus p ∣ z - 1) :
    Lim M z := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set c : BdRPlus p := fD p (((m' + 1 : ℕ) : Qp p))⁻¹ with hcdef
  have hcM : Lim M c := Lim.of_mem (inv_mem (natCast_mem M _))
  have hm0 : ((m' + 1 : ℕ) : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m')
  have hc : c * ((m' : BdRPlus p) + 1) = 1 := by
    have : fD p (((m' + 1 : ℕ) : Qp p))⁻¹ * fD p ((m' + 1 : ℕ) : Qp p) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hm0, map_one]
    rw [map_natCast] at this
    rw [hcdef]; push_cast at this ⊢; exact this
  obtain ⟨f, hf⟩ := h1
  have key : ∀ j : ℕ, ∃ q, Lim M q ∧ xiBdRPlus p ^ (j + 1) ∣ z - q := by
    intro j
    induction j with
    | zero => exact ⟨1, by simpa using Lim.of_mem (M := M) (one_mem M), ⟨f, by simpa using hf⟩⟩
    | succ j ih =>
      obtain ⟨q, hq, e, he⟩ := ih
      set y := xiBdRPlus p ^ (j + 1) * e with hy
      have hz : z = q + y := by rw [hy]; linear_combination he
      have hf' : q + y - 1 = xiBdRPlus p * f := by rw [← hz]; exact hf
      obtain ⟨g, hg⟩ : q - 1 ∣ q ^ m' - 1 := by simpa using sub_dvd_pow_sub_pow q 1 m'
      obtain ⟨k, hk⟩ := pow_expand q y m'
      refine ⟨q + c * (w - q ^ (m' + 1)), hq.add (hcM.mul (hw.sub (hq.pow _))),
        -(c * ((m' : BdRPlus p) + 1)) * g * e * (f - xiBdRPlus p ^ j * e) - c * k * xiBdRPlus p ^ j * e ^ 2, ?_⟩
      rw [← hzw, hz, hk]
      have hy2 : y ^ 2 = xiBdRPlus p ^ (j + 1 + 1) * (xiBdRPlus p ^ j * e ^ 2) := by rw [hy]; ring
      have hyf : y * (xiBdRPlus p * f - y) = xiBdRPlus p ^ (j + 1 + 1) * (e * (f - xiBdRPlus p ^ j * e)) := by rw [hy]; ring
      linear_combination (-(c * ((m' : BdRPlus p) + 1)) * y) * hg - y * hc - (c * ((m' : BdRPlus p) + 1) * g * y) * hf'
        - c * k * hy2 + (c * ((m' : BdRPlus p) + 1) * g) * hyf
  exact Lim.of_approx fun κ => by
    obtain ⟨q, hq, hd⟩ := key κ
    exact ⟨q, hq, (pow_dvd_pow _ (Nat.le_succ κ)).trans hd⟩

theorem lim_teichmuller_root {x x' : Fl p} {m : ℕ} (hm : 0 < m) {ρ : Qp p} (hρM : ρ ∈ M) (hρ0 : ρ ≠ 0) (hx' : x' ^ m = x)
    (hunt : ((PreTilt.untilt x' : PadicComplexIntegers₃ p) : ℂ_[p]) = (ρ : ℂ_[p])) (hx : Lim M (aD p (tm x))) :
    Lim M (aD p (tm x')) := by
  have hinv : fD p ρ⁻¹ * fD p ρ = 1 := by rw [← map_mul, inv_mul_cancel₀ hρ0, map_one]
  have hz : Lim M (aD p (tm x') * fD p ρ⁻¹) := by
    refine Lim.root hm (hx.mul (Lim.of_mem (M := M) (inv_mem (pow_mem hρM m)))) ?_ ?_
    · rw [mul_pow, ← map_pow, ← tiltTeichmuller_pow, hx', ← map_pow, inv_pow]
    · rw [← thetaBdR_eq_zero_iff_xi_dvd, map_sub, map_mul, thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, thetaBdR_algClosureToBdRPlus, map_one, hunt]
      have h := map_mul (UniformSpace.Completion.coeRingHom (α := Qp p)) ρ ρ⁻¹
      rw [mul_inv_cancel₀ hρ0, map_one] at h
      exact sub_eq_zero.2 h.symm
  have := hz.mul (Lim.of_mem (M := M) hρM)
  rwa [mul_assoc, hinv, mul_one] at this

end ArtinAllFieldsProofs.BdRPlusTeichmullerLimits
