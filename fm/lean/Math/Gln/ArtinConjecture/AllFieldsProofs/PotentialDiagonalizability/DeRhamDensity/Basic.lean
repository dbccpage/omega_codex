import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BdRPlusDensity
open Ideal PadicHodge PadicHodge.G ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime]

def IsNearZeroDeRham (κ N : ℕ) (z : BdRPlus p) : Prop :=
  ∃ (r : Ainf p) (d : BdRPlus p), z = (p : BdRPlus p) ^ N * aD p r + xiBdRPlus p ^ κ * d
def Bd (κ c : ℕ) (z : BdRPlus p) : Prop :=
  ∃ (r : Ainf p) (d : BdRPlus p), (p : BdRPlus p) ^ c * z = aD p r + xiBdRPlus p ^ κ * d

theorem IsNearZeroDeRham.zero {κ N : ℕ} : IsNearZeroDeRham (p := p) κ N 0 := ⟨0, 0, by simp⟩
theorem IsNearZeroDeRham.add {κ N : ℕ} {z w : BdRPlus p} (hz : IsNearZeroDeRham κ N z) (hw : IsNearZeroDeRham κ N w) : IsNearZeroDeRham κ N (z + w) := by
  obtain ⟨r, d, rfl⟩ := hz
  obtain ⟨r', d', rfl⟩ := hw
  exact ⟨r + r', d + d', by rw [map_add]; ring⟩
theorem IsNearZeroDeRham.neg {κ N : ℕ} {z : BdRPlus p} (hz : IsNearZeroDeRham κ N z) : IsNearZeroDeRham κ N (-z) := by
  obtain ⟨r, d, rfl⟩ := hz
  exact ⟨-r, -d, by rw [map_neg]; ring⟩
theorem IsNearZeroDeRham.sub {κ N : ℕ} {z w : BdRPlus p} (hz : IsNearZeroDeRham κ N z) (hw : IsNearZeroDeRham κ N w) : IsNearZeroDeRham κ N (z - w) := by
  rw [sub_eq_add_neg]; exact hz.add hw.neg
theorem IsNearZeroDeRham.mono {κ κ' N N' : ℕ} {z : BdRPlus p} (h : IsNearZeroDeRham κ N z) (hκ : κ' ≤ κ) (hN : N' ≤ N) : IsNearZeroDeRham κ' N' z := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact ⟨(p : Ainf p) ^ b * r, xiBdRPlus p ^ a * d, by simp only [map_mul, map_pow, map_natCast]; ring⟩
theorem IsNearZeroDeRham.pmul {κ N : ℕ} {z : BdRPlus p} (h : IsNearZeroDeRham κ N z) (c : ℕ) : IsNearZeroDeRham κ (N + c) ((p : BdRPlus p) ^ c * z) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨r, p ^ c * d, by ring⟩
theorem IsNearZeroDeRham.near_mul_ainf {κ N : ℕ} {z : BdRPlus p} (h : IsNearZeroDeRham κ N z) (a : Ainf p) : IsNearZeroDeRham κ N (z * aD p a) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨r * a, d * aD p a, by rw [map_mul]; ring⟩
theorem IsNearZeroDeRham.mul_bd {κ N c : ℕ} {z w : BdRPlus p} (hz : IsNearZeroDeRham κ (N + c) z) (hw : Bd κ c w) : IsNearZeroDeRham κ N (z * w) := by
  obtain ⟨r, d, rfl⟩ := hz
  obtain ⟨r', d', e⟩ := hw
  refine ⟨r * r', (p : BdRPlus p) ^ N * aD p r * d' + d * w, ?_⟩
  rw [map_mul]
  linear_combination (p : BdRPlus p) ^ N * aD p r * e
theorem IsNearZeroDeRham.near_succ_xi_mul {κ N : ℕ} {z : BdRPlus p} (h : IsNearZeroDeRham κ N z) : IsNearZeroDeRham (κ + 1) N (xiBdRPlus p * z) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨xi p * r, d, by rw [map_mul]; ring⟩
theorem IsNearZeroDeRham.near_xi_pow_mul {κ N : ℕ} (d : BdRPlus p) : IsNearZeroDeRham κ N (xiBdRPlus p ^ κ * d) := ⟨0, d, by simp⟩
theorem IsNearZeroDeRham.near_p_pow_mul_of_ainf {κ N : ℕ} (r : Ainf p) : IsNearZeroDeRham κ N ((p : BdRPlus p) ^ N * PadicHodge.aD p r) := ⟨r, 0, by simp⟩
theorem IsNearZeroDeRham.σ {κ N : ℕ} {z : BdRPlus p} (h : IsNearZeroDeRham κ N z) (g : Γ p) : IsNearZeroDeRham κ N (σDp g z) := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨v, hv⟩ := σDp_xi (p := p) g
  refine ⟨σA g r, v ^ κ * σDp g d, ?_⟩
  simp only [map_add, map_mul, map_pow, map_natCast]
  rw [hv, galois_ainfToBdRPlus]
  ring

theorem xB_dvd_of_dvd_p_pow_mul {N : ℕ} {a : BdRPlus p} (h : xiBdRPlus p ∣ (p : BdRPlus p) ^ N * a) : xiBdRPlus p ∣ a :=
  ((isUnit_p_bdRPlus (p := p)).pow N).dvd_mul_left.1 h

theorem IsNearZeroDeRham.near_of_near_succ_xi_mul {κ N : ℕ} {v : BdRPlus p} (h : IsNearZeroDeRham (κ + 1) N (xiBdRPlus p * v)) : IsNearZeroDeRham κ N v := by
  obtain ⟨r, d, e⟩ := h
  have h1 : xiBdRPlus p ∣ (p : BdRPlus p) ^ N * aD p r := ⟨v - xiBdRPlus p ^ κ * d, by linear_combination -e⟩
  obtain ⟨r', rfl⟩ := xi_dvd_of_xi_dvd_ainfToBdRPlus (xB_dvd_of_dvd_p_pow_mul h1)
  refine ⟨r', d, mul_left_cancel₀ (xB_ne_zero (p := p)) ?_⟩
  rw [e, map_mul]; ring

theorem Bd.zero {κ c : ℕ} : Bd (p := p) κ c 0 := ⟨0, 0, by simp⟩
theorem Bd.add {κ c : ℕ} {z w : BdRPlus p} (hz : Bd κ c z) (hw : Bd κ c w) : Bd κ c (z + w) := by
  obtain ⟨r, d, e⟩ := hz
  obtain ⟨r', d', e'⟩ := hw
  exact ⟨r + r', d + d', by rw [map_add]; linear_combination e + e'⟩
theorem Bd.neg {κ c : ℕ} {z : BdRPlus p} (hz : Bd κ c z) : Bd κ c (-z) := by
  obtain ⟨r, d, e⟩ := hz
  exact ⟨-r, -d, by rw [map_neg]; linear_combination -e⟩
theorem Bd.sub {κ c : ℕ} {z w : BdRPlus p} (hz : Bd κ c z) (hw : Bd κ c w) : Bd κ c (z - w) := by
  rw [sub_eq_add_neg]; exact hz.add hw.neg
theorem Bd.mul {κ c c' : ℕ} {z w : BdRPlus p} (hz : Bd κ c z) (hw : Bd κ c' w) : Bd κ (c + c') (z * w) := by
  obtain ⟨r, d, e⟩ := hz
  obtain ⟨r', d', e'⟩ := hw
  refine ⟨r * r', aD p r * d' + d * aD p r' + xiBdRPlus p ^ κ * d * d', ?_⟩
  rw [map_mul]
  linear_combination (p : BdRPlus p) ^ c' * w * e + (aD p r + xiBdRPlus p ^ κ * d) * e'
theorem Bd.mono {κ κ' c c' : ℕ} {z : BdRPlus p} (h : Bd κ c z) (hκ : κ' ≤ κ) (hc : c ≤ c') : Bd κ' c' z := by
  obtain ⟨r, d, e⟩ := h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hc
  exact ⟨(p : Ainf p) ^ b * r, (p : BdRPlus p) ^ b * xiBdRPlus p ^ a * d, by
    simp only [map_mul, map_pow, map_natCast]; linear_combination (p : BdRPlus p) ^ b * e⟩
theorem Bd.of_Nr {κ N : ℕ} {z : BdRPlus p} (h : IsNearZeroDeRham κ N z) : Bd κ 0 z := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨(p : Ainf p) ^ N * r, d, by simp only [map_mul, map_pow, map_natCast]; ring⟩
theorem Bd.bounded_of_ainf {κ : ℕ} (r : Ainf p) : Bd κ 0 (PadicHodge.aD p r) := ⟨r, 0, by simp⟩
theorem Bd.ex (κ : ℕ) (z : BdRPlus p) : ∃ c, Bd κ c z := by
  obtain ⟨c, r, d, e⟩ := D_bdd z κ
  exact ⟨c, r, d, e⟩
theorem Bd.pmul {κ c : ℕ} {z : BdRPlus p} (h : Bd κ c z) (c' : ℕ) : Bd κ c ((p : BdRPlus p) ^ c' * z) := by
  obtain ⟨r, d, e⟩ := h
  exact ⟨(p : Ainf p) ^ c' * r, (p : BdRPlus p) ^ c' * d, by
    simp only [map_mul, map_pow, map_natCast]; linear_combination (p : BdRPlus p) ^ c' * e⟩

theorem mem_of_fix {M : IntermediateField ℚ_[p] (Qp p)} {a : Qp p} (h : ∀ g ∈ M.fixingSubgroup, g a = a) : a ∈ M := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup M]
  exact fun g => h g.1 g.2
theorem deRhamGalois_fixes_of_mem {M : IntermediateField ℚ_[p] (Qp p)} {g : Γ p} (hg : g ∈ M.fixingSubgroup) {a : Qp p} (ha : a ∈ M) :
    σDp g (fD p a) = fD p a :=
  (galois_algClosureToBdRPlus g a).trans (congrArg (fD p) ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg a ha))

theorem exInt_iter {M : IntermediateField ℚ_[p] (Qp p)} (hE : ExInt M) (K N : ℕ) {α : Qp p} (hα : α ∈ M) (h1 : ‖α‖ ≤ 1) :
    ∃ β ∈ M, ∃ (r : Ainf p) (d : BdRPlus p), ‖α - β‖ ≤ ‖(p : Qp p)‖ ^ N ∧
      fD p β = aD p r + xiBdRPlus p ^ K * d := by
  induction N with
  | zero => exact ⟨0, zero_mem _, 0, 0, by simpa using h1, by simp⟩
  | succ N ih =>
    obtain ⟨β, hβ, r, d, h2, e⟩ := ih
    have hpN : (0 : ℝ) < ‖(p : Qp p)‖ ^ N := pow_pos (norm_pos_iff.2 natCast_p_ne_zero_algClosure) N
    have hpN' : ((p : Qp p) ^ N) ≠ 0 := pow_ne_zero _ natCast_p_ne_zero_algClosure
    set γ := (α - β) / (p : Qp p) ^ N with hγ
    have hγM : γ ∈ M := div_mem (sub_mem hα hβ) (pow_mem (natCast_mem M p) N)
    have hγ1 : ‖γ‖ ≤ 1 := by
      rw [hγ, norm_div, norm_pow, div_le_one hpN]; exact h2
    obtain ⟨β', hβ', r', d', h3, e'⟩ := hE K γ hγM hγ1
    have hab : α - β = (p : Qp p) ^ N * γ := by rw [hγ, mul_div_cancel₀ _ hpN']
    refine ⟨β + (p : Qp p) ^ N * β', add_mem hβ (mul_mem (pow_mem (natCast_mem M p) N) hβ'),
      r + (p : Ainf p) ^ N * r', d + (p : BdRPlus p) ^ N * d', ?_, ?_⟩
    · have : α - (β + (p : Qp p) ^ N * β') = (p : Qp p) ^ N * -(β' - γ) := by linear_combination hab
      rw [this, norm_mul, norm_neg, norm_pow, pow_succ]
      exact mul_le_mul_of_nonneg_left h3 hpN.le
    · simp only [map_add, map_mul, map_pow, map_natCast, e, e']
      ring

theorem Bd.shift {κ c : ℕ} {z : BdRPlus p} (h : Bd κ c z) : Bd κ 0 ((p : BdRPlus p) ^ c * z) := by
  obtain ⟨r, d, e⟩ := h
  exact ⟨r, d, by rw [pow_zero, one_mul, e]⟩
theorem IsNearZeroDeRham.div_p {κ N c : ℕ} {z : BdRPlus p} (h : IsNearZeroDeRham κ (N + c) ((p : BdRPlus p) ^ c * z)) : IsNearZeroDeRham κ N z := by
  obtain ⟨r, d, e⟩ := h
  have hu := (isUnit_p_bdRPlus (p := p)).pow c
  refine ⟨r, ↑hu.unit⁻¹ * d, hu.mul_left_cancel ?_⟩
  have h1 : (p : BdRPlus p) ^ c * (↑hu.unit⁻¹ : BdRPlus p) = 1 := hu.mul_val_inv
  rw [e]
  linear_combination (-(xiBdRPlus p ^ κ * d)) * h1
theorem IsNearZeroDeRham.mul_u {κ N c : ℕ} {u V y : BdRPlus p} (hy : IsNearZeroDeRham κ (N + c) y) (hu : Bd (κ + 1) c u)
    (huV : u = xiBdRPlus p * V) : IsNearZeroDeRham (κ + 1) N (u * y) := by
  obtain ⟨r, d, rfl⟩ := hy
  have h1 : IsNearZeroDeRham (κ + 1) N ((p : BdRPlus p) ^ (N + c) * aD p r * u) := IsNearZeroDeRham.mul_bd (IsNearZeroDeRham.near_p_pow_mul_of_ainf r) hu
  have h2 : IsNearZeroDeRham (κ + 1) N (xiBdRPlus p ^ (κ + 1) * (V * d)) := IsNearZeroDeRham.near_xi_pow_mul _
  have := h1.add h2
  convert this using 1
  rw [huV]; ring

theorem norm_prime_padicComplex₁₈ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [norm_eq_val, PadicComplex.valuation_p]; simp
theorem prime_pow_mul_norm_pow (N : ℕ) : (p : ℝ) ^ p * ‖(p : ℂ_[p])‖ ^ (N + p) = ‖(p : ℂ_[p])‖ ^ N := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [norm_prime_padicComplex₁₈, pow_add, ← mul_assoc, mul_comm ((p : ℝ) ^ p), mul_assoc, ← mul_pow, mul_inv_cancel₀ hp,
    one_pow, mul_one]
