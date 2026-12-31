import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.GeometricSeriesNorms
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem primePow_sub_dvd_choose_primePow {l : ℕ} (hl : l.Prime) {M K j : ℕ} (hj0 : j ≠ 0) (hjK : j < l ^ K) (hjM : j ≤ l ^ M) :
    l ^ (M - K) ∣ Nat.choose (l ^ M) j := by
  have h1 := Nat.factorization_choose_prime_pow hl hjM hj0
  have h2 : j.factorization l < K := by
    have hd : l ^ j.factorization l ∣ j := Nat.ordProj_dvd j l
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd
    exact (Nat.pow_lt_pow_iff_right hl.one_lt).mp (lt_of_le_of_lt hle hjK)
  refine (Nat.pow_dvd_pow l (by omega : M - K ≤ (Nat.choose (l ^ M) j).factorization l)).trans ?_
  exact Nat.ordProj_dvd _ l

theorem exists_one_add_pow_sub_one_eq_sum_choose_add {R : Type} [CommRing R] (c : R) (L m : ℕ) (hm : m ≤ L) :
    ∃ H : R, (1 + c) ^ L - 1 = (∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose L j : R) * c ^ j) + c ^ (m + 1) * H := by
  refine ⟨∑ j ∈ Finset.Ico (m + 1) (L + 1), (Nat.choose L j : R) * c ^ (j - (m + 1)), ?_⟩
  have hs : (1 + c) ^ L = ∑ j ∈ Finset.range (L + 1), (Nat.choose L j : R) * c ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_comm]
  rw [hs, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ L + 1),
    ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ L + 1), Finset.mul_sum]
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
    pow_zero, mul_one]
  have : ∑ j ∈ Finset.Ico (m + 1) (L + 1), (Nat.choose L j : R) * c ^ j =
      ∑ j ∈ Finset.Ico (m + 1) (L + 1), c ^ (m + 1) * ((Nat.choose L j : R) * c ^ (j - (m + 1))) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_Ico.mp hj).1
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hj']
  rw [this]; ring

theorem exists_compatible_prime_pow_roots_of_unity (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) :
    ∃ ξ : ℕ → ℂ_[l], ξ 0 = 1 ∧ (∀ n, ξ (n + 1) ^ l = ξ n) ∧ ξ 1 ≠ 1 ∧ ∀ n, ξ n ^ (l ^ n) = 1 := by
  have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hsm : ∀ (n : ℕ) (r : ℚ), n • ((r : AddCircle (1 : ℚ))) = (((n : ℚ) * r : ℚ) : AddCircle (1 : ℚ)) :=
    fun n r => by rw [← nsmul_eq_mul]; exact (AddCircle.coe_nsmul (p := (1 : ℚ)) (n := n) (x := r)).symm
  have hmem : ∀ n : ℕ, (((1 / (l : ℚ) ^ n : ℚ) : AddCircle (1 : ℚ))) ∈ PruferGroup l := fun n => by
    refine ⟨n, ?_⟩
    rw [hsm]
    push_cast
    rw [mul_one_div_cancel (pow_ne_zero _ hl0)]
    exact AddCircle.coe_period (p := (1 : ℚ))
  let x : ℕ → PruferGroup l := fun n => ⟨_, hmem n⟩
  have hx : ∀ n, l • x (n + 1) = x n := fun n => by
    apply Subtype.ext
    change l • (((1 / (l : ℚ) ^ (n + 1) : ℚ) : AddCircle (1 : ℚ))) = _
    rw [hsm]
    congr 1
    rw [pow_succ]; field_simp
  have hxp : ∀ n, l ^ n • x n = 0 := fun n => by
    apply Subtype.ext
    change (l ^ n) • (((1 / (l : ℚ) ^ n : ℚ) : AddCircle (1 : ℚ))) = 0
    rw [hsm]
    push_cast
    rw [mul_one_div_cancel (pow_ne_zero _ hl0)]
    exact AddCircle.coe_period (p := (1 : ℚ))
  have hx1 : x 1 ≠ 0 := by
    intro h
    have h' : (((1 / (l : ℚ) ^ 1 : ℚ) : AddCircle (1 : ℚ))) = 0 := congrArg Subtype.val h
    rw [AddCircle.coe_eq_zero_iff] at h'
    obtain ⟨z, hz⟩ := h'
    simp only [zsmul_eq_mul, mul_one, pow_one] at hz
    have hl1 : (1 : ℚ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
    have hpos : (0 : ℚ) < 1 / l := by positivity
    have hlt : (1 : ℚ) / l < 1 := by rw [div_lt_one (by linarith)]; exact hl1
    rw [← hz] at hpos hlt
    have a1 : (0 : ℤ) < z := by exact_mod_cast hpos
    have a2 : z < 1 := by exact_mod_cast hlt
    omega
  have hx0 : x 0 = 0 := by
    apply Subtype.ext
    change (((1 / (l : ℚ) ^ 0 : ℚ) : AddCircle (1 : ℚ))) = 0
    simp only [pow_zero, div_one]
    exact AddCircle.coe_period (p := (1 : ℚ))
  refine ⟨fun n => E.1 (x n), ?_, fun n => ?_, ?_, fun n => ?_⟩
  · simp only [hx0, AddChar.map_zero_eq_one]
  · simp only; rw [← AddChar.map_nsmul_eq_pow, hx]
  · intro h
    apply hx1
    apply E.2
    simp only at h; rw [h, AddChar.map_zero_eq_one]
  · simp only; rw [← AddChar.map_nsmul_eq_pow, hxp, AddChar.map_zero_eq_one]

theorem exists_nat_norm_sub_le_inv_prime_pow (l : ℕ) [Fact l.Prime] (x : ℤ_[l]) (M : ℕ) :
    ∃ n : ℕ, ‖zc x - (n : ℂ_[l])‖ ≤ ((l : ℝ) ^ M)⁻¹ := by
  refine ⟨PadicInt.appr x M, ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ M).mpr (PadicInt.appr_spec M x)
  have e : zc x - (PadicInt.appr x M : ℂ_[l]) = zc (x - (PadicInt.appr x M : ℤ_[l])) := by simp
  rw [e]
  have e2 : ‖zc (x - (PadicInt.appr x M : ℤ_[l]))‖ = ‖x - (PadicInt.appr x M : ℤ_[l])‖ := by
    unfold zc
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [PadicInt.norm_def]
    exact PadicComplex.norm_extends' (p := l) _
  rw [e2]
  simpa [_root_.zpow_neg, zpow_natCast] using h

theorem norm_pow_mul_of_norm_mul_eq {R : Type} [NormedCommRing R] (X : R) (hX : ∀ y, ‖X * y‖ = ‖y‖) (m : ℕ) (y : R) :
    ‖X ^ m * y‖ = ‖y‖ := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_comm (X ^ m) X, mul_assoc, hX, ih]

theorem padicComplex_norm_prime_eq_inv₂ (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
  rw [Padic.norm_p] at h
  have e : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  rwa [e] at h
end PadicSections.G.HilbertFormsHodgeTate
