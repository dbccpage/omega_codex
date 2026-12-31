import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.Logarithm
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section G
variable {K : Type} [NormedCommRing K] (C : Ce K)
omit C in
theorem isUnit_of_principalUnit₂ (C : Ce K) (hN1 : N1) {u : K} (hu : U1 u) : IsUnit u := by
  obtain ⟨v, _, h, _, _⟩ := (hN1 K C).1 u hu
  exact ⟨⟨u, v, h, by rw [mul_comm]; exact h⟩, rfl⟩
theorem unitClass_one_eq_zero₂ (hN1 : N1) : C.cl 1 = 0 := by
  have h := ((hN1 K C).2.1 1 1 isUnit_one isUnit_one).1
  rw [mul_one] at h
  have := congrArg (· - C.cl 1) h
  simpa using this.symm
theorem unitClass_pow₂ (hN1 : N1) {q : K} (hq : IsUnit q) (n : ℕ) : C.cl (q ^ n) = n • C.cl q := by
  induction n with
  | zero => rw [pow_zero, zero_smul, unitClass_one_eq_zero₂ C hN1]
  | succ n ih => rw [pow_succ, ((hN1 K C).2.1 _ _ (hq.pow n) hq).1, ih, succ_nsmul]
theorem exists_normalForm_one_add_mul_units (hN1 : N1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {V : K} (hV : ‖V - 1‖ ≤ ρ) :
    ∃ z x y x' y', C.h z = z ∧ ‖z‖ ≤ ρ ∧ x ∈ C.A ∧ x' ∈ C.A ∧ y ∈ C.B ∧ y' ∈ C.B ∧ x * x' = 1 ∧ y * y' = 1 ∧
      V = (1 + z) * x * y := by
  have hV1 : U1 V := lt_of_le_of_lt hV hρ1
  have hg : C.cl V ∈ C.G ρ := AddSubgroup.subset_closure ⟨V, ⟨hV1, hV⟩, rfl⟩
  obtain ⟨z, hz, hz1, hzρ, hcl⟩ := (((hN1 K C).2.2 ρ hρ0).1 _).1 hg
  have hu1 : U1 (1 + z) := by show ‖1 + z - 1‖ < 1; simpa using hz1
  obtain ⟨x, hxA, y, hyB, hx1, hy1, he⟩ :=
    (((hN1 K C).2.1 V (1 + z) (isUnit_of_principalUnit₂ C hN1 hV1) (isUnit_of_principalUnit₂ C hN1 hu1)).2).1 hcl
  obtain ⟨x', _, hxx, hxA', _⟩ := (hN1 K C).1 x hx1
  obtain ⟨y', _, hyy, _, hyB'⟩ := (hN1 K C).1 y hy1
  exact ⟨z, x, y, x', y', hz, hzρ, hxA, hxA' hxA, hyB, hyB' hyB, hxx, hyy, he⟩
theorem exists_pow_pow_eq_mul_units_of_log (hN1 : N1) (hN3 : N3) {l : ℕ} (hQ : C.IsScaledPrimeInvertible l) {ρ : ℝ} (hρ1 : ρ < 1) {q : K} (hq : ‖q - 1‖ ≤ ρ)
    (hl : C.h (lo l q) = 0) : ∃ c : ℕ, ∃ x y x' y', x ∈ C.A ∧ x' ∈ C.A ∧ y ∈ C.B ∧ y' ∈ C.B ∧ x * x' = 1 ∧ y * y' = 1 ∧
      q ^ l ^ c = x * y := by
  obtain ⟨L, hLo, hL⟩ := (hN3 l K C hQ).2.2
  obtain ⟨c, M, hc⟩ := hL ρ hρ1
  have hq1 : U1 q := lt_of_le_of_lt hq hρ1
  have hqu := isUnit_of_principalUnit₂ C hN1 hq1
  have hg : C.cl q ∈ C.G ρ := AddSubgroup.subset_closure ⟨q, ⟨hq1, hq⟩, rfl⟩
  have h0 : L (C.cl q) = 0 := by rw [hLo q hq1, hl]
  have ht := (hc _ hg).2 h0
  have hcl : C.cl (q ^ l ^ c) = C.cl 1 := by rw [unitClass_pow₂ C hN1 hqu, ht, unitClass_one_eq_zero₂ C hN1]
  obtain ⟨x, hx, y, hy, hx1, hy1, he⟩ := (((hN1 K C).2.1 _ _ (hqu.pow _) isUnit_one).2).1 hcl
  obtain ⟨x', _, hxx, hxA', _⟩ := (hN1 K C).1 x hx1
  obtain ⟨y', _, hyy, _, hyB'⟩ := (hN1 K C).1 y hy1
  exact ⟨c, x, y, x', y', hx, hxA' hx, hy, hyB' hy, hxx, hyy, by rw [he, one_mul]⟩
end G
end PadicSections.G.LocalCurveModels.Q
