import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part11

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField Polynomial ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)

theorem apply_eq_self_of_pow_apply_eq_of_no_eigenvalue {k V : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V] (T : Module.End k V) (n : ℕ)
    (hn : (n : k) ≠ 0) (hT : ∀ (z : k) b, z ^ n = 1 → z ≠ 1 → T b = z • b → b = 0) (a : V) (ha : (T ^ n) a = a) :
    T a = a := by
  have hm : ∀ m : Multiset k, (∀ z ∈ m, z ^ n = 1 ∧ z ≠ 1) → ∀ b, aeval T ((m.map fun z => X - C z).prod) b = 0 → b = 0 := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _ b hb; simpa using hb
    | cons z m ih =>
      intro hz b hb
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply] at hb
      have h1 := hz z (Multiset.mem_cons_self z m)
      refine ih (fun z' h' => hz z' (Multiset.mem_cons_of_mem h')) b (hT z _ h1.1 h1.2 ?_)
      simpa [sub_eq_zero, Module.algebraMap_end_apply] using hb
  have G0 : (∑ i ∈ Finset.range n, (X : k[X]) ^ i) ≠ 0 := fun h => hn (by
    have := congrArg (eval 1) h
    simpa [eval_geom_sum] using this)
  have e := (IsAlgClosed.splits (∑ i ∈ Finset.range n, (X : k[X]) ^ i)).eq_prod_roots
  have hr : ∀ z ∈ (∑ i ∈ Finset.range n, (X : k[X]) ^ i).roots, z ^ n = 1 ∧ z ≠ 1 := by
    intro z hz
    have h0 : ∑ i ∈ Finset.range n, z ^ i = 0 := by
      have := (mem_roots G0).1 hz
      rwa [IsRoot.def, eval_geom_sum] at this
    refine ⟨?_, ?_⟩
    · have := geom_sum_mul z n
      rw [h0, zero_mul] at this
      exact (sub_eq_zero.1 this.symm)
    · rintro rfl
      exact hn (by simpa using h0)
  have h2 : aeval T ((∑ i ∈ Finset.range n, (X : k[X]) ^ i) * (X - 1)) a = 0 := by
    rw [geom_sum_mul]
    simp [ha]
  rw [map_mul, Module.End.mul_apply, e, map_mul, Module.End.mul_apply, aeval_C, Module.algebraMap_end_apply] at h2
  have h3 := hm _ hr _ ((smul_eq_zero.1 h2).resolve_left (leadingCoeff_ne_zero.2 G0))
  simpa [sub_eq_zero] using h3

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ}

omit [Fact p.Prime] [Algebra (Qb p) F] in
theorem eq_one_of_pow_eq_one_of_val_sub_one_lt (na : IsNonarchimedean w) {z : F} {n : ℕ} (hz : z ^ n = 1) (h1 : w (z - 1) < 1) (hn : w (n : F) = 1) :
    z = 1 := by
  by_contra hne
  have n0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have wz : w z = 1 := by
    have := congrArg w hz
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg (w.nonneg z) n0).1 this
  have h0 : ∑ i ∈ Finset.range n, z ^ i = 0 := by
    have := geom_sum_mul z n
    rw [hz, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have hi : ∀ i : ℕ, w (1 - z ^ i) < 1 := by
    intro i
    rw [← w.map_neg, neg_sub, ← geom_sum_mul, map_mul]
    have : w (∑ j ∈ Finset.range i, z ^ j) ≤ 1 :=
      ProPGrothendieck.CurveTowers.F.st_sum na _ _ zero_le_one fun j _ => by rw [map_pow, wz, one_pow]
    calc _ ≤ 1 * w (z - 1) := mul_le_mul_of_nonneg_right this (w.nonneg _)
      _ < 1 := by rwa [one_mul]
  have e : (n : F) = ∑ i ∈ Finset.range n, (1 - z ^ i) := by
    rw [Finset.sum_sub_distrib, h0]
    simp
  have : w (n : F) < 1 := by
    rw [e]
    exact Finset.sum_induction _ (w · < 1) (fun _ _ => ProPGrothendieck.CurveTowers.F.st_lt na) (w.map_zero ▸ one_pos) fun i _ => hi i
  linarith

theorem inertia_preserves_val (nv : NormalizedValueCondition p w) (vg : ∀ a : F, a ≠ 0 → hasValueOfConstant (p := p) w a) (τ : RingAut F)
    (hc : ∀ c : Qb p, τ (algebraMap _ F c) = algebraMap _ F c) (hi : ∀ a, w a ≤ 1 → w (τ a - a) < 1) (a : F) :
    w (τ a) = w a := by
  by_cases a0 : a = 0
  · simp [a0]
  obtain ⟨c, c0, e⟩ := vg a a0
  have cp : 0 < ‖c‖ := norm_pos_iff.2 c0
  have wb : w (algebraMap _ F c⁻¹ * a) = 1 := by rw [map_mul, nv.2, e, norm_inv, inv_mul_cancel₀ cp.ne']
  have h1 := hi _ wb.le
  have h2 : w (τ (algebraMap _ F c⁻¹ * a)) = 1 := by
    apply le_antisymm
    · have := ProPGrothendieck.CurveTowers.F.st_le nv.1 h1.le wb.le
      simpa using this
    · by_contra h
      have h3 : w (algebraMap _ F c⁻¹ * a - τ (algebraMap _ F c⁻¹ * a)) < 1 := by rwa [← w.map_neg, neg_sub]
      have := ProPGrothendieck.CurveTowers.F.st_lt nv.1 h3 (not_le.1 h)
      rw [sub_add_cancel, wb] at this
      exact lt_irrefl _ this
  rw [map_mul, hc, map_mul, nv.2, norm_inv] at h2
  rw [e]
  field_simp at h2
  linarith

theorem inertia_no_eigenvalue_order_coprime (nv : NormalizedValueCondition p w) (vg : ∀ a : F, a ≠ 0 → hasValueOfConstant (p := p) w a) (τ : RingAut F)
    (hc : ∀ c : Qb p, τ (algebraMap _ F c) = algebraMap _ F c) (hi : ∀ a, w a ≤ 1 → w (τ a - a) < 1) {n : ℕ}
    (hn : ¬ p ∣ n) (z : Qb p) (b : F) (hz : z ^ n = 1) (z1 : z ≠ 1) (hb : τ b = z • b) : b = 0 := by
  by_contra b0
  obtain ⟨c, c0, e⟩ := vg b b0
  have cp : 0 < ‖c‖ := norm_pos_iff.2 c0
  have wb : w (algebraMap _ F c⁻¹ * b) = 1 := by rw [map_mul, nv.2, e, norm_inv, inv_mul_cancel₀ cp.ne']
  have h1 := hi _ wb.le
  have e1 : τ (algebraMap _ F c⁻¹ * b) - algebraMap _ F c⁻¹ * b = (algebraMap _ F z - 1) * (algebraMap _ F c⁻¹ * b) := by
    rw [map_mul, hc, hb, Algebra.smul_def]
    ring
  rw [e1, map_mul, wb, mul_one] at h1
  have wn : w (n : F) = 1 := by
    rw [← map_natCast (algebraMap (Qb p) F), nv.2, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hn)]
  have := eq_one_of_pow_eq_one_of_val_sub_one_lt nv.1 (z := algebraMap _ F z) (by rw [← map_pow, hz, map_one]) h1 wn
  exact z1 ((algebraMap (Qb p) F).injective (by rw [this, map_one]))
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
