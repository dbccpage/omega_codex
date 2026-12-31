import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.KummerTheory.LocalOrders

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.Lc
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem exists_eq_C_mul_pow_of_dvd_rootMultiplicity {A : Type} [Field A] [IsAlgClosed A] {M : ℕ} {p : A[X]}
    (h : ∀ a : A, M ∣ p.rootMultiplicity a) : ∃ (c : A) (f : A[X]), p = C c * f ^ M := by
  classical
  refine ⟨p.leadingCoeff, ∏ a ∈ p.roots.toFinset, (X - C a) ^ (p.roots.count a / M), ?_⟩
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
  rw [Finset.prod_multiset_map_count, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← pow_mul, Nat.div_mul_cancel (by rw [count_roots]; exact h a)]

variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [CharZero K] in
theorem ev_C_eq_algebraMap (c : AA K Ω) : ev K Ω (C c) = algebraMap (AA K Ω) Ω c := by simp [ev]

omit [CharZero K] in
theorem algebraMap_eq_ev_num_div_denom (g : RatFunc (AA K Ω)) :
    algebraMap (RatFunc (AA K Ω)) Ω g = ev K Ω g.num / ev K Ω g.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, ge_phi_poly, ge_phi_poly]

theorem geometric_fixes_root_of_dvd_rootMultiplicity {M : ℕ+} {b : Ω} (hb : b ≠ 0) {g : RatFunc (AA K Ω)}
    (hg : algebraMap (RatFunc (AA K Ω)) Ω g = b ^ (M : ℕ))
    (hn : ∀ a, (M : ℕ) ∣ g.num.rootMultiplicity a) (hd : ∀ a, (M : ℕ) ∣ g.denom.rootMultiplicity a) :
    ∀ γ ∈ Geo K Ω, γ b = b := by
  obtain ⟨c1, h1, e1⟩ := exists_eq_C_mul_pow_of_dvd_rootMultiplicity hn
  obtain ⟨c2, h2, e2⟩ := exists_eq_C_mul_pow_of_dvd_rootMultiplicity hd
  have hd0 : g.denom ≠ 0 := g.denom_ne_zero
  have hc2 : algebraMap (AA K Ω) Ω c2 ≠ 0 := by
    rw [_root_.map_ne_zero]; rintro rfl; apply hd0; rw [e2, C_0, zero_mul]
  have hh2 : ev K Ω h2 ≠ 0 := by
    refine ge_ev_ne K Ω ?_; rintro rfl; apply hd0; rw [e2, zero_pow M.ne_zero, mul_zero]
  have : IsAlgClosed (AA K Ω) := ge_closed K Ω
  obtain ⟨c3, hc3⟩ := IsAlgClosed.exists_pow_nat_eq (c1 / c2) M.pos
  have hz : (algebraMap (AA K Ω) Ω c3 * ev K Ω h1 / ev K Ω h2) ^ (M : ℕ) = b ^ (M : ℕ) := by
    rw [← hg, algebraMap_eq_ev_num_div_denom, e1, e2, map_mul, map_mul, map_pow, map_pow, ev_C_eq_algebraMap, ev_C_eq_algebraMap, div_pow, mul_pow, ← map_pow,
      hc3, map_div₀]
    field_simp
  have hz0 : algebraMap (AA K Ω) Ω c3 * ev K Ω h1 / ev K Ω h2 ≠ 0 := by
    intro h0; rw [h0, zero_pow M.ne_zero] at hz; exact hb (pow_eq_zero_iff M.ne_zero |>.1 hz.symm)
  obtain ⟨ξ, -, hξ⟩ := exists_rootOfUnity_mul_of_pow_eq (k := AA K Ω) M.pos hz0 hz.symm
  intro γ hγ
  have hA : ∀ x : AA K Ω, γ (algebraMap (AA K Ω) Ω x) = algebraMap (AA K Ω) Ω x :=
    fun x ↦ hγ _ (mem_algebraicClosure_iff.1 x.2)
  have hE : ∀ p, γ (ev K Ω p) = ev K Ω p := fun p ↦ by rw [← ge_phi_poly, ge_geo_phi hγ]
  rw [hξ, map_mul, hA, map_div₀, map_mul, hA, hE, hE]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
