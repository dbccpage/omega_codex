import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Basis

namespace PadicSections.G.RamifiedWittVectors.WittTeichmullerReduction

noncomputable section

open TensorProduct Polynomial

variable (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (k : Type) [CommRing k]

theorem aeval_uniformizer (f : ℤ[X]) :
    aeval (pw p E k) f = (1 : WittVector p k) ⊗ₜ[ℤ] AdjoinRoot.mk E f := by
  have : pw p E k = Algebra.TensorProduct.includeRight (R := ℤ) (A := WittVector p k)
    (AdjoinRoot.root E) := rfl
  rw [this, aeval_algHom_apply, AdjoinRoot.aeval_eq]
  rfl

theorem aeval_E : aeval (pw p E k) E = 0 := by
  rw [aeval_uniformizer, AdjoinRoot.mk_self, tmul_zero]

omit [Fact p.Prime] in
theorem decomp (hE : Eis p E) :
    ∃ g : ℤ[X], E = X ^ E.natDegree + C (p : ℤ) * g ∧ ¬ (p : ℤ) ∣ g.coeff 0 := by
  obtain ⟨hm, he, hei⟩ := hE
  have hd : C (p : ℤ) ∣ E - X ^ E.natDegree := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, coeff_X_pow]
    rcases lt_trichotomy i E.natDegree with h | h | h
    · rw [if_neg h.ne, sub_zero]; exact Ideal.mem_span_singleton.1 (hei.mem h)
    · subst h; rw [if_pos rfl, ← Polynomial.leadingCoeff, hm.leadingCoeff, sub_self]
      exact dvd_zero _
    · rw [if_neg h.ne', coeff_eq_zero_of_natDegree_lt h, sub_zero]; exact dvd_zero _
  obtain ⟨g, hg⟩ := hd
  refine ⟨g, by rw [← hg]; ring, fun hdv => hei.notMem ?_⟩
  have h0 : E.coeff 0 = p * g.coeff 0 := by
    have := congrArg (fun q => q.coeff 0) hg
    simp only [coeff_sub, coeff_X_pow, coeff_C_mul] at this
    rw [if_neg (by omega)] at this
    simpa using this
  rw [h0, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two]
  exact mul_dvd_mul_left _ hdv

theorem unit_exists (hE : Eis p E) [CharP k p] [PerfectRing k p] :
    ∃ v : (RamifiedWittVector p E k)ˣ, pw p E k ^ E.natDegree = (p : RamifiedWittVector p E k) * v := by
  obtain ⟨g, hg, hg0⟩ := decomp p E hE
  have h1 : aeval (pw p E k) (X ^ E.natDegree + C (p : ℤ) * g) = 0 := by
    rw [← hg]; exact aeval_E p E k
  simp only [map_add, map_pow, aeval_X, map_mul, map_natCast] at h1
  have hpJ : (p : RamifiedWittVector p E k) ∈ (⊥ : Ideal (RamifiedWittVector p E k)).jacobson := natCast_mem_jacobson_bot p E k hE.1
  have hπJ : pw p E k ∈ (⊥ : Ideal (RamifiedWittVector p E k)).jacobson := by
    have : pw p E k ∈ ((⊥ : Ideal (RamifiedWittVector p E k)).jacobson).radical :=
      ⟨E.natDegree, by
        rw [eq_neg_of_add_eq_zero_left h1]
        exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hpJ)⟩
    have := Ideal.radical_le_jacobson this
    rwa [Ideal.jacobson_idem] at this
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := g)
  have hq' : aeval (pw p E k) g = (g.coeff 0 : RamifiedWittVector p E k) + pw p E k * aeval (pw p E k) q := by
    have := congrArg (aeval (pw p E k)) hq
    have hC : aeval (pw p E k) (C (g.coeff 0)) = (g.coeff 0 : RamifiedWittVector p E k) := by
      rw [aeval_C]; exact eq_intCast _ _
    simp only [map_sub, map_mul, aeval_X, hC] at this
    rw [← this]; ring
  obtain ⟨a, b, hab⟩ :=
    (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hg0
  have hu : IsUnit (aeval (pw p E k) g) := by
    have hj : (-(a : RamifiedWittVector p E k)) * p + b * (pw p E k * aeval (pw p E k) q) ∈
        (⊥ : Ideal (RamifiedWittVector p E k)).jacobson :=
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hpJ)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hπJ))
    have := (Ideal.mem_jacobson_bot.1 hj) 1
    have e1 : ((-(a : RamifiedWittVector p E k)) * p + b * (pw p E k * aeval (pw p E k) q)) * 1 + 1 =
        aeval (pw p E k) g * b := by
      rw [hq']
      have hc := congrArg (Int.cast : ℤ → RamifiedWittVector p E k) hab
      push_cast at hc
      linear_combination (-1 : RamifiedWittVector p E k) * hc
    rw [e1] at this
    exact isUnit_of_mul_isUnit_left this
  refine ⟨-hu.unit, ?_⟩
  rw [Units.val_neg, IsUnit.unit_spec, mul_neg, eq_neg_of_add_eq_zero_left h1]

end

end PadicSections.G.RamifiedWittVectors.WittTeichmullerReduction
