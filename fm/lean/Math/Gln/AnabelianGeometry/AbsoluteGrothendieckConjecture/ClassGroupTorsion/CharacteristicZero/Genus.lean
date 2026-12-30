import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.CharacteristicZero.GenericSpecialisation

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem mem_place_of_integral (V : Place k F) {w y : F} (hw : w ∈ V.1) (h : IsIntegralOverAdjoin₂ k w y) : y ∈ V.1 :=
  places_mem_of_isIntegral V.1 (aeval w : k[X] →ₐ[k] F).toRingHom (fun r => C.aeval_mem_place₁₀ V hw r) h

theorem dvd_ord_of_sum_mul_pow_div_eq_one (p : ℕ) (V : Place k F) {w f : F} (hw : w ∈ V.1) (hf : f ≠ 0) {m : ℕ} (a c : Fin m → F)
    (h : ∀ s : Fin m, IsIntegralOverAdjoin₂ k w (a s ^ p / f) ∧ IsIntegralOverAdjoin₂ k w (c s)) (h1 : ∑ s : Fin m, c s * (a s ^ p / f) = 1) :
    (p : ℤ) ∣ ord V f := by
  by_contra hn
  have h2 : V.1.valuation (∑ s : Fin m, c s * (a s ^ p / f)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun s _ => ?_
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left'
      ((V.1.valuation_le_one_iff _).2 (mem_place_of_integral V hw (h s).2))) ?_
    rw [C.val_lt_one_iff]
    by_cases h0 : a s ^ p = 0
    · left; rw [h0, zero_div]
    right
    have h3 := (C.mem_iff_ord V _).1 (mem_place_of_integral V hw (h s).1)
    rw [C.ord_div V h0 hf, C.ord_pow] at h3 ⊢
    have h4 : (p : ℤ) * ord V (a s) - ord V f ≠ 0 := fun e => hn ⟨ord V (a s), by omega⟩
    omega
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem charZero_deg_poleDivisor_X_eq_finrank : deg (C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X)) = Module.finrank (RatFunc k) F := by
  rw [← (C.finrank_eq_deg_poleDivisor₂ C.trans_X).2]
  congr 1
  symm
  refine Algebra.finrank_eq_of_equiv_equiv
    (RatFunc.algEquivOfTranscendental _ (C.trans_X (k := k) (F := F))).toRingEquiv (RingEquiv.refl F) ?_
  refine IsFractionRing.ringHom_ext (A := k[X]) fun q => ?_
  have h := aeval_algHom_apply (IntermediateField.val k⟮algebraMap (RatFunc k) F RatFunc.X⟯)
    (IntermediateField.AdjoinSimple.gen k (algebraMap (RatFunc k) F RatFunc.X)) q
  simp only [aeval_def] at h
  simp [C.places_phi_iota, aeval_def]
  exact h.symm

theorem genus_add_le_sum_add_one {γ : ℤ} (hγ : IsRiemannGenus k F γ) {N : ℕ} (hN : N = Module.finrank (RatFunc k) F) (b : Fin N → F)
    (d : Fin N → ℕ) (hb : LinearIndependent (RatFunc k) b)
    (h : ∀ i : Fin N, IsIntegralOverAdjoin₂ k (algebraMap (RatFunc k) F RatFunc.X) (b i) ∧
      IsIntegralOverAdjoin₂ k (algebraMap (RatFunc k) F RatFunc.X)⁻¹ (b i / algebraMap (RatFunc k) F RatFunc.X ^ d i)) :
    γ + N ≤ ∑ i : Fin N, (d i : ℤ) + 1 := by
  set x := algebraMap (RatFunc k) F RatFunc.X with hx
  have hx0 : x ≠ 0 := C.ne_zero_of_transcendental₄ C.trans_X
  obtain ⟨g, rfl⟩ := Int.eq_ofNat_of_zero_le (C.isGenus_nonneg hγ)
  set m := 2 * g + ∑ i : Fin N, d i with hm
  have hdm : ∀ i, d i ≤ m := fun i => by
    have := Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hN0 : 1 ≤ N := by rw [hN]; exact Module.finrank_pos
  let u : Fin (m + 1) → RatFunc k := fun a => RatFunc.X ^ (a : ℕ)
  have hu : LinearIndependent k u := C.linearIndependent_pow_of_transcendental₁₃ (k := k) (F := RatFunc k) RatFunc.transcendental_X (m + 1)
  have hw := (linearIndependent_smul hu hb).comp
    (fun z : Σ i : Fin N, Fin (m - d i + 1) => ((⟨z.2, by have := z.2.2; omega⟩ : Fin (m + 1)), z.1))
    (fun z z' e => C.sigma_fin_ext₂ z z' (congrArg Prod.snd e) (congrArg (fun y => (y.1 : ℕ)) e))
  have hmem : ∀ z : Σ i : Fin N, Fin (m - d i + 1), x ^ (z.2 : ℕ) * b z.1 ∈ C.RiemannRochSubmodule₅ ((m : ℤ) • C.poleDivisor₇ k x) := by
    rintro ⟨i, e⟩
    rw [C.mem_riemannRochSpace]
    right
    intro V
    have hb0 := hb.ne_zero i
    rw [C.ord_mul V (pow_ne_zero _ hx0) hb0, C.ord_pow, Finsupp.smul_apply, C.poleDivisor_apply₅, smul_eq_mul]
    have he : ((e : ℕ) : ℤ) + d i ≤ m := by have := e.2; have := hdm i; omega
    rcases V.1.mem_or_inv_mem x with hV | hV
    · have h1 := (C.mem_iff_ord V _).1 (mem_place_of_integral V hV (h i).1)
      have h2 := (C.mem_iff_ord V _).1 hV
      rw [max_eq_left (by omega)]
      have : 0 ≤ ((e : ℕ) : ℤ) * ord V x := by positivity
      simp only
      omega
    · have h1 := (C.mem_iff_ord V _).1 (mem_place_of_integral V hV (h i).2)
      have h2 := (C.mem_iff_ord V _).1 hV
      rw [C.ord_div V hb0 (pow_ne_zero _ hx0), C.ord_pow] at h1
      rw [C.ord_inv] at h2
      rw [max_eq_right h2]
      simp only
      nlinarith
  have hw' : LinearIndependent k fun z : Σ i : Fin N, Fin (m - d i + 1) =>
      (⟨_, hmem z⟩ : C.RiemannRochSubmodule₅ ((m : ℤ) • C.poleDivisor₇ k x)) := by
    refine LinearIndependent.of_comp (C.RiemannRochSubmodule₅ _).subtype ?_
    convert hw using 1
    funext z
    simp [u, Algebra.smul_def, hx]
  have := C.finiteDimensional_riemannRochSpace₂ ((m : ℤ) • C.poleDivisor₇ k x)
  have h1 := hw'.fintype_card_le_finrank
  rw [Fintype.card_sigma, ← C.riemannRochDim_eq_finrank] at h1
  simp only [Fintype.card_fin] at h1
  have hdeg : deg ((m : ℤ) • C.poleDivisor₇ k x) = m * N := by rw [C.deg_smul, charZero_deg_poleDivisor_X_eq_finrank, hN]
  have h2 := C.riemannRoch_of_two_mul_genus_sub_one_le_deg hγ (D := (m : ℤ) • C.poleDivisor₇ k x) (by
    rw [hdeg]
    have : (2 * g : ℤ) ≤ m := by omega
    nlinarith)
  have h3 : ((∑ i : Fin N, (m - d i + 1) : ℕ) : ℤ) = N * (m + 1) - ∑ i : Fin N, (d i : ℤ) := by
    push_cast [hdm]
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have h4 : ((∑ i : Fin N, (m - d i + 1) : ℕ) : ℤ) ≤ dm k (LL ((m : ℤ) • C.poleDivisor₇ k x)) := by exact_mod_cast h1
  rw [h3, h2, hdeg] at h4
  linarith

end
end AbsoluteGrothendieck.ClassGroupPTorsion
