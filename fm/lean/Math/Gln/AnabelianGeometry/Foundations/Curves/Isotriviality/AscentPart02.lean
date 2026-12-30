import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.AscentStatements
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.InfinitelyDivisiblePowers

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

theorem not_algebraicIndependent_of_algebraic_coeff {F ι : Type} [Field F] (v : ι → F)
    (hind : AlgebraicIndependent (⊥ : Subfield F) v) (Q : MvPolynomial ι F) (hQ0 : Q ≠ 0)
    (hQ : MvPolynomial.aeval v Q = 0)
    (halg : ∀ e, IsAlgebraic (⊥ : Subfield F) (Q.coeff e)) : False := by
  have h1 : AlgebraicIndependent (algebraicClosure (⊥ : Subfield F) F) v :=
    hind.extendScalars (algebraicClosure (⊥ : Subfield F) F)
  have h2 : Q ∈ Set.range (MvPolynomial.map (algebraMap (algebraicClosure (⊥ : Subfield F) F) F)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    exact ⟨⟨Q.coeff e, mem_algebraicClosure_iff.2 (halg e)⟩, rfl⟩
  obtain ⟨Q', rfl⟩ := h2
  have hQ'0 : Q' ≠ 0 := by
    rintro rfl
    exact hQ0 (map_zero _)
  rw [MvPolynomial.aeval_map_algebraMap] at hQ
  exact hQ'0 ((algebraicIndependent_iff.1 h1) Q' hQ)

theorem isotrivialOfFrobeniusAutomorphism_holds : IsotrivialOfFrobeniusAutomorphism := by
  intro p k F _ _ _ _ hp hF J τ N hJ hN hτc hτJ hMo
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx, y, hy, hind⟩ := hMo J hJ
  have hτv : ∀ i, τ (![x, y] i) = ![x, y] i := by
    intro i
    fin_cases i
    · exact hτJ x hx
    · exact hτJ y hy
  have hdep := PadicSections.G.CoefficientRatioDependence.omega_dep hF x y
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  have hex : ∃ n, ∃ P : MvPolynomial (Fin 2) k, P ≠ 0 ∧
      MvPolynomial.aeval ![x, y] P = 0 ∧ P.support.card = n := by
    obtain ⟨P, hP, hP0⟩ := hdep
    exact ⟨_, P, hP0, hP, rfl⟩
  obtain ⟨P, hP0, hPv, hPc⟩ := Nat.find_spec hex
  have hmin : ∀ R : MvPolynomial (Fin 2) k, R ≠ 0 → MvPolynomial.aeval ![x, y] R = 0 →
      Nat.find hex ≤ R.support.card := fun R h1 h2 => Nat.find_min' hex ⟨R, h1, h2, rfl⟩
  obtain ⟨e₀, he₀⟩ : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact hP0
  have ha0 : P.coeff e₀ ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 he₀
  set P₁ := MvPolynomial.C (P.coeff e₀)⁻¹ * P with hP₁
  have hP₁c : ∀ e, P₁.coeff e = (P.coeff e₀)⁻¹ * P.coeff e := fun e => CompatibilityTheory.MvPolynomial.coeff_C_mul _ _ _
  have hP₁s : P₁.support = P.support := by
    ext e
    simp only [CompatibilityTheory.MvPolynomial.mem_support_iff, hP₁c]
    constructor
    · intro h h'
      exact h (by rw [h', mul_zero])
    · intro h h'
      exact h ((mul_eq_zero.1 h').resolve_left (inv_ne_zero ha0))
  have hP₁v : MvPolynomial.aeval ![x, y] P₁ = 0 := by rw [hP₁, map_mul, hPv, mul_zero]
  have hP₁e : P₁.coeff e₀ = 1 := by rw [hP₁c, inv_mul_cancel₀ ha0]
  have hP₁0 : P₁ ≠ 0 := fun h => by
    rw [h, CompatibilityTheory.MvPolynomial.coeff_zero] at hP₁e
    exact zero_ne_one hP₁e
  let φ : k →+* k := iterateFrobenius k p N
  have hφ : ∀ c, φ c = c ^ p ^ N := fun c => by simp [φ, iterateFrobenius_def]
  have hτφ : (τ : F →+* F).comp (algebraMap k F) = (algebraMap k F).comp φ :=
    RingHom.ext fun c => by
      simp only [RingHom.coe_comp, Function.comp_apply, hφ]
      exact hτc c
  have hPφv : MvPolynomial.aeval ![x, y] (MvPolynomial.map φ P₁) = 0 := by
    have h1 : MvPolynomial.aeval ![x, y] (MvPolynomial.map φ P₁) =
        τ (MvPolynomial.aeval ![x, y] P₁) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      have h2 := MvPolynomial.eval₂_comp_left (τ : F →+* F) (algebraMap k F) ![x, y] P₁
      rw [hτφ] at h2
      have h3 : ((τ : F →+* F) ∘ ![x, y]) = ![x, y] := funext fun i => hτv i
      rw [h3] at h2
      exact h2.symm
    rw [h1, hP₁v, map_zero]
  set D := P₁ - MvPolynomial.map φ P₁ with hD
  have hDv : MvPolynomial.aeval ![x, y] D = 0 := by rw [hD, map_sub, hP₁v, hPφv, sub_zero]
  have hD0 : D = 0 := by
    by_contra hD0
    have hsub : D.support ⊆ P.support.erase e₀ := by
      intro e he
      have hce := CompatibilityTheory.MvPolynomial.mem_support_iff.1 he
      simp only [hD, CompatibilityTheory.MvPolynomial.coeff_sub, CompatibilityTheory.MvPolynomial.coeff_map] at hce
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · rintro rfl
        apply hce
        rw [hP₁e, map_one, sub_self]
      · rw [← hP₁s, CompatibilityTheory.MvPolynomial.mem_support_iff]
        intro h0
        apply hce
        rw [h0, map_zero, sub_zero]
    have h1 := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem he₀)
    have h2 := hmin D hD0 hDv
    omega
  have hfix : ∀ e, (P₁.coeff e) ^ p ^ N = P₁.coeff e := by
    intro e
    have h := congrArg (fun R => R.coeff e) hD0
    simp only [hD, CompatibilityTheory.MvPolynomial.coeff_sub, CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero,
      sub_eq_zero] at h
    rw [← hφ]
    exact h.symm
  apply not_algebraicIndependent_of_algebraic_coeff ![x, y] hind (MvPolynomial.map (algebraMap k F) P₁)
  · intro h
    apply hP₁0
    exact MvPolynomial.map_injective _ (algebraMap k F).injective (by rw [h, map_zero])
  · rw [MvPolynomial.aeval_map_algebraMap]
    exact hP₁v
  · intro e
    rw [CompatibilityTheory.MvPolynomial.coeff_map]
    have hQ2 : 1 < p ^ N := Nat.one_lt_pow (by omega) hp.one_lt
    refine ⟨Polynomial.X ^ (p ^ N) - Polynomial.X,
      FiniteField.X_pow_card_sub_X_ne_zero (⊥ : Subfield F) hQ2, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, ← map_pow, hfix, sub_self]

end PadicSections.G.Mv
