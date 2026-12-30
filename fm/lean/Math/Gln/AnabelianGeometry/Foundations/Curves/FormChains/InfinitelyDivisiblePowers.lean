import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.Reduction

noncomputable section

open Classical

namespace PadicSections.G.CoefficientRatioDependence

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def Core : Prop :=
  ∀ (p : ℕ) (k : Type) [Field k], p.Prime → CharP k p → ∀ L : Subfield k, IsSeparableOverFinitelyGenerated L →
    ∀ c : k, (∀ i, c ∈ Lpw p i L) → ∃ n : ℕ, 1 ≤ n ∧ c ^ p ^ n = c

theorem key_ratio {σ A B : Type} [Field A] [CommRing B] [Algebra A B] (v : σ → B) (K₀ : Subfield A)
    (Q : MvPolynomial σ A) (hQ : MvPolynomial.aeval v Q = 0)
    (hmin : ∀ R : MvPolynomial σ A, R ≠ 0 → MvPolynomial.aeval v R = 0 →
      Q.support.card ≤ R.support.card)
    (R : MvPolynomial σ A) (hR0 : R ≠ 0) (hR : MvPolynomial.aeval v R = 0)
    (hRs : R.support ⊆ Q.support) (hRK : ∀ e, R.coeff e ∈ K₀) (e₀ : σ →₀ ℕ)
    (he₀ : e₀ ∈ Q.support) : ∀ e, Q.coeff e / Q.coeff e₀ ∈ K₀ := by
  have hq0 : Q.coeff e₀ ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 he₀
  set r₀ := R.coeff e₀ with hr₀
  have hr0 : r₀ ≠ 0 := by
    intro h
    have hsub : R.support ⊆ Q.support.erase e₀ := by
      intro e he
      refine Finset.mem_erase.2 ⟨?_, hRs he⟩
      rintro rfl
      exact (CompatibilityTheory.MvPolynomial.mem_support_iff.1 he) h
    have := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem he₀)
    exact absurd (hmin R hR0 hR) (not_le.2 this)
  set R' := R - MvPolynomial.C (r₀ / Q.coeff e₀) * Q with hR'def
  have hR' : MvPolynomial.aeval v R' = 0 := by
    rw [hR'def, map_sub, map_mul, hR, hQ, mul_zero, sub_zero]
  have hR'0 : R' = 0 := by
    by_contra hne
    have hsub : R'.support ⊆ Q.support.erase e₀ := by
      intro e he
      have hce := CompatibilityTheory.MvPolynomial.mem_support_iff.1 he
      rw [hR'def, CompatibilityTheory.MvPolynomial.coeff_sub, CompatibilityTheory.MvPolynomial.coeff_C_mul] at hce
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · rintro rfl
        apply hce
        rw [← hr₀]
        field_simp
        ring
      · by_contra hnq
        apply hce
        have h1 : Q.coeff e = 0 := CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hnq
        have h2 : R.coeff e = 0 := CompatibilityTheory.MvPolynomial.notMem_support_iff.1 (fun h => hnq (hRs h))
        rw [h1, h2]
        ring
    have := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem he₀)
    exact absurd (hmin R' hne hR') (not_le.2 this)
  have hReq : R = MvPolynomial.C (r₀ / Q.coeff e₀) * Q := sub_eq_zero.1 hR'0
  intro e
  have hce : R.coeff e = r₀ / Q.coeff e₀ * Q.coeff e := by
    rw [hReq, CompatibilityTheory.MvPolynomial.coeff_C_mul]
  have : Q.coeff e / Q.coeff e₀ = R.coeff e / r₀ := by
    rw [hce]
    field_simp
  rw [this]
  exact K₀.div_mem (hRK e) (hRK e₀)

theorem omega_dep {K F : Type} [Field K] [Field F] [Algebra K F] (hF : PadicSections.B.IsFunField K F)
    (x y : F) : ¬ AlgebraicIndependent K ![x, y] := by
  intro hind
  obtain ⟨t, -, ht⟩ := hF.2.1
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin K ({t} : Set F)) F :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 ht
  have h2 := Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({t} : Set F)
  have h3 := hind.cardinalMk_le_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.mk_singleton] at h2 h3
  have := h3.trans h2
  norm_num at this

end PadicSections.G.CoefficientRatioDependence
