import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.InfinitelyDivisiblePowers

noncomputable section

open Classical

namespace PadicSections.G.MonomialDependence

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.CoefficientRatioDependence

theorem mon_mem {A : Type} [Field A] (Fi : Subfield A) {x y : A} (hx : x ∈ Fi) (hy : y ∈ Fi)
    {Ω : Type} [Field Ω] [Algebra Ω A] (e : Fin 2 →₀ ℕ) :
    MvPolynomial.aeval ![x, y] (MvPolynomial.monomial e (1 : Ω)) ∈ Fi := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul]
  refine Fi.prod_mem fun j _ => Fi.pow_mem ?_ _
  fin_cases j
  · exact hx
  · exact hy

theorem aeval_mon {A Ω : Type} [Field A] [Field Ω] [Algebra Ω A] (v : Fin 2 → A)
    (e : Fin 2 →₀ ℕ) (a : Ω) :
    MvPolynomial.aeval v (MvPolynomial.monomial e a) = a • MvPolynomial.aeval v (MvPolynomial.monomial e (1 : Ω)) := by
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, Algebra.smul_def]

theorem dep_of_core (hC0 : Core) : PadicSections.G.GeneratorsAndDependence.Dep := by
  intro p k Ω _ _ _ hp hU C hC L hL hAr F hFm x y hx hy hind
  have hk : CharP k p := hU.1
  have hΩ : ¬ AlgebraicIndependent Ω ![x, y] := omega_dep hC.1 x y
  rw [algebraicIndependent_iff] at hΩ
  push_neg at hΩ
  let P : ℕ → Prop := fun n => ∃ Q : MvPolynomial (Fin 2) Ω, Q ≠ 0 ∧
    MvPolynomial.aeval ![x, y] Q = 0 ∧ Q.support.card = n
  have hex : ∃ n, P n := by
    obtain ⟨Q, hQ, hQ0⟩ := hΩ
    exact ⟨_, Q, hQ0, hQ, rfl⟩
  obtain ⟨Q, hQ0, hQ, hQc⟩ := Nat.find_spec hex
  have hmin : ∀ R : MvPolynomial (Fin 2) Ω, R ≠ 0 → MvPolynomial.aeval ![x, y] R = 0 →
      Q.support.card ≤ R.support.card := by
    intro R hR0 hR
    rw [hQc]
    exact Nat.find_min' hex ⟨R, hR0, hR, rfl⟩
  obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.2 hQ0
  set T := Q.support with hT
  let en : Fin T.card ≃ T := T.equivFin.symm
  have hsumT : ∀ g : (Fin 2 →₀ ℕ) → C.F, ∑ j, g (en j) = ∑ e ∈ T, g e := by
    intro g
    rw [Equiv.sum_comp en (fun t : T => g t)]
    exact Finset.sum_coe_sort T g
  have hQsum : MvPolynomial.aeval ![x, y] Q =
      ∑ e ∈ T, Q.coeff e • MvPolynomial.aeval ![x, y] (MvPolynomial.monomial e (1 : Ω)) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact aeval_mon _ e _
  have hratio : ∀ i e, Q.coeff e / Q.coeff e₀ ∈ (Lpw p i L).map (algebraMap k Ω) := by
    intro i
    let z : Fin T.card → C.F := fun j =>
      MvPolynomial.aeval ![x, y] (MvPolynomial.monomial (en j : Fin 2 →₀ ℕ) (1 : Ω))
    have hz : ∀ j, z j ∈ F i := fun j => mon_mem (F i) (hx i) (hy i) _
    have hnotind : ¬ LinearIndependent Ω z := by
      intro hli
      have h0 := Fintype.linearIndependent_iff.1 hli (fun j => Q.coeff (en j)) (by
        rw [hsumT (fun e => Q.coeff e • MvPolynomial.aeval ![x, y] (MvPolynomial.monomial e (1 : Ω))),
          ← hQsum, hQ])
      have := h0 (T.equivFin ⟨e₀, he₀⟩)
      simp only [en, Equiv.symm_apply_apply] at this
      exact (CompatibilityTheory.MvPolynomial.mem_support_iff.1 he₀) this
    have hcl := (hFm i).2.2.1 T.card z hz
    have hdep : ∃ c : Fin T.card → k, (∀ j, c j ∈ Lpw p i L) ∧ ∑ j, c j • z j = 0 ∧ ∃ j, c j ≠ 0 := by
      by_contra hno
      push_neg at hno
      exact hnotind (hcl fun c hc hs => hno c hc hs)
    obtain ⟨c, hcL, hcs, j₀, hj₀⟩ := hdep
    let R : MvPolynomial (Fin 2) Ω :=
      ∑ j, MvPolynomial.monomial (en j : Fin 2 →₀ ℕ) (algebraMap k Ω (c j))
    have hRc : ∀ j, R.coeff (en j) = algebraMap k Ω (c j) := by
      intro j
      rw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single j]
      · rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl]
      · intro j' _ hj'
        rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg]
        intro h
        exact hj' (en.injective (Subtype.ext h))
      · intro h
        exact absurd (Finset.mem_univ j) h
    have hRo : ∀ e, e ∉ T → R.coeff e = 0 := by
      intro e he
      rw [CompatibilityTheory.MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg]
      intro h
      exact he (h ▸ (en j).2)
    have hRs : R.support ⊆ T := by
      intro e he
      by_contra hn
      exact (CompatibilityTheory.MvPolynomial.mem_support_iff.1 he) (hRo e hn)
    have hRK : ∀ e, R.coeff e ∈ (Lpw p i L).map (algebraMap k Ω) := by
      intro e
      by_cases he : e ∈ T
      · have : e = (en (en.symm ⟨e, he⟩) : Fin 2 →₀ ℕ) := by simp
        rw [this, hRc]
        exact ⟨c _, hcL _, rfl⟩
      · rw [hRo e he]
        exact Subfield.zero_mem _
    have hR0 : R ≠ 0 := by
      intro h
      have := hRc j₀
      rw [h, CompatibilityTheory.MvPolynomial.coeff_zero] at this
      exact hj₀ ((algebraMap k Ω).injective (by rw [← this, map_zero]))
    have hR : MvPolynomial.aeval ![x, y] R = 0 := by
      rw [map_sum]
      rw [← hcs]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [aeval_mon, algebraMap_smul]
    exact key_ratio ![x, y] _ Q hQ hmin R hR0 hR hRs hRK e₀ he₀
  set q₀ := Q.coeff e₀ with hq₀
  have hq0 : q₀ ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 he₀
  set Q' := MvPolynomial.C q₀⁻¹ * Q with hQ'
  have hQ'c : ∀ e, Q'.coeff e = Q.coeff e / q₀ := by
    intro e
    rw [hQ', CompatibilityTheory.MvPolynomial.coeff_C_mul, div_eq_inv_mul]
  have hQ'a : MvPolynomial.aeval ![x, y] Q' = 0 := by rw [hQ', map_mul, hQ, mul_zero]
  have hQ'0 : Q' ≠ 0 := by
    intro h
    have := hQ'c e₀
    rw [h, CompatibilityTheory.MvPolynomial.coeff_zero, div_self hq0] at this
    exact zero_ne_one this
  have halg : ∀ e, IsAlgebraic (⊥ : Subfield C.F) (algebraMap Ω C.F (Q'.coeff e)) := by
    intro e
    have hmem : ∀ i, ∃ c ∈ Lpw p i L, algebraMap k Ω c = Q'.coeff e := by
      intro i
      rw [hQ'c]
      obtain ⟨c, hc, hce⟩ := hratio i e
      exact ⟨c, hc, hce⟩
    obtain ⟨c, -, hc⟩ := hmem 0
    have hall : ∀ i, c ∈ Lpw p i L := by
      intro i
      obtain ⟨c', hc', hc'e⟩ := hmem i
      have : c' = c := (algebraMap k Ω).injective (hc'e.trans hc.symm)
      rw [← this]
      exact hc'
    obtain ⟨n, hn, hcn⟩ := hC0 p k hp hk L hAr c hall
    have hw : algebraMap Ω C.F (Q'.coeff e) ^ p ^ n = algebraMap Ω C.F (Q'.coeff e) := by
      rw [← hc, ← IsScalarTower.algebraMap_apply k Ω C.F, ← map_pow, hcn]
    refine ⟨Polynomial.X ^ p ^ n - Polynomial.X, ?_, ?_⟩
    · have h1 : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
      exact FiniteField.X_pow_card_sub_X_ne_zero _ h1
    · simp [hw]
  let S := algebraicClosure (⊥ : Subfield C.F) C.F
  have hindS : AlgebraicIndependent S ![x, y] := AlgebraicIndependent.extendScalars S hind
  have hsub : ↑(Q'.map (algebraMap Ω C.F)).coeffs ⊆ Set.range (algebraMap S C.F) := by
    intro z hz
    rw [Finset.mem_coe, CompatibilityTheory.MvPolynomial.mem_coeffs_iff] at hz
    obtain ⟨e, -, rfl⟩ := hz
    rw [CompatibilityTheory.MvPolynomial.coeff_map]
    exact ⟨⟨_, mem_algebraicClosure_iff.2 (halg e)⟩, rfl⟩
  obtain ⟨Q'', hQ''⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.2 hsub
  have hQ''0 : Q'' ≠ 0 := by
    intro h
    apply hQ'0
    apply MvPolynomial.map_injective (algebraMap Ω C.F) (algebraMap Ω C.F).injective
    rw [← hQ'', h, map_zero, map_zero]
  apply hQ''0
  apply (algebraicIndependent_iff.1 hindS) Q''
  rw [← MvPolynomial.aeval_map_algebraMap C.F ![x, y] Q'', hQ'', MvPolynomial.aeval_map_algebraMap C.F]
  exact hQ'a

theorem algebraic_dependence_of_generators (hC0 : Core) (hG : PadicSections.G.GeneratorsAndDependence.Gen) : CurveFormAuxiliaryB :=
  PadicSections.G.GeneratorsAndDependence.ue_of_gen_dep hG (dep_of_core hC0)

end PadicSections.G.MonomialDependence
