import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.SubgroupStatement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem frobeniusPowerLifts_holds : FrobeniusPowerLifts := by
  intro p _ E _ _ M n k hn hM
  classical
  haveI : CharP (HE.Cl E) p :=
    charP_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective p
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpn : p ≤ p ^ n := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  have hq : 1 ≤ p ^ n := by omega
  haveI : NeZero (p ^ n - 1) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_monoid_generator (α := rootsOfUnity (p ^ n - 1) (HE.Cl E))
  set z : HE.Cl E := ((ζ : (HE.Cl E)ˣ) : HE.Cl E) with hzdef
  have hz1 : z ^ (p ^ n - 1) = 1 := by
    have h := (mem_rootsOfUnity _ _).mp ζ.2
    rw [hzdef, ← Units.val_pow_eq_pow_val, h, Units.val_one]
  have hz : z ^ (p ^ n) = z := by
    rw [← Nat.sub_add_cancel hq, pow_succ, hz1, one_mul]
  have hpow : ∀ c : HE.Cl E, c ^ (p ^ n) = c → c ≠ 0 → ∃ i : ℕ, z ^ i = c := by
    intro c hc h0
    have hc1 : c ^ (p ^ n - 1) = 1 := by
      have h2 : c ^ (p ^ n - 1) * c = 1 * c := by
        rw [← pow_succ, Nat.sub_add_cancel hq, hc, one_mul]
      exact mul_right_cancel₀ h0 h2
    obtain ⟨i, hi⟩ := hζ (rootsOfUnity.mkOfPowEq c hc1)
    refine ⟨i, ?_⟩
    have h3 := congrArg (fun v : rootsOfUnity (p ^ n - 1) (HE.Cl E) =>
      ((v : (HE.Cl E)ˣ) : HE.Cl E)) hi
    simpa [hzdef] using h3
  set P : M[X] := X ^ (p ^ n) - X with hPdef
  have hPm : P.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (by omega : 1 < p ^ n))
  have hPz : aeval z P = 0 := by simp [hPdef, hz]
  have hint : IsIntegral M z := ⟨P, hPm, by rwa [aeval_def] at hPz⟩
  set Q := minpoly M z with hQdef
  set Q' := Q.map (algebraMap M (HE.Cl E)) with hQ'def
  have hQm : Q'.Monic := (minpoly.monic hint).map _
  have hdvd : Q ∣ P := minpoly.dvd M z hPz
  have hroots : ∀ r ∈ Q'.roots, r ^ (p ^ n) = r := by
    intro r hr
    have hr' : Q'.eval r = 0 := ((mem_roots hQm.ne_zero).mp hr)
    obtain ⟨R, hR⟩ := hdvd
    have h4 : (P.map (algebraMap M (HE.Cl E))).eval r = 0 := by
      rw [hR, Polynomial.map_mul, eval_mul, ← hQ'def, hr', zero_mul]
    simpa [hPdef, sub_eq_zero] using h4
  have hprod : (Q'.roots.map fun r => X - C r).prod = Q' :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQm IsAlgClosed.card_roots_eq_natDegree
  let f : ℕ → HE.Cl E →+* HE.Cl E := fun j => iterateFrobenius (HE.Cl E) p j
  have hf : ∀ j x, f j x = x ^ (p ^ j) := fun j x => iterateFrobenius_def p j x
  have hQn : Q'.map (f n) = Q' := by
    conv_lhs => rw [← hprod]
    conv_rhs => rw [← hprod]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r hr
    simp [hf, hroots r hr]
  have hQk : Q'.map (f k) = Q' := by
    ext i
    rw [coeff_map, hf]
    have hcoef : Q'.coeff i = algebraMap M (HE.Cl E) (Q.coeff i) := coeff_map _ _
    have hn' : (Q'.coeff i) ^ (p ^ n) = Q'.coeff i := by
      have h5 := congrArg (fun R => R.coeff i) hQn
      simpa [coeff_map, hf] using h5
    rw [hcoef] at hn' ⊢
    exact hM _ (Subtype.prop _) hn'
  have h0 : Q'.eval z = 0 := by
    rw [hQ'def, eval_map, ← aeval_def]
    exact minpoly.aeval M z
  have hy : aeval (z ^ (p ^ k)) Q = 0 := by
    rw [aeval_def, ← eval_map, ← hQ'def, ← hf, ← hQk, eval_map, eval₂_hom, h0, map_zero]
  haveI : Algebra.IsAlgebraic M (HE.Cl E) := Algebra.IsAlgebraic.tower_top (K := E) M
  have hK' : ∀ s : HE.Cl E, IsIntegral M s ∧ ((minpoly M s).map (algebraMap M (HE.Cl E))).Splits :=
    fun s => ⟨(Algebra.IsAlgebraic.isAlgebraic s).isIntegral, IsAlgClosed.splits _⟩
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval hK' hy
  have hbij := Algebra.IsAlgebraic.algHom_bijective φ
  let g : HE.GK E := (AlgEquiv.ofBijective φ hbij).restrictScalars E
  have hgv : ∀ x, g x = φ x := fun x => rfl
  refine ⟨g, fun y => ?_, fun c hc => ?_⟩
  · show g (y : HE.Cl E) = y
    rw [hgv]
    exact φ.commutes y
  · rw [hgv]
    by_cases hc0 : c = 0
    · subst hc0
      rw [map_zero, zero_pow (pow_ne_zero _ (by omega))]
    · obtain ⟨i, rfl⟩ := hpow c hc hc0
      rw [map_pow, hφ, ← pow_mul, ← pow_mul, mul_comm]

end G
end PadicSections

end
