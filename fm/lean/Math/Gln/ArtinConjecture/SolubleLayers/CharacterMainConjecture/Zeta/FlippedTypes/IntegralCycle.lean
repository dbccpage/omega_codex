import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.HeckeSeries
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.KuhnCycle.TestTransform
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.KuhnCycle.FundamentalDomain
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle

namespace ArtinSoluble.C.Zeta.Flip
open NumberField
variable {K : Type} [Field K] [NumberField K] {Cn : Set (Pl K)} {n : ℕ}

open KuhnCycle in
theorem exists_cycle (Φ : Fin (n + 1) → K →+* ℂ) (hΦ : Function.Bijective (Sum.elim Φ fun i => ComplexEmbedding.conjugate (Φ i)))
    (fin : Cn.Finite) (ne : Cn.Nonempty) {w : Pl K} (hw : w ∉ Cn) :
    ∃ (A M : ℕ) (s : Fin A → Fin (n + 1) → (𝓞 K)ˣ) (c : Fin A → K → ℤ), 0 < M ∧ (∀ a x x', Near {w} M x x' → c a x = c a x') ∧
      ∀ y : K, w.valuation K y = 1 → ∀ (e e' : Fin (n + 1) → ℕ) (φ : K × UnitsAt Cn → ℂ), IsTest Cn ∅ 0 φ → (∀ z, φ z ≠ 0 → w.valuation K z.1 = 1) →
        (∀ g : UnitsAt Cn, g.1 ∈ UnitsAt .univ → invMon Φ e e' g.1 • pull g φ = φ) →
        IsHecke Cn Φ e e' φ ((∏ σ, ((e σ).factorial : ℂ))⁻¹ * ∑ a, Z.K.gauss (fun i => .diagonal fun σ => ((‖Φ σ (s a i)‖ ^ 2)⁻¹ : ℝ)) fun l u =>
          Function.extend (fun x σ => Φ σ x) (fun x => c a (y * x) * transform Cn φ x) 0 l * ∏ σ, u σ ^ e σ * star (l σ) ^ e' σ) ∧
        ∀ (R : Type) [Field R] [CharZero R] (β : List (𝓞 K)ˣ → (K → ℂ) →+ R), β [] = 0 →
          (∀ (γ : (𝓞 K)ˣ) t f, β (t.map (γ * ·)) f = β t fun x => invMon Φ e e' γ * f (γ * x)) →
          ∑ a, Z.K.cob (fun t => β t fun x => c a (y * x) * transform Cn φ x) (.ofFn (s a)) = 0 := by
  have : Fintype (Units.torsion K) := .ofFinite _
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨η, u, add, bij, ind, hη⟩ := exists_units hΦ
  obtain ⟨ε, H⟩ := Cones.exists_unfolds ind fun m => by rw [← hη, prod_nu hΦ, NumberField.Units.norm, Rat.cast_one]
  obtain ⟨M, χ, M0, cg, one⟩ := exists_cut w
  let I := Equiv.Perm (Fin n) × (Fin n → Units.torsion K)
  let s (a : I) := tw (Matrix.vecCons 1 a.2) ((fun m => η (-m)) ∘ kuhn 0 a.1)
  have o := (Fintype.equivFin I).symm
  refine ⟨_, M, fun a => s (o a), fun a x => ε * (o a).1.sign * ∏ i, χ (x / s (o a) i), M0, fun a x x' h =>
    congrArg _ (Finset.prod_congr rfl fun i _ => cg _ _ (by rw [← sub_div, map_div₀, valuation_integerUnit_eq_one, div_one]; exact h w rfl)),
    fun y hy e e' φ test sup eq => ?_⟩
  replace sup : ∀ x, transform Cn φ x ≠ 0 → w.valuation K x = 1 := fun x h =>
    by_contra fun n => right_ne_zero_of_mul h (MixedLevelCochains.fourier_eq_zero_of_forall_eq_zero fun y => by_contra fun k => n (sup _ k))
  have z : transform Cn φ 0 = 0 := by simpa using sup 0
  have inv : ∀ (γ : (𝓞 K)ˣ) x, invMon Φ e e' γ * transform Cn φ (γ * x) = transform Cn φ x := fun γ x => by
    let g : UnitsAt Cn := ⟨un γ, fun v _ => valuation_integerUnit_eq_one γ v⟩
    conv_rhs => rw [← eq g fun v _ => valuation_integerUnit_eq_one γ v]
    rw [transform, mul_left_comm]
    exact congrArg (_ * ·) ((congrArg _ (MixedLevelCochains.fourier_unit_mul fin (x := x) (fin_period test (γ * x)) g)).trans (MixedLevelCochains.fourier_const_mul _).symm)
  let ψ (x : K) : ℂ := χ (y * x)
  replace one : ∀ x, transform Cn φ x ≠ 0 → ∀ γ : (𝓞 K)ˣ, ∑ ζ : Units.torsion K, ψ (x / (γ * ζ : (𝓞 K)ˣ)) = 1 := fun x h γ => by
    simpa [ψ, div_div, mul_div_assoc] using congrArg (Int.cast (R := ℂ)) (one (y * x / γ) (by simp [hy, sup x h, valuation_integerUnit_eq_one]))
  have pc : ∀ (c : ℤ) a x, (c * ∏ i, χ (y * x / s a i) : ℤ) * transform Cn φ x = c * piece ψ (transform Cn φ) (s a) x := fun c a x => by
    simp only [piece, ψ, mul_div_assoc, Int.cast_mul, Int.cast_prod, mul_assoc]
  simp only [pc, ← o.symm.sum_comp, o.apply_symm_apply]
  refine ⟨?_, fun R _ _ β β0 hβ => ?_⟩
  · have ad : ∀ s : Fin (n + 1) → _, Adm (KuhnCycle.em Φ) (piece ψ (transform Cn φ) s) := fun s => adm_mul fin hΦ ne test z M0 fun x x' h =>
      Finset.prod_congr rfl fun i _ => congrArg Int.cast (cg _ _ (by simpa [← mul_sub, ← sub_div, hy, valuation_integerUnit_eq_one] using h w hw))
    have v : ∀ a i σ, (‖Φ σ (s a i)‖ ^ 2)⁻¹ = vertices u (0, a.1) i σ := fun a i σ => by
      rw [← nu]; simp only [s, tw, NumberField.Units.coe_mul, nu_mul, nu_tors, Function.comp, hη]
      simp [Cones.unit, vertices, Real.exp_neg]
    refine (congrArg (IsHecke Cn Φ e e' φ) (congrArg (HMul.hMul _) ?_)).mp (isHecke e e' hΦ ind hη bij H (adm fin hΦ ne test z) inv)
    simp only [v]
    rw [Fintype.sum_prod_type, Cones.kuhnInt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have pos : ∀ i σ, 0 < vertices u (0, π) i σ := fun _ _ => Real.exp_pos _
    simp only [gauss_eq (vertices u (0, π)), ← Finset.mul_sum]
    rw [← MeasureTheory.integral_finset_sum _ fun k _ => ((ad _).mellin _ _ pos).1,
      MeasureTheory.setIntegral_congr_fun Cones.measurable_orth fun t ht => sum_theta one inv ad ((fun m => η (-m)) ∘ kuhn 0 π) (cone_pos pos ht),
      MeasureTheory.integral_div]
    push_cast; ring
  · have k : ∀ t (c : ℤ) (f : K → ℂ), β t (fun x => c * f x) = c * β t f := fun t c f => by
      simp only [← zsmul_eq_mul]; exact map_zsmul (β t) c f
    simp only [k, Z.K.cob_mul]
    rw [Fintype.sum_prod_type]
    simp only [Int.cast_mul, mul_assoc, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (sum_cob inv one (η := fun m => η (-m)) (fun _ _ => by rw [neg_add, add]) β β0 hβ)

end ArtinSoluble.C.Zeta.Flip
