import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.MultivariateHensel.NewtonSequence
import Gln.AnabelianGeometry.Foundations.Valuations.MultivariateHensel.RankOne
import Gln.AnabelianGeometry.Foundations.Valuations.MultivariateHensel.CauchySequences

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial Filter Topology

theorem hensel_aeval_map_subtype_eq_key {E L : Type} [Field E] [CommRing L] [Algebra E L] (O : ValuationSubring E)
    {n : ℕ} (x : Fin n → O) (q : MvPolynomial (Fin n) O) :
    aeval (fun j => algebraMap E L (x j : E)) (map O.subtype q) = algebraMap E L (eval x q : E) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem exists_extension_zero_newton_limit {E : Type} [Field E] (O : ValuationSubring E) (hS : IsClosedEquicharRankOneValuedField E O) {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) O) (a : Fin n → O) (hdet : IsUnit (MvPolynomialJacobian P a).det)
    (π : O) (hπm : π ∈ IsLocalRing.maximalIdeal O) (c : ℕ → Fin n → O)
    (hca : ∀ k i, c k i - a i ∈ Ideal.span {π})
    (hcP : ∀ k i, eval (c k) (P i) ∈ Ideal.span {π ^ (k + 1)})
    (hcm : ∀ k m i, k ≤ m → c m i - c k i ∈ Ideal.span {π ^ (k + 1)})
    (hcd : ∀ k, (MvPolynomialJacobian P (c k)).det - (MvPolynomialJacobian P a).det ∈ Ideal.span {π})
    (hπ0 : π ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (ℓ : Fin n → L),
      (∀ i, aeval ℓ (map O.subtype (P i)) = 0) ∧
      (Matrix.of fun i j => aeval ℓ (pderiv j (map O.subtype (P i)))).det ≠ 0 ∧
      ∀ j (b : E), algebraMap E L b = ℓ j → O.valuation (b - a j) < 1 := by
  let hv : Valued E O.ValueGroup := Valued.mk' O.valuation
  have hvv : ∀ x : E, Valued.v x = O.valuation x := fun _ => rfl
  have hsm : ∀ x : E, x ≠ 0 → ∃ N, ∀ y : O, y ∈ Ideal.span {π ^ N} →
      Valued.v (y : E) < Valued.v x := fun x hx => exists_span_pow_valuation_lt O hS π hπm x hx
  have hdv : ∀ y : O, y ∈ Ideal.span {π} → O.valuation (y : E) ≤ O.valuation (π : E) := by
    intro y hy
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨u, rfl⟩ := hy
    push_cast
    rw [map_mul]
    exact mul_le_of_le_one_right' (O.valuation_le_one u)
  have hcau : ∀ j, CauchySeq (fun k => (c k j : E)) := by
    intro j
    apply cauchySeq_of_valuation_sub_lt
    intro x hx
    obtain ⟨N, hN⟩ := hsm x hx
    refine ⟨N, fun m hm k hk => ?_⟩
    rcases le_total m k with h | h
    · have h2 := hN _ (mem_span_pow_of_le₂ π (by omega : N ≤ m + 1) _ (hcm m k j h))
      simpa using h2
    · have h2 := hN _ (mem_span_pow_of_le₂ π (by omega : N ≤ k + 1) _ (hcm k m j h))
      rw [← Valuation.map_neg]
      simpa using h2
  have hlim : ∀ j, ∃ l : UniformSpace.Completion E,
      Tendsto (fun k => ((c k j : E) : UniformSpace.Completion E)) atTop (𝓝 l) := fun j =>
    cauchySeq_tendsto_of_complete
      ((UniformSpace.Completion.uniformContinuous_coe E).comp_cauchySeq (hcau j))
  choose ℓ hℓ using hlim
  have hℓv : Tendsto (fun k => fun j => ((c k j : E) : UniformSpace.Completion E)) atTop (𝓝 ℓ) :=
    tendsto_pi_nhds.mpr hℓ
  have hal : ∀ x : E, algebraMap E (UniformSpace.Completion E) x = (x : UniformSpace.Completion E) :=
    fun x => rfl
  have hkey : ∀ (x : Fin n → O) (q : MvPolynomial (Fin n) O),
      aeval (fun j => ((x j : E) : UniformSpace.Completion E)) (map O.subtype q)
        = ((eval x q : E) : UniformSpace.Completion E) := fun x q =>
    hensel_aeval_map_subtype_eq_key (L := UniformSpace.Completion E) O x q
  have hcont : ∀ q : MvPolynomial (Fin n) E,
      Continuous fun y : Fin n → UniformSpace.Completion E => aeval y q := by
    intro q
    have : (fun y : Fin n → UniformSpace.Completion E => aeval y q)
        = fun y => eval y (map (algebraMap E (UniformSpace.Completion E)) q) := by
      funext y; rw [aeval_def, eval_map]
    rw [this]; exact MvPolynomial.continuous_eval _
  refine ⟨UniformSpace.Completion E, inferInstance, inferInstance, ℓ, ?_, ?_, ?_⟩
  · intro i
    have h1 := ((hcont (map O.subtype (P i))).tendsto ℓ).comp hℓv
    have h2 : Tendsto (fun k => ((eval (c k) (P i) : E) : UniformSpace.Completion E))
        atTop (𝓝 0) := by
      have h3 : Tendsto (fun k => (eval (c k) (P i) : E)) atTop (𝓝 0) := by
        apply tendsto_zero_of_valuation_lt
        intro x hx
        obtain ⟨N, hN⟩ := hsm x hx
        exact ⟨N, fun k hk => hN _ (mem_span_pow_of_le₂ π (by omega : N ≤ k + 1) _ (hcP k i))⟩
      have := ((UniformSpace.Completion.continuous_coe E).tendsto 0).comp h3
      rw [UniformSpace.Completion.coe_zero] at this
      exact this
    refine tendsto_nhds_unique h1 ?_
    simpa [Function.comp_def, hkey] using h2
  · have hπ1 : O.valuation (π : E) < 1 := (O.valuation_lt_one_iff π).mp hπm
    have hD1 : O.valuation (((MvPolynomialJacobian P a).det : O) : E) = 1 :=
      (O.valuation_eq_one_iff _).mp hdet
    set dfun : (Fin n → UniformSpace.Completion E) → UniformSpace.Completion E := fun y =>
      (Matrix.of fun i j => aeval y (pderiv j (map O.subtype (P i)))).det with hdfun
    have hdc : Continuous dfun := by
      apply Continuous.matrix_det
      exact continuous_pi fun i => continuous_pi fun j => hcont _
    have hdk : ∀ k, dfun (fun j => ((c k j : E) : UniformSpace.Completion E))
        = ((((MvPolynomialJacobian P (c k)).det : O) : E) : UniformSpace.Completion E) := by
      intro k
      set ψ : O →+* UniformSpace.Completion E := UniformSpace.Completion.coeRingHom.comp O.subtype
      have h1 := RingHom.map_det ψ (MvPolynomialJacobian P (c k))
      have h2 : ψ (MvPolynomialJacobian P (c k)).det
          = ((((MvPolynomialJacobian P (c k)).det : O) : E) : UniformSpace.Completion E) := rfl
      rw [← h2, h1, hdfun]
      refine congrArg Matrix.det ?_
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MvPolynomialJacobian,
        pderiv_map]
      rw [hkey]
      rfl
    have hT : Tendsto (fun k => ((((MvPolynomialJacobian P (c k)).det - (MvPolynomialJacobian P a).det : O) : E)
        : UniformSpace.Completion E)) atTop
        (𝓝 (dfun ℓ - ((((MvPolynomialJacobian P a).det : O) : E) : UniformSpace.Completion E))) := by
      have h1 := ((hdc.tendsto ℓ).comp hℓv).sub_const
        ((((MvPolynomialJacobian P a).det : O) : E) : UniformSpace.Completion E)
      refine h1.congr (fun k => ?_)
      simp only [Function.comp_apply]
      rw [hdk k]
      push_cast
      rfl
    have hle := valuation_limit_completion_le _ (π : E) (by simpa using hπ0)
      (fun k => hdv _ (hcd k)) _ hT
    have hlt : Valued.v (dfun ℓ - ((((MvPolynomialJacobian P a).det : O) : E) : UniformSpace.Completion E))
        < Valued.v ((((MvPolynomialJacobian P a).det : O) : E) : UniformSpace.Completion E) := by
      rw [Valued.valuedCompletion_apply]
      exact lt_of_le_of_lt hle (by rw [hvv, hvv, hD1]; exact hπ1)
    have heq := Valuation.map_eq_of_sub_lt _ hlt
    intro h0
    change dfun ℓ = 0 at h0
    rw [h0, map_zero, Valued.valuedCompletion_apply, hvv, hD1] at heq
    exact zero_ne_one heq
  · intro j b hb
    have hπ1 : O.valuation (π : E) < 1 := (O.valuation_lt_one_iff π).mp hπm
    have hT : Tendsto (fun k => (((c k j - a j : O) : E) : UniformSpace.Completion E)) atTop
        (𝓝 (ℓ j - ((a j : E) : UniformSpace.Completion E))) := by
      refine ((hℓ j).sub_const _).congr (fun k => ?_)
      push_cast
      rfl
    have hle := valuation_limit_completion_le _ (π : E) (by simpa using hπ0)
      (fun k => hdv _ (hca k j)) _ hT
    rw [← hb, hal, ← UniformSpace.Completion.coe_sub, Valued.valuedCompletion_apply] at hle
    exact lt_of_le_of_lt hle hπ1

end G
end PadicSections
