import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalFunctionalEquation.TruncatedCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaRootMultiplicities
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore

theorem ordLe {G₁ G₂ : ℂ → ℂ} {X₀ : ℂ} (c1 : ContinuousAt G₁ X₀) (c2 : ContinuousAt G₂ X₀) (n1 : G₁ X₀ ≠ 0) (m m' : ℕ)
    (h : ∀ᶠ X in 𝓝[≠] X₀, (X - X₀) ^ m * G₁ X = (X - X₀) ^ m' * G₂ X) : m' ≤ m := by
  by_contra hlt
  push Not at hlt
  have h1 : ∀ᶠ X in 𝓝[≠] X₀, G₁ X = (X - X₀) ^ (m' - m) * G₂ X := by
    filter_upwards [h, self_mem_nhdsWithin] with X hX hne
    have hne' : X - X₀ ≠ 0 := sub_ne_zero.2 hne
    have : (X - X₀) ^ m' = (X - X₀) ^ m * (X - X₀) ^ (m' - m) := by rw [← pow_add]; congr 1; omega
    rw [this, mul_assoc] at hX
    exact mul_left_cancel₀ (pow_ne_zero _ hne') hX
  have t1 : Tendsto G₁ (𝓝[≠] X₀) (𝓝 (G₁ X₀)) := c1.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun X => (X - X₀) ^ (m' - m) * G₂ X) (𝓝[≠] X₀) (𝓝 (0 * G₂ X₀)) := by
    refine Tendsto.mul ?_ (c2.tendsto.mono_left nhdsWithin_le_nhds)
    have : ContinuousAt (fun X : ℂ => (X - X₀) ^ (m' - m)) X₀ := by fun_prop
    have h0 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := {X₀}ᶜ))
    simpa [zero_pow (by omega : m' - m ≠ 0)] using h0
  have := tendsto_nhds_unique (t1.congr' h1) t2
  simp at this
  exact n1 this

theorem fac (p : ℂ[X]) (hp : p ≠ 0) (a : ℂ) : ∃ p₁ : ℂ[X], p₁.eval a ≠ 0 ∧ ∀ x, p.eval x = (x - a) ^ p.rootMultiplicity a * p₁.eval x := by
  obtain ⟨p₁, h1, h2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  refine ⟨p₁, fun h => h2 (Polynomial.dvd_iff_isRoot.2 h), fun x => ?_⟩
  conv_lhs => rw [h1]
  simp

theorem rootMultiplicity_reflected_eq (P Q : ℂ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (K₁ K₂ : ℂ) (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) (q : ℝ) (hq : 0 < q) (X₀ : ℂ) (hX₀ : X₀ ≠ 0)
    (h : ∀ X : ℂ, X ≠ 0 → K₁ * Q.eval X * conj (Q.eval (conj (1 / (q * X)))) = K₂ * P.eval X * conj (P.eval (conj (1 / (q * X))))) :
    Q.rootMultiplicity X₀ + Q.rootMultiplicity (conj (1 / (q * X₀))) = P.rootMultiplicity X₀ + P.rootMultiplicity (conj (1 / (q * X₀))) := by
  set W₀ := conj (1 / (q * X₀)) with hW
  obtain ⟨P₁, hP₁, eP₁⟩ := fac P hP X₀
  obtain ⟨Q₁, hQ₁, eQ₁⟩ := fac Q hQ X₀
  obtain ⟨P₂, hP₂, eP₂⟩ := fac P hP W₀
  obtain ⟨Q₂, hQ₂, eQ₂⟩ := fac Q hQ W₀
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  set u : ℂ → ℂ := fun X => -1 / (q * X * X₀) with hu
  have hY : ∀ X : ℂ, X ≠ 0 → conj (conj (1 / (q * X)) - W₀) = (X - X₀) * u X := by
    intro X hX
    rw [hW, map_sub, Complex.conj_conj, Complex.conj_conj, hu]; field_simp; ring
  have cY : ContinuousAt (fun X : ℂ => conj (1 / ((q : ℂ) * X))) X₀ := by
    refine Complex.continuous_conj.continuousAt.comp ?_
    exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_ne_zero hqc hX₀)
  have cu : ContinuousAt u X₀ := continuousAt_const.div ((continuousAt_const.mul continuousAt_id).mul continuousAt_const) (mul_ne_zero (mul_ne_zero hqc hX₀) hX₀)
  have hu0 : u X₀ ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero hqc hX₀) hX₀)
  have cc : ∀ p : ℂ[X], ContinuousAt (fun X : ℂ => conj (p.eval (conj (1 / ((q : ℂ) * X))))) X₀ := fun p =>
    Complex.continuous_conj.continuousAt.comp (p.continuous.continuousAt.comp cY)
  set G₁ : ℂ → ℂ := fun X => K₁ * Q₁.eval X * (u X ^ Q.rootMultiplicity W₀ * conj (Q₂.eval (conj (1 / (q * X))))) with hG₁
  set G₂ : ℂ → ℂ := fun X => K₂ * P₁.eval X * (u X ^ P.rootMultiplicity W₀ * conj (P₂.eval (conj (1 / (q * X))))) with hG₂
  have c1 : ContinuousAt G₁ X₀ := (continuousAt_const.mul Q₁.continuous.continuousAt).mul ((cu.pow _).mul (cc Q₂))
  have c2 : ContinuousAt G₂ X₀ := (continuousAt_const.mul P₁.continuous.continuousAt).mul ((cu.pow _).mul (cc P₂))
  have n1 : G₁ X₀ ≠ 0 := mul_ne_zero (mul_ne_zero hK₁ hQ₁) (mul_ne_zero (pow_ne_zero _ hu0) (by simpa [hW] using hQ₂))
  have n2 : G₂ X₀ ≠ 0 := mul_ne_zero (mul_ne_zero hK₂ hP₁) (mul_ne_zero (pow_ne_zero _ hu0) (by simpa [hW] using hP₂))
  have key : ∀ᶠ X in 𝓝[≠] X₀, (X - X₀) ^ (Q.rootMultiplicity X₀ + Q.rootMultiplicity W₀) * G₁ X = (X - X₀) ^ (P.rootMultiplicity X₀ + P.rootMultiplicity W₀) * G₂ X := by
    have h0 : ∀ᶠ X in 𝓝[≠] X₀, X ≠ 0 := (continuousAt_id.eventually_ne hX₀).filter_mono nhdsWithin_le_nhds
    filter_upwards [h0] with X hX
    have := h X hX
    rw [eQ₁ X, eP₁ X, eQ₂ (conj (1 / (q * X))), eP₂ (conj (1 / (q * X))), map_mul, map_mul, map_pow, map_pow, hY X hX] at this
    simp only [hG₁, hG₂, pow_add, mul_pow] at this ⊢
    linear_combination this
  exact le_antisymm (ordLe c2 c1 n2 _ _ (key.mono fun X hX => hX.symm)) (ordLe c1 c2 n1 _ _ key)

end GeneralLinearForms.Proofs₂.LocalZetaRootMultiplicities
