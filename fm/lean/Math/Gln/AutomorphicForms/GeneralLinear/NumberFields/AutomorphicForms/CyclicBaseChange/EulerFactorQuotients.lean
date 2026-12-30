import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RankinSelbergResidues
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.DirichletMeans
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.BesselInequality
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

open NumberField Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Cyclic.Line
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Descent Automorphic
open GaussianFoundations.Ideles (pnorm)

theorem eul_cons (z : ℂ) (a : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (z ::ₘ a) X = (1 - z * X) * eulerFactorPolynomial a X := by simp [eulerFactorPolynomial]

theorem eul_diff (a : Multiset ℂ) : Differentiable ℂ (eulerFactorPolynomial a) := by
  induction a using Multiset.induction_on with
  | empty => exact differentiable_const 1
  | cons z a h => rw [funext (eul_cons z a)]; fun_prop

theorem eul_ne {a : Multiset ℂ} {X : ℂ} {t : ℝ} (h : ∀ z ∈ a, ‖z‖ * t < 1) (hX : ‖X‖ ≤ t) : eulerFactorPolynomial a X ≠ 0 := Multiset.prod_ne_zero fun m => by
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 m
  have := congrArg norm (sub_eq_zero.1 e)
  rw [norm_one, norm_mul] at this
  nlinarith [h z hz, mul_le_mul_of_nonneg_left hX (norm_nonneg z)]

theorem expand (a : Multiset ℂ) (h : ∀ z ∈ a, ‖z‖ ≤ 1) : ‖a.sum‖ ≤ 3 ^ a.card ∧ ∃ e : ℂ, ‖e‖ ≤ 3 ^ a.card ∧ ∀ X : ℂ, ‖X‖ ≤ 1 / 2 →
    ‖(eulerFactorPolynomial a X)⁻¹‖ ≤ 3 ^ a.card ∧ ∃ R : ℂ, ‖R‖ ≤ 3 ^ a.card ∧ eulerFactorPolynomial a X = 1 - a.sum * X + e * X ^ 2 + R * X ^ 3 := by
  induction a using Multiset.induction_on with
  | empty => exact ⟨by simp, 0, by simp, fun X _ => ⟨by simp [eulerFactorPolynomial], 0, by simp, by simp [eulerFactorPolynomial]⟩⟩
  | cons z a ih =>
    obtain ⟨s, e, he, H⟩ := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    have hz := h z (Multiset.mem_cons_self _ _)
    have o : (1 : ℝ) ≤ 3 ^ a.card := one_le_pow₀ (by norm_num)
    have m : ∀ w : ℂ, ‖z * w‖ ≤ ‖w‖ := fun w => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hz
    rw [Multiset.card_cons, Multiset.sum_cons, pow_succ]
    refine ⟨by linarith [norm_add_le z a.sum], e + z * a.sum, by linarith [norm_add_le e (z * a.sum), m a.sum], fun X hX => ?_⟩
    obtain ⟨i, R, hR, E⟩ := H X hX
    refine ⟨?_, R - z * e - z * (R * X), ?_, by rw [eul_cons, E]; ring⟩
    · have : 1 / 2 ≤ ‖1 - z * X‖ := by linarith [norm_sub_norm_le 1 (z * X), m X, norm_one (α := ℂ)]
      rw [eul_cons, mul_inv, norm_mul, mul_comm, norm_inv (1 - _)]
      exact mul_le_mul i (inv_le_of_inv_le₀ (by norm_num) (by linarith)) (by positivity) (by linarith)
    · have : ‖R * X‖ ≤ ‖R‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by linarith)
      linarith [norm_sub_le (R - z * e) (z * (R * X)), norm_sub_le R (z * e), m e, m (R * X)]

theorem ratio (D : ℕ) : ∃ N : ℕ, ∀ a b : Multiset ℂ, ∃ g : ℂ, ‖g‖ ≤ N ∧ (a.card ≤ D → b.card ≤ D → (∀ z ∈ a, ‖z‖ ≤ 1) → (∀ z ∈ b, ‖z‖ ≤ 1) → a.sum = b.sum →
    ∀ X : ℂ, ‖X‖ ≤ 1 / 2 → ‖eulerFactorPolynomial b X / eulerFactorPolynomial a X - 1 - g * X ^ 2‖ ≤ N * ‖X‖ ^ 3) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (3 : ℝ) ^ D + (3 ^ D + 3 ^ D + 2 * 3 ^ D * (3 ^ D + 3 ^ D * 1 + 3 ^ D * 1 ^ 2)) * 3 ^ D)
  refine ⟨N, fun a b => ?_⟩
  by_cases h : a.card ≤ D ∧ b.card ≤ D ∧ (∀ z ∈ a, ‖z‖ ≤ 1) ∧ ∀ z ∈ b, ‖z‖ ≤ 1
  swap
  · exact ⟨0, by simp, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨s, e, he, H⟩ := expand a h3
  obtain ⟨-, e', he', H'⟩ := expand b h4
  have p1 : (3 : ℝ) ^ a.card ≤ 3 ^ D := pow_le_pow_right₀ (by norm_num) h1
  have p2 : (3 : ℝ) ^ b.card ≤ 3 ^ D := pow_le_pow_right₀ (by norm_num) h2
  have g : ‖e' - e‖ ≤ 2 * 3 ^ D := by linarith [norm_sub_le e' e]
  refine ⟨e' - e, g.trans ((le_add_of_nonneg_right (by positivity)).trans hN), fun _ _ _ _ t X hX => ?_⟩
  obtain ⟨i, R, hR, E⟩ := H X hX
  obtain ⟨-, R', hR', E'⟩ := H' X hX
  have n : eulerFactorPolynomial a X ≠ 0 := eul_ne (fun z hz => by linarith [h3 z hz]) hX
  have : eulerFactorPolynomial b X / eulerFactorPolynomial a X - 1 - (e' - e) * X ^ 2 = (R' - R - (e' - e) * (-a.sum + e * X + R * X ^ 2)) * (eulerFactorPolynomial a X)⁻¹ * X ^ 3 := by
    field_simp
    rw [E', E, t]
    ring
  have x : ‖X‖ ≤ 1 := by linarith
  rw [this, norm_mul, norm_pow, norm_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ ((le_add_of_nonneg_left (by positivity)).trans hN)) (by positivity)
  grw [norm_sub_le, norm_sub_le, norm_mul, g, norm_add_le, norm_add_le, norm_neg, norm_mul, norm_mul, norm_pow, i.trans p1, hR, hR', he, s, x, p1, p2]

theorem prime (v : Pl ℚ) : (pnorm v).Prime := by
  obtain ⟨e, h⟩ := rational_places_aux_one
  obtain ⟨p, rfl⟩ := e.surjective v
  exact (congrArg Nat.Prime (h p).1).mpr p.2

theorem zeta {x : ℝ} (hx : 1 < x) : ∃ Z ≤ 1 + (x - 1)⁻¹, HasProd (fun v : Pl ℚ => ‖(1 - qs v x)⁻¹‖) Z := by
  obtain ⟨e, h⟩ := rational_places_aux_one
  have hx' : 1 < (x : ℂ).re := hx
  refine ⟨‖riemannZeta x‖, ?_, e.hasProd_iff.1 ?_⟩
  · have z : riemannZeta x = (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ x : ℝ) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hx', ofReal_tsum]
      congr 1 with n
      rw [ofReal_div, ofReal_cpow (by positivity)]
      norm_cast
    have : 0 ≤ x * ZetaAsymptotics.termTSum x := mul_nonneg (by linarith) (tsum_nonneg fun n => ZetaAsymptotics.term_nonneg _ _)
    rw [z, Complex.norm_of_nonneg (tsum_nonneg fun n => by positivity), ← one_div]
    linarith [ZetaAsymptotics.zeta_limit_aux1 hx]
  · convert (riemannZeta_eulerProduct_hasProd hx').norm using 2 with p
    simp [qs, q, (h p).1]

theorem mean_of_residue {g : Pl ℚ → ℂ} {r : ℂ} (h : Residue g 0 r) : HasDirichletMean₂ g r := by
  obtain ⟨B, l, hB, H⟩ := h
  have c : Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 0) := by
    have : Continuous fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have := (c.mul (hB.comp (tendsto_nhdsWithin_iff.2 ⟨by rw [ofReal_zero, zero_mul]; exact c, eventually_mem_nhdsWithin.mono fun σ (h : 1 < σ) => sub_pos.2 h⟩))).const_add r
  rw [zero_mul, add_zero] at this
  refine this.congr' (eventually_mem_nhdsWithin.mono fun σ (h : 1 < σ) => ?_)
  have n : ((σ - 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sub_pos.2 h).ne'
  have e : ∀ v, g v * (dirichletMeanWeight σ v : ℝ) = primeWeight v * exp (-((σ - 1 : ℝ) : ℂ) * Real.log (pnorm v)) * g v := fun v => by
    have p : (0 : ℝ) < pnorm v := Nat.cast_pos.2 (prime v).pos
    rw [mul_comm, primeWeight, ite_eq_left (prime v), ← ofReal_neg, ← ofReal_mul, ← ofReal_exp, ← ofReal_mul, mul_comm (-_), ← Real.rpow_def_of_pos p,
      neg_sub, sub_eq_add_neg, Real.rpow_add p, Real.rpow_one, ← mul_assoc, div_mul_cancel₀ _ p.ne']
    rfl
  rw [mean_eq_tsum_dirichletMeanWeight, funext e, (H _ (sub_pos.2 h)).tsum_eq, mul_add, ofReal_zero, zero_mul, sub_zero, mul_div_cancel₀ _ n]
  rfl

theorem eventually_eq_of_integral_residues {g : Pl ℚ → ℂ} (b : Bd g) {m n : ℝ → ℕ} (h : ∀ y, Residue g (2 * y) (m y - n y)) : ∀ᶠ y in cofinite, m y = n y := by
  by_contra c
  let e := Set.Infinite.natEmbedding _ c
  obtain ⟨⟨M, hM⟩, api, -⟩ := s_lim ℚ
  let η : ℕ → Pl ℚ → ℂ := fun j v => exp ((-(2 * e j) * Real.log (pnorm v) : ℝ) * I)
  have n1 : ∀ j v, ‖η j v‖ = 1 := fun j v => norm_exp_ofReal_mul_I _
  have u : IsUnimodularCuspidalOff ∅ (SatakeSystemBackground.one : Sys ℚ) := ⟨(allFieldsUnramifiedCharacterRules_holds ℚ).one, by simp [SatakeSystemBackground.one]⟩
  have o : Orth η := ⟨⟨1, fun j => .of_forall fun v => (n1 j v).le⟩, fun i => (Set.finite_singleton i).subset fun j hj => by_contra fun ne => hj <| by
    have := mean_of_residue ((s_rankin ℚ ∅ _ _ u u).1 (2 * e i - 2 * e j)).twist
    rw [ite_eq_right fun z => ne (e.injective (Subtype.ext (by linarith)))] at this
    rw [HasMeanInnerProduct]
    convert this using 2 with v
    simp only [η, ← exp_conj, ← exp_add, tr, SatakeSystemBackground.one, Multiset.sum_singleton, map_one, mul_one, map_mul, conj_ofReal, conj_I]
    push_cast
    ring_nf⟩
  obtain ⟨j, hj⟩ := ((s_null ℚ M η g (api M hM) o b).norm.eventually_lt_const (by simp : _ < (1 : ℝ))).exists
  rw [(api M hM).mn (η j * g) _ (b.imp fun C hC v => by rw [Pi.mul_apply, norm_mul, n1, one_mul]; exact hC v) (mean_of_residue (h (e j)).twist)] at hj
  refine (e j).2 ?_
  rw [← Int.cast_natCast, ← Int.cast_natCast (n _), ← Int.cast_sub, norm_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, abs_lt] at hj
  show m _ = n _
  omega

end GeneralLinearForms.Cyclic.Line
