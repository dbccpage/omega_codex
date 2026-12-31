import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InducedSystem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open Module (finrank)
open Automorphic (IsChar ind)
open GeneralLinearForms.EpsilonFactors₂ MeasureTheory
namespace Tensor

theorem disc {x y : ℂ} {n r : ℝ} (hx : ‖x‖ ≤ n) (hy : ‖y‖ ≤ r) : n * r - (x * y).re ≤ 2 * r * (n - x.re) + 2 * n * (r - y.re) := by
  have n0 := (norm_nonneg _).trans hx
  have r0 := (norm_nonneg _).trans hy
  have A := sub_nonneg.2 ((re_le_norm x).trans hx)
  have B := sub_nonneg.2 ((re_le_norm y).trans hy)
  have a := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have b := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [Complex.sq_norm, normSq_apply] at a b
  have a' : x.im ^ 2 ≤ 2 * n * (n - x.re) := by nlinarith [sq_nonneg (n - x.re)]
  have b' : y.im ^ 2 ≤ 2 * r * (r - y.re) := by nlinarith [sq_nonneg (r - y.re)]
  have c : x.im * y.im ≤ r * (n - x.re) + n * (r - y.re) := le_of_sq_le_sq (by
    nlinarith [mul_le_mul a' b' (sq_nonneg _) (by positivity), sq_nonneg (r * (n - x.re) - n * (r - y.re))]) (by positivity)
  rw [mul_re]
  nlinarith [mul_nonneg A B]

theorem cosets {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} [H.FiniteIndex] {φ ψ : H → ℂ} {n r : ℕ} (hφ : IsChar n φ) (hψ : IsChar r ψ) (z : G) :
    (ind (φ * ψ) 1 - ind (φ * ψ) z).re ≤ 2 * r * (ind φ 1 - ind φ z).re + 2 * n * (ind ψ 1 - ind ψ z).re := by
  have := Subgroup.fintypeQuotientOfFiniteIndex (H := H)
  have o (f : H → ℂ) : ind f 1 = ∑ _c : G ⧸ H, f 1 := by simp [ind, finsum_eq_sum_of_fintype, -Finset.sum_const]; rfl
  simp only [o]
  simp only [ind, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib, re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  simp only [Pi.mul_apply, hφ.map_one, hψ.map_one]
  split_ifs
  · simpa using disc (hφ.norm_le _) (hψ.norm_le _)
  · simpa using disc (x := 0) (y := 0) (n := n) (r := r) (by simp) (by simp)

variable {Z : Scene} {k : Type} [Field k] [NumberField k]
theorem key {φ} {γ : Sys k} {d N} (h : TraceMatchesFrobenius (Z.M.Fr k) φ γ) (c : IsChar d φ) (hN : HasCond k γ N) : ∃ a : Nat.Primes →₀ ℝ, N = (a.prod fun p x => ((p : ℕ) : ℝ) ^ x) ∧
    ∀ p, 0 ≤ a p ∧ (mass0 fun g => ind φ (Z.M.j p g)) = .ofReal (a p * Real.log p) ∧ Continuous fun g => ind φ (Z.M.j p g) := by
  obtain ⟨-, -, c, ψ, t, -, e⟩ := s_over Z k φ γ d h c
  obtain ⟨ι, cq⟩ := Z.cond
  obtain ⟨β, μ, ε, a, eq, -, ha⟩ := cq _ _ c
  choose _ _ _ w hw dn using CondK.above ℚ
  have cp := fun p => c.comp (Z.M.j p).toMonoidHom (Z.M.j p).continuous
  have ms := fun p => mass p _ _ _ (cp p) (ha p).1
  obtain rfl : down (lr (inductionToRat γ)) = β := funext fun p => (ms p).1 _ ((dn p _).1 ▸ e ▸ Z.M.means ℚ ψ _ t p _ (hw p))
  obtain ⟨μ', ε', x⟩ := hN
  refine ⟨a, (eqnApi.uniq ((eqnApi.down ℚ _ _ _ _ x.roots).1 x) eq .rfl).2.2.1, fun p => ⟨?_, (ha p).2 ▸ (ms p).2.2, (cp p).continuous⟩⟩
  obtain ⟨n, -⟩ := s_codim p _ _ _ ⟨QuaternionForms.Local.Fields.isOpen_inertia, le_rfl⟩ ((cp p).comp ((MonoidHom.inl _ _).comp (Subgroup.subtype _)) (continuous_subtype_val.prodMk continuous_const))
  rw [(ha p).2]
  exact add_nonneg (by simpa [c.map_one] using Nat.cast_le (α := ℝ).2 (ms p).2.1) (integral_nonneg n)

end Tensor
open Tensor

theorem s_tensor (Z : Scene) (k : Type) [Field k] [NumberField k] : St_tensor Z k := by
  intro n r γ γ' N N' N'' h h' cd c c' c''
  obtain ⟨φ, t⟩ := (Z.tied.rep k γ).1 h
  obtain ⟨ψ, t'⟩ := (Z.tied.rep k γ').1 h'
  obtain ⟨d, hd⟩ := t.1
  obtain ⟨e, he⟩ := t'.1
  obtain ⟨v, -, ⟨rfl, rfl⟩, rfl, rfl⟩ := ((Descent.degs k).inf.and_eventually (cd.and ((s_over Z k φ γ d t hd).2.1.and (s_over Z k ψ γ' e t' he).2.1))).exists
  generalize (γ v).card = n, (γ' v).card = r at hd he
  have t'' : TraceMatchesFrobenius (Z.M.Fr k) (φ * ψ) (pair γ γ') := ⟨⟨_, hd.mul he⟩, (t.2.and t'.2).mono fun v h u hu j => (congrArg₂ (· * ·) (h.1 u hu j) (h.2 u hu j)).trans (FunctorialLifts₂.powerSum_tensor₅ ..).symm⟩
  obtain ⟨a, rfl, ha⟩ := key t hd c
  obtain ⟨b, rfl, hb⟩ := key t' he c'
  obtain ⟨x, rfl, hx⟩ := key t'' (hd.mul he) c''
  have := Z.tied.index k
  have le (p : Nat.Primes) : x p ≤ a p * (2 * r : ℕ) + b p * (2 * n : ℕ) := by
    obtain ⟨a0, a1, a2⟩ := ha p
    obtain ⟨b0, b1, b2⟩ := hb p
    have l : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
    have : ENNReal.ofReal (x p * Real.log p) ≤ .ofReal (2 * r * (a p * Real.log p) + 2 * n * (b p * Real.log p)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 2 * r) (by positivity), ENNReal.ofReal_mul (p := 2 * n) (by positivity), ← a1, ← b1, ← (hx p).2.1, mass0, mass0, mass0,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left ((Continuous.measurable (by fun_prop)).ennreal_ofReal.const_mul _)]
      refine lintegral_mono fun g => ?_
      simp only [map_one]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_le_ofReal (cosets hd he _)).trans ENNReal.ofReal_add_le
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    push_cast
    exact le_of_mul_le_mul_right (by linarith) l
  have s (c : Nat.Primes →₀ ℝ) (h : c.support ⊆ a.support ∪ b.support ∪ x.support) := c.prod_of_support_subset h (fun p x => ((p : ℕ) : ℝ) ^ x) fun _ _ => Real.rpow_zero _
  rw [s a (by grind), s b (by grind), s x (by grind), ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p _ => ?_
  have p1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_le
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le p1 (le p)

end GeneralLinearForms.OneLevel
