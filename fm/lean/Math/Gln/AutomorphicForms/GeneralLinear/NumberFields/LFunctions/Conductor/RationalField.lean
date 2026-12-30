import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.RationalCaseFromSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.ExplicitFormula
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Zeros
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.InertiaCosetMeans
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRootsTwistInduction

open NumberField Filter Complex MeasureTheory Topology RamanujanSelberg
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms LanglandsGroupTheory
open Automorphic (IsChar)

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial ch Sys)
open GeneralLinearForms.LanglandsGroupStatements (primeDegreeK)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
namespace condQ
variable {p : Nat.Primes}

theorem ps_down (j : ℕ+) : ps j (down (ch 1 : Sys ℚ) p) = 1 := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  have h1 : {v : Pl ℚ | ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal} = {e p} := Set.eq_singleton_iff_unique_mem.2 ⟨((he p).2 p).1.2 dvd_rfl, fun v hv => by
    obtain ⟨l, rfl⟩ := e.surjective v
    exact congrArg e (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l.2 p.2).1 (((he l).2 p).1.1 hv)))⟩
  have h2 : primeDegreeK (e p) = 1 := by rw [primeDegreeK, (he p).1, ArithmeticFunction.cardFactors_apply_prime p.2]
  have := LocalRootsTwistInduction.localSum_induced_eq (ch 1 : Sys ℚ) p j
  simp only [sm, down, h1, h2, finsum_mem_singleton] at this ⊢
  simpa [ch, ps] using this

theorem congr {F G : LG p → ℂ} (h : ∀ g, WeilGroup.deg g.1 = 0 → F g = G g) : mass0 F = mass0 G :=
  setLIntegral_congr_fun ((isOpen_discrete {0}).preimage (Weil.Numbers.continuous_deg.comp continuous_fst)).measurableSet fun g hg => by
    rw [h g hg, h 1 rfl]

theorem add {F G : LG p → ℂ} {d e} (hF : IsChar d F) (hG : IsChar e G) : mass0 (F + G) = mass0 F + mass0 G := by
  have k {F : LG p → ℂ} {d} (h : IsChar d F) (g) : 0 ≤ (F 1 - F g).re := by simpa [h.map_one] using (re_le_norm _).trans (h.norm_le g)
  have := hF.continuous
  rw [mass0, mass0, mass0, ← lintegral_add_left (Continuous.measurable (by fun_prop)).ennreal_ofReal]
  congr; ext g
  rw [← ENNReal.ofReal_add (k hF g) (k hG g)]; simp; ring_nf

end condQ
open condQ

theorem rationalConductorFormulaStep_holds : RationalConductorFormulaStep := by
  intro api cod mass atom zeta xi Z θ ι j κ S W
  choose X XT X1 XF using fun p : Nat.Primes => @s_one p ⟨p.2⟩
  choose Φ hΦ using fun p : Nat.Primes => @Local.deg_surjective p ⟨p.2⟩ 1
  have loc {d} {φ : Z → ℂ} (h : IsChar d φ) (p) : IsChar d fun g => φ (j p g) := h.comp (j p).toMonoidHom (j p).continuous
  have chr (ρ : URep Z) : IsChar ρ.dim ρ.char := by
    let := ρ.fintype; let := ρ.dec
    exact Automorphic.isChar_trace ρ.hom ρ.continuous ρ.mem_unitary
  let A (f : Z → ℂ) (β) (N : ℝ) : Prop := ∃ μ ε, HasRationalFunctionalEquation β μ N ε ∧ FiniteCoverTheory.HasShifts (fun w => f (ι w)) μ ∧ ∃ φ : C(Z, ℂ), ⇑φ = f ∧ ∀ p (k : ℕ+), (X p).E k (φ.comp (j p)) = ps k (β p)
  have urep (ρ : URep Z) : ∃ β N, ∃ n : ℝ → ℕ, A ρ.char β N ∧ B.Spec S ρ.char n ∧ (Summable fun γ => (n γ : ℝ) / (1 + γ ^ 2)) ∧ (∀ σ ≥ (2 : ℝ), Summable fun γ => n γ * lk σ γ) ∧
      Tendsto (fun σ : ℝ => (∑' γ, n γ * lk σ γ) - ρ.dim * Real.log (σ / (2 * Real.pi))) atTop (𝓝 (Real.log N)) := by
    let := ρ.fintype; let := ρ.dec
    let χ : C(Z, ℂ) := ⟨ρ.char, ρ.continuous_char⟩
    obtain ⟨b, r, n, hb, hr, -, fo, sp⟩ := B.s_obeys Z κ S W.crossing ρ
    obtain ⟨μ, hμ⟩ := FiniteCoverTheory.exists_hasShifts (ContinuousMonoidHom.comp ⟨ρ.hom.codRestrict _ ρ.mem_unitary, ρ.continuous.subtype_mk _⟩ ι)
    choose M hM using fun p => FiniteCoverTheory.Infinity.exists_factor ρ (j p) (hΦ p)
    choose β b1 b2 b3 using fun p : Nat.Primes => B.s_roots p _ _ _ (loc (chr ρ) p) (hM p)
    have fa := fun p => (W.terms ρ b hb).2 p _ (hM p)
    obtain ⟨N, ε, ok, h⟩ := xi b ρ.dim r n μ β fo hr ((W.terms ρ b hb).1 _ hμ.factorOf)
      ⟨by have := B.card_shifts hμ; simp only [map_one, OneMemClass.coe_one, Matrix.trace_one] at this; exact_mod_cast this.symm, hμ.re_nonneg⟩
      (fun p => ⟨b1 p, b2 p⟩) fun p s hs => (fa p s hs).symm.trans (b3 p s hs)
    refine ⟨β, N, n, ⟨μ, ε, ok, hμ, χ, rfl, fun p k => ?_⟩, sp, h⟩
    obtain ⟨A, B, h1, h2, h3⟩ := XF p (χ.comp (j p)) (M p) (hM p)
    have t := @OnePrime.terms_eq p p.2 (fun j => b (j * Real.log p)) _ fun _ => hb.2 _
    rw [h3, ← t (fun z hz => (h1 z hz).2) (fun s hs => (fa p s hs).symm.trans (h2 s hs)),
      t (A := β p) (B := 0) (fun z hz => (b2 p z (by simpa using hz)).2) fun s hs => ((fa p s hs).symm.trans (b3 p s hs)).trans (by simp [eulerFactorPolynomial])]
    simp [ps]
  have nz {β μ N ε} (h : HasRationalFunctionalEquation β μ N ε) (p) : 0 ∉ β p := fun z => (h.roots.choose_spec p).2 0 z |>.1 rfl
  obtain ⟨β₁, N₁, n₁, ⟨μ₁, ε₁, e₁, -, φ₁, rφ, t₁⟩, sp₁, s₁, l₁, T₁⟩ := urep (.one Z)
  obtain rfl : N₁ = 1 := by
    obtain ⟨μ, ε, h⟩ := zeta ℚ
    have h := (api.down ℚ _ _ _ _ h.roots).1 h
    obtain rfl : φ₁ = 1 := ContinuousMap.ext fun z => by rw [rφ, URep.one_char]; rfl
    simpa [Rat.numberField_discr] using (api.uniq e₁ h (.of_forall fun p => vandermonde_moment_uniqueness.2 _ _ (by simp [nz e₁, nz h]) fun k hk =>
      ((t₁ p ⟨k, hk⟩).symm.trans (X1 p _)).trans (ps_down ⟨k, hk⟩).symm)).2.2.1
  rw [URep.one_char] at sp₁
  rw [show (URep.one Z).dim = 1 from rfl] at T₁
  let P (f : Z → ℂ) : Prop := (∃ d, IsChar d f) ∧ (∑' p, mass0 fun g => f (j p g)) ≠ ⊤ ∧ ∃ β, A f β (Real.exp (∑' p, mass0 fun g => f (j p g)).toReal)
  have zero : P 0 := ⟨⟨0, by simpa [Pi.zero_def] using Automorphic.isChar_const (G := Z) 0⟩, by simp [mass0], 0, 0, 1, by simpa [mass0] using api.zero, .zero, 0, rfl, by simp [ps]⟩
  have sum (f g) : P f → P g → P (f + g) := by
    rintro ⟨⟨d, hf⟩, f1, β, μ, ε, f2, f3, f, rfl, f4⟩ ⟨⟨e, hg⟩, g1, β', μ', ε', g2, g3, g, rfl, g4⟩
    have c : (∑' p, mass0 fun x => (⇑f + ⇑g) (j p x)) = _ := (tsum_congr fun p => add (loc hf p) (loc hg p)).trans ENNReal.tsum_add
    refine ⟨⟨_, hf.add hg⟩, c ▸ ENNReal.add_ne_top.2 ⟨f1, g1⟩, β + β', _, ε * ε', ?_, f3.add g3, f + g, rfl, fun p k => ?_⟩
    · rw [c, ENNReal.toReal_add f1 g1, Real.exp_add]; exact api.add f2 g2
    · rw [ContinuousMap.add_comp, map_add, f4, g4]; simp [ps]
  have irr (ρ : URep Z) (i : ρ.Irreducible) : P ρ.char := by
    obtain ⟨β, N, n, a, sp, s, l, T⟩ := urep ρ
    obtain ⟨c, m, du, e⟩ := W.cross _ ⟨ρ, i, rfl⟩
    have ab := ((s₁.mul_left (ρ.dim : ℝ)).sub s).abs
    obtain ⟨fin, lim⟩ := atom (fun γ => ρ.dim * n₁ γ - n γ) c m (ab.congr fun γ => by
      rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (a := 1 + γ ^ 2) (by positivity)]) fun η d k => ⟨(du η d k).1, by
        have d' := B.zeros.smooth d 0
        have k' := B.zeros.compact k 0
        have u := ((SlidingFunctions.Consequences.hasSum_character S one_mem_irr d' k').mul_left (ρ.dim : ℝ)).sub (SlidingFunctions.Consequences.hasSum_character S ⟨ρ, i, rfl⟩ d' k')
        have v := ((sp₁ _ d' k').2.mul_left (ρ.dim : ℝ)).sub (sp _ d' k').2
        have w := (du η d k).2
        simp only [← B.zeros.re_transform d k 0, add_zero, sub_mul, mul_assoc, ρ.char_one, natCast_re] at u v w ⊢
        rwa [w.unique u]⟩
    have : Real.log N = (m {0}).toReal := by
      have := tendsto_nhds_unique_of_eventuallyEq ((T₁.const_mul (ρ.dim : ℝ)).sub T) lim ((eventually_ge_atTop 2).mono fun σ h => by
        simp only [sub_mul, mul_assoc, ((l₁ σ h).mul_left _).tsum_sub (l σ h), tsum_mul_left]; push_cast; ring)
      simpa using this
    refine ⟨⟨_, chr ρ⟩, e ▸ fin, β, ?_⟩
    rwa [← e, ← this, Real.exp_log a.choose_spec.choose_spec.1.pos]
  have twist (f) (τ : ℝ) : P f → P fun z => exp (τ * Z.pos z * I) * f z := by
    rintro ⟨⟨d, hf⟩, f1, β, μ, ε, f2, f3, f, rfl, f4⟩
    have cp := Z.continuous_pos
    have hw : IsChar 1 fun z => exp (τ * Z.pos z * I) := Automorphic.isChar_one_iff.2 ⟨by fun_prop, fun z => by rw [← norm_exp_ofReal_mul_I (τ * Z.pos z)]; simp,
      fun a b => by rw [Z.pos_mul, ← exp_add]; congr 1; push_cast; ring⟩
    have c : (∑' p, mass0 fun x => exp (τ * Z.pos (j p x) * I) * f (j p x)) = ∑' p, mass0 fun x => f (j p x) := tsum_congr fun p => condQ.congr fun g h => by simp [W.pos, h]
    refine ⟨⟨_, hw.mul hf⟩, c ▸ f1, _, _, _, c ▸ api.twist τ f2, by simpa only [W.real] using f3.shift τ, ⟨_, hw.continuous⟩ * f, rfl, fun p k => ?_⟩
    trans (((p : ℕ) : ℂ) ^ (τ * I)) ^ (k : ℕ) * (X p).E k (f.comp (j p))
    · refine (X p).smul fun g hg => congrArg (· * f (j p g)) ?_
      rw [XT] at hg
      show exp (τ * Z.pos (j p g) * I) = _
      rw [W.pos, hg, cpow_def_of_ne_zero (by exact_mod_cast p.2.ne_zero), ← exp_nat_mul]
      congr 1; push_cast; ring
    · simp only [f4, ps, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_left]
  intro d φ hφ
  obtain ⟨π, cπ, eπ⟩ := Automorphic.isChar_iff.1 hφ
  obtain ⟨-, -, β, μ, ε, h1, h2, φ, rfl, h3⟩ : P φ := funext eπ ▸ FiniteCoverTheory.Completion.induct_twists (P := P) ⟨π, cπ⟩ zero sum fun ρ τ => twist _ τ (by
    obtain ⟨_, _, σ, hσ, e⟩ := ρ.char_eq_sum
    exact e ▸ Finset.sum_induction _ P sum zero fun k _ => irr _ (hσ k))
  have me p : Means (fun g => φ (j p g)) (β p) := s_mean p _ (XF p) (φ.comp (j p)) d _ (loc hφ p) (nz h1 p) (h3 p)
  have ma p := (mass p d _ _ (loc hφ p) (me p)).2
  set a := fun p : Nat.Primes => artin (WeilGroup.inertia p) (fun g => φ (j p g)) (β p)
  have lp (p : Nat.Primes) : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
  have a0 p : 0 ≤ a p := add_nonneg (by simpa [hφ.map_one] using (ma p).1) (integral_nonneg (cod p _ d _ Local.Fields.inertial_top
    ((loc hφ p).comp ((MonoidHom.inl _ _).comp (Subgroup.subtype _)) (continuous_subtype_val.prodMk continuous_const))).1)
  have fin : a.support.Finite := (W.large _ ⟨π, cπ⟩ (FiniteCoverTheory.Join.lie_unitary d)).mono fun p h => by
    have := (ma p).2.symm.trans (condQ.congr (G := fun _ => φ 1) fun g hg => by rw [← eπ, ← eπ, map_one]; exact congrArg (fun x => x.val.trace) (h.1 g hg))
    exact (nonpos_of_mul_nonpos_left (by simpa [mass0] using this) (lp p)).antisymm (a0 p)
  refine ⟨β, μ, ε, .ofSupportFinite a fin, ?_, h2, fun p => ⟨me p, rfl⟩⟩
  convert h1
  simp only [fun p => (ma p).2]
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, tsum_eq_sum (s := fin.toFinset) fun p h => by simp [show artin _ _ _ = 0 by simpa using h], Real.exp_sum]
  exact Finset.prod_congr rfl fun p _ => by
    rw [ENNReal.toReal_ofReal (mul_nonneg (a0 p) (lp p).le), mul_comm]
    exact Real.rpow_def_of_pos (by exact_mod_cast p.2.pos) _

end GeneralLinearForms.EpsilonFactors₂
