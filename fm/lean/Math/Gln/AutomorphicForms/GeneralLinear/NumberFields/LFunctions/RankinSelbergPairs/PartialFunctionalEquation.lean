import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalEquationAnalysis

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs.Equation
open GeneralLinearForms.LanglandsGroupStatements hiding st st_diff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.SelbergMembership_one (st st_diff st_ne invGammaProd_differentiable invGammaProd_ne_zero_of_re_pos)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu IsTrivialAtInfinityAndOn₂)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {S : Finset (Pl K)} {a : Sys K}

theorem partial_ne {n : ℕ} (u : ∀ v ∉ S, (a v).card ≤ n ∧ ∀ z ∈ a v, ‖z‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) : partialL S a s ≠ 0 := by
  have q2 := (numberFieldPlaces_residueCard_holds K).1
  have := tprod_one_add_ne_zero_of_summable (f := fun v : {v // v ∉ S} => (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹ - 1) (fun v => by
    simpa using G.prod_eulerFactor_ne_zero (S := {v.1}) (a := a) (by simpa using (u _ v.2).2) (one_pos.trans hs)) (.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
    (((number_field_places_second_quadratic_statement K s.re hs).subtype _).mul_left (4 ^ n)))
  · simpa [partialL] using this
  refine (G.eul_bd _ (u _ v.2).2 ?_).trans ?_
  · rw [norm_residueCardCpow]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [q2 v]) (by linarith : -s.re ≤ -1)).trans ?_
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le two_pos (q2 v)
  · rw [norm_residueCardCpow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (u _ v.2).1) (norm_residueCardCpow (v := v.1) s ▸ norm_nonneg _)

theorem cp {y : ℝ} (hy : 0 < y) (w : ℂ) : (y : ℂ) ^ w = exp (Real.log y * w) := by rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hy.ne'), ofReal_log hy.le]

theorem base_pos (Y : RealIsobaricSum K) (D : (Ad K)ˣ) (v : Pl K) : 0 < q v ^ EpsilonFactors₂.cond Y v * ‖pv v D.val‖ ^ Y.rank :=
  mul_pos (zpow_pos (one_pos.trans one_lt_q) _) (pow_pos (norm_pos_iff.2 (D.isUnit.map (pv v)).ne_zero) _)
theorem epsilon_diff (Y : RealIsobaricSum K) (D : (Ad K)ˣ) (v : Pl K) : Differentiable ℂ (epsilon Y D v) :=
  ((differentiable_id.const_sub _).const_cpow (.inl (ofReal_ne_zero.2 (base_pos Y D v).ne'))).const_mul _

structure Partial (S : Finset (Pl K)) (D : (Ad K)ˣ) (C : ℂ → ℂ) (Y : RealIsobaricSum K) (γ p : Sys K) (μ : Multiset ℂ) (k : ℤ) (H P : ℂ → ℂ) : Prop where
  dH : Differentiable ℂ H
  dP : Differentiable ℂ P
  shifts : ∀ x ∈ μ, 0 ≤ x.re
  sum : μ.sum.re = k
  roots : ∀ u, ∀ z ∈ lr γ u, ‖z‖ ≤ 1
  eps : ∀ u ∈ S, ∀ s, epsilon Y D u s ≠ 0
  ne : ∀ s : ℂ, 1 < s.re → partialL S p s ≠ 0 ∧ P s ≠ 0
  left : ∀ s : ℂ, 2 < s.re → P s * partialL S p s = H s * ig μ s * ∏ u ∈ S, eulerFactorPolynomial (lr γ u) (qs u s)
  right : ∀ s : ℂ, s.re < -1 → P s * partialL S (fun u => (p u).map conj) (1 - s) * (I ^ k * C s * ∏ u ∈ S, epsilon Y D u s) = H s * st (ig μ) s * ∏ u ∈ S, EpsilonFactors₂.eul' u (lr γ u) (qs u s)

theorem exists_partial (hA : EpsilonFactors₂.All K) (hP : EpsilonFactors₂.Product K) {D} (hD : IsDif D) (hS : IsUnramifiedCharacterOff (1 : K) S) (r : ℕ) : ∃ C : ℂ → ℂ, (∀ s, C s ≠ 0) ∧
    ∀ Y γ p, Has Y γ → Y.rank = r → (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (p u)) → ∃ μ k H P, Partial S D C Y γ p μ k H P := by
  refine ⟨fun s => I ^ (-(r * InfinitePlace.nrComplexPlaces K : ℤ)) * exp ((r * Real.log |(discr K : ℝ)| - ∑ u ∈ S, r * Real.log ‖pv u D.val‖ : ℝ) * (1 / 2 - s)),
    fun s => mul_ne_zero (zpow_ne_zero _ I_ne_zero) (exp_ne_zero _), fun Y γ p hY hr hp => ?_⟩
  subst hr
  obtain ⟨-, ⟨μ, N, ε, E⟩, h⟩ := hP Y γ hY
  obtain ⟨k, hk, hN, hε⟩ := h μ N ε E
  obtain ⟨d, hd, -⟩ := hA.2.1.dif
  have off : ∀ u ∉ S, EpsilonFactors₂.cond Y u = 0 ∧ EpsilonFactors₂.root Y u = 1 := fun u hu => by
    obtain ⟨b, hb, -⟩ := hp u hu
    have d0 : d u = 0 := by
      have := (hS.2 D hD u hu).trans (hd D hD u)
      rw [map_one, map_one, norm_one] at this
      by_contra n
      exact (one_lt_pow₀ one_lt_q n).ne this
    have e i := hA.2.2.1 (Y.f i) u (b i) d (hY.2.mono fun w ⟨b, hb, _⟩ => ⟨b i, hb i⟩) (hb i) hd
    simp [EpsilonFactors₂.cond, EpsilonFactors₂.root, e, d0]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) fun u hu => by_contra fun n => hu (by simp [off u n])] at hN hε
  have lp : ∀ u ∉ S, lr γ u = p u := fun u hu => (hA.1.2.1.sat Y γ hY).2 u _ (hp u hu)
  obtain ⟨B, hB⟩ := E.roots
  have bd : ∀ v ∉ S, (p v).card ≤ B ∧ ∀ z ∈ p v, ‖z‖ ≤ 1 := fun u hu => lp u hu ▸ ⟨(hB u).1, fun z hz => ((hB u).2 z hz).2⟩
  obtain ⟨T, Λ, dΛ, fe, hΛ⟩ := E.out
  have N0 := E.pos
  set P := fun s : ℂ => (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod with hPd
  have P0 : ∀ s : ℂ, 1 < s.re → P s ≠ 0 := fun s hs => Multiset.prod_ne_zero fun z => by
    obtain ⟨τ, -, e⟩ := Multiset.mem_map.1 z
    rcases mul_eq_zero.1 e with e | e <;> have := congrArg re e <;> simp at this <;> linarith
  have L : ∀ s : ℂ, 2 < s.re → P s * partialL S p s = Λ s / (N : ℂ) ^ (s / 2) * ig μ s * ∏ u ∈ S, eulerFactorPolynomial (lr γ u) (qs u s) := fun s hs => by
    have p1 : HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (lr γ v) (qs v.1 s))⁻¹) (partialL S p s) := by
      convert (G.conv bd (one_lt_two.trans hs)).hasProd using 4 with v
      exacts [lp _ v.2, rfl]
    have p2 := (S.hasProd fun v => (eulerFactorPolynomial (lr γ v) (qs v s))⁻¹).mul_compl (s := (S : Set (Pl K))) p1
    have e := p2.unique (hΛ s hs)
    have n := G.prod_eulerFactor_ne_zero (S := S) (a := lr γ) (fun u _ z hz => ((hB u).2 z hz).2) (two_pos.trans hs)
    have := P0 s (one_lt_two.trans hs)
    have := G.pow_ne N0 (s / 2)
    rw [Finset.prod_inv_distrib, inv_mul_eq_iff_eq_mul₀ n] at e
    rw [e]
    change P s * (_ * (_ / (_ * P s))) = _
    field_simp
  refine ⟨μ, k, fun s => Λ s / (N : ℂ) ^ (s / 2), P, dΛ.div (G.pow_diff N0) fun s => G.pow_ne N0 _, G.dprod T (fun (τ : ℝ) s => (s - τ * I) * (s - 1 - τ * I)) fun _ => by fun_prop,
    E.shifts, hk, fun u z hz => ((hB u).2 z hz).2, fun u hu s => mul_ne_zero (fun z => ?_) (G.pow_ne (base_pos Y D u) _), fun s hs => ⟨partial_ne bd hs, P0 s hs⟩, L, fun s hs => ?_⟩
  · simpa [hε, Finset.prod_eq_zero hu z] using E.norm
  have e := congrArg conj (L (1 - conj s) (by simp; linarith))
  have e1 : conj (P (1 - conj s)) = P s := by
    simp only [hPd, map_multiset_prod, Multiset.map_map]
    congr 2; ext τ; simp; ring
  have e2 : conj (partialL S p (1 - conj s)) = partialL S (fun u => (p u).map conj) (1 - s) := by
    rw [partialL, (G.conv bd (s := 1 - conj s) (by simp; linarith)).map_tprod (starRingEnd ℂ) continuous_conj]
    refine tprod_congr fun u => ?_
    rw [map_inv₀, ← EpsilonFactors₂.Loc.eul_conj, ← EpsilonFactors₂.Loc.residueCpow_conj]; simp
  have e3 : I ^ k * (I ^ (-(Y.rank * InfinitePlace.nrComplexPlaces K : ℤ)) * exp ((Y.rank * Real.log |(discr K : ℝ)| - ∑ u ∈ S, Y.rank * Real.log ‖pv u D.val‖ : ℝ) * (1 / 2 - s))) *
      ∏ u ∈ S, epsilon Y D u s = ε * exp (Real.log N * (1 / 2 - s)) := by
    have l : Real.log N = (Y.rank * Real.log |(discr K : ℝ)| - ∑ u ∈ S, Y.rank * Real.log ‖pv u D.val‖) + ∑ u ∈ S, Real.log (q u ^ EpsilonFactors₂.cond Y u * ‖pv u D.val‖ ^ Y.rank) := by
      have z (u : Pl K) : q u ^ EpsilonFactors₂.cond Y u ≠ 0 := (zpow_pos (one_pos.trans one_lt_q) _).ne'
      rw [hN, Real.log_mul (by simp [discr_ne_zero]) (Finset.prod_ne_zero_iff.2 fun u _ => z u), Real.log_pow, Real.log_prod fun u _ => z u,
        Finset.sum_congr rfl fun u _ => Real.log_mul (z u) (pow_ne_zero _ (norm_ne_zero_iff.2 (D.isUnit.map (pv u)).ne_zero)), Finset.sum_add_distrib]
      simp only [Real.log_pow]; ring
    simp only [epsilon, cp (base_pos Y D _)]
    rw [l, hε, Finset.prod_mul_distrib, ← exp_sum, ← Finset.sum_mul, ofReal_add, add_mul, exp_add, sub_eq_add_neg k, zpow_add₀ I_ne_zero, ofReal_sum S fun u => Real.log (_ * _)]
    ring
  simp only [map_mul, map_div₀, map_prod, e1, e2, EpsilonFactors₂.Loc.conj_euler_residueCpow_reflect, cp N0, ← Complex.exp_conj, conj_ofReal, map_sub, map_one, conj_conj, map_ofNat] at e
  rw [e, e3, fe s, cp N0, st, show Real.log N * (1 / 2 - s) = Real.log N * ((1 - s) / 2) - Real.log N * (s / 2) by ring, exp_sub]
  field_simp

end GeneralLinearForms.Pairs.Equation
