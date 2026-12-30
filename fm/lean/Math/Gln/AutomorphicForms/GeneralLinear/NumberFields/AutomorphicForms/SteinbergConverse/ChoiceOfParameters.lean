import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top
namespace ParameterChoice
lemma pick {n δ d m s lq ll : ℝ} (lc : ℝ) (hn : 1 ≤ n) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 ≤ d) (hs : 0 ≤ s) (hm : 0 < m) (hq : 0 < lq) (hl : 0 < ll)
    (h : 4 * d * (s + 4) / m ≤ δ / (16 * n)) : ∃ x₀ ≥ (0 : ℝ), ∀ x ≥ x₀, ∃ j t : ℕ, j * lq * n ≤ (1 - δ / 8) * x ∧ 4 * (s + 4) * x ≤ t * ll ∧
      lc + ll * (d * t / m) - j * lq < (1 - δ / 4) * -x / n := by
  have w : 0 < δ / (16 * n) := by positivity
  refine ⟨|lc + ll * d / m + lq| / (δ / (16 * n)), by positivity, fun x hx => ?_⟩
  have x0 : 0 ≤ x := le_trans (by positivity) hx
  have e0 := (le_abs_self _).trans ((div_le_iff₀ w).1 hx)
  have p : 0 ≤ (1 - δ / 8) * x := mul_nonneg (by linarith) x0
  refine ⟨⌊(1 - δ / 8) * x / n / lq⌋₊, ⌈4 * (s + 4) * x / ll⌉₊, ?_, (div_le_iff₀ hl).1 (Nat.le_ceil _), ?_⟩
  · exact (le_div_iff₀ (by linarith)).1 ((le_div_iff₀ hq).1 (Nat.floor_le (by positivity)))
  · have a := (div_lt_iff₀ hq).1 (Nat.lt_floor_add_one ((1 - δ / 8) * x / n / lq))
    have b : (⌈4 * (s + 4) * x / ll⌉₊ : ℝ) ≤ _ := (Nat.ceil_lt_add_one (by positivity)).le
    have c : ll * (d * ⌈4 * (s + 4) * x / ll⌉₊ / m) ≤ ll * (d * (4 * (s + 4) * x / ll + 1) / m) := by gcongr
    have c' : ll * (d * (4 * (s + 4) * x / ll + 1) / m) = 4 * d * (s + 4) / m * x + ll * d / m := by field_simp
    have f := mul_le_mul_of_nonneg_right h x0
    have g : (1 - δ / 4) * -x / n = 2 * (x * (δ / (16 * n))) - (1 - δ / 8) * x / n := by field_simp; ring
    nlinarith
end ParameterChoice

theorem s_thick (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (ht : St_ht k) (kern : St_kern k) (loc : St_loc k) (seed : St_seed k) (zeta : St_zeta k)
    (whit : SteinbergWhittaker k) (hV : St_V k) (key : St_key k) : ConverseThickness k := by
  intro n hn
  obtain ⟨s, key⟩ := key n hn
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (256 * Module.finrank ℚ k * n ^ 3 * (s + 4) + n + 2) := ⟨_, rfl⟩
  have h : n + 1 < m := by omega
  have ev : Even m := hm ▸ even_two_mul _
  refine ⟨m, h, fun D hD => ?_⟩
  have sm : ∀ᶠ ε : ℝ in 𝓝[>] 0, (m + 2) * ε ≤ 1 / 4 := mem_nhdsWithin_of_mem_nhds
    (((by fun_prop : Continuous fun ε : ℝ => (m + 2) * ε).tendsto' 0 0 (by simp)).eventually (eventually_le_nhds (by norm_num)))
  obtain ⟨ε, ⟨key, ⟨β, hβ⟩, f, hf⟩, sm, pos⟩ := (((key m h ev (by omega)).and (seed m)).and (sm.and self_mem_nhdsWithin)).exists
  obtain ⟨κ, hκ⟩ := kern n hn m h D ε pos
  obtain ⟨F, μ, Λ, M, hl⟩ := loc n m D ev (by omega)
  obtain ⟨ζ, hζ⟩ := zeta ε pos
  let X : ConverseChoices D h ε := ⟨κ, β, f, ζ, F, μ, Λ, M, ⟨pos, sm⟩, hκ, hl, hβ, hf, hζ⟩
  obtain ⟨v1, v2, v3⟩ := hV n m h D.S D.sys ε ζ X.E (whit n m h D ε X) hζ
  refine ⟨X.V, ⟨hn, fun v hv => ⟨by simp [Data.sys], fun z hz => ?_⟩⟩, v1, v2, v3, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    simp [D.norm, hv]
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have d0 : 0 < dl n := by unfold dl; positivity
  have d1 : dl n ≤ 1 := by unfold dl; rw [div_le_one (by positivity)]; nlinarith
  obtain ⟨C, C0, hC⟩ := key D X hD (dl n / 8) (by positivity) (s + 2)
  obtain ⟨C₁, B, hB⟩ := v1.2.2.2
  obtain ⟨_, -, he⟩ := ht.main n hn
  have q1 : 1 < q D.u := lt_of_lt_of_le one_lt_two ((numberFieldPlaces_residueCard_holds k).1 D.u)
  have l1 : (1 : ℝ) < D.ℓ := by exact_mod_cast lt_of_lt_of_le (by norm_num) D.big.1
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨x₀, x0, hx⟩ := ParameterChoice.pick (d := Module.finrank ℚ k) (s := s) (Real.log C) n1 d0 d1 (by positivity) (by positivity) m0 (Real.log_pos q1) (Real.log_pos l1) (by
    rw [dl, div_div, div_le_div_iff₀ m0 (by positivity), hm]; push_cast; nlinarith)
  obtain ⟨ϖ, hϖ⟩ := D.u.valuedAdicCompletion_surjective k (WithZero.exp (-1 : ℤ))
  have nϖ : ‖ϖ‖ = Real.exp (-Real.log (q D.u)) := by
    rw [(((adelic_analysis_basis_statement k).nrm D.u ϖ).2.1 1).1 hϖ, Real.exp_neg, Real.exp_log (by linarith)]; simp
  refine ⟨max (2 * C) (|C₁| * Real.exp ((|B| + 2) * x₀)), fun g g0 hg => ?_⟩
  rcases le_total x₀ (-lnd g) with c | c
  · obtain ⟨j, t, a1, a2, a3⟩ := hx _ c
    have nτ : ‖ϖ ^ j‖ = Real.exp (-(j * Real.log (q D.u))) := by rw [norm_pow, nϖ, ← Real.exp_nat_mul]; simp
    have r0 : lnd g / n ≤ (1 - dl n / 4) * lnd g / n ∧ (1 - dl n / 4) * lnd g / n ≤ 0 :=
      ⟨div_le_div_of_nonneg_right (by nlinarith) (by linarith), div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)⟩
    have hh : Grand.Cusp.height g ≤ Real.exp (-lnd g) :=
      (he g 1 one_ne_zero).2.2.2.2.2.2 g0 fun ξ => (Real.exp_le_exp.2 r0.1).trans (hg ξ)
    have h0 : 0 ≤ Grand.Cusp.height g := zero_le_one.trans (le_max_left _ _)
    refine (hC g t (ϖ ^ j) _ g0 (Real.exp_le_one_iff.2 r0.2) hg ?_ ?_ ?_).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · rw [nτ]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg j.cast_nonneg (Real.log_pos q1).le))
    · rw [nτ, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith)
    · rw [nτ, Real.rpow_def_of_pos (by linarith), ← Real.exp_log C0, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_lt_exp.2 (by simpa [sub_eq_add_neg] using a3)
    · rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
      have b : Real.exp (-2 * lnd g + Real.log D.ℓ * (-t / 4)) ≤ Real.exp ((s + 2) * lnd g) := Real.exp_le_exp.2 (by linarith)
      calc _ ≤ C * Real.exp (-lnd g) ^ s * (Real.exp ((s + 2) * lnd g) + Real.exp ((s + 2) * lnd g)) := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul, show 2 * lnd g = s * -lnd g + (s + 2) * lnd g by ring, Real.exp_add]; ring
  · refine (hB g).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    nlinarith [le_abs_self B, abs_nonneg B]

end GeneralLinearForms.Steinberg
