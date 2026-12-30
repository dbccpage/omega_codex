import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Compactness
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
section
open NumberField Matrix Module MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FiniteTestFunction₂

theorem mul_le_mul_of_discrete_concave (f : ℕ → ℝ) (M : ℕ) (h0 : f 0 = 0)
    (hg : ∀ k, 1 ≤ k → k < M → f (k + 1) + f (k - 1) ≤ 2 * f k) : ∀ k ≤ M, (k : ℝ) * f M ≤ M * f k := by
  have s1 : ∀ k, k < M → (k : ℝ) * f (k + 1) ≤ (k + 1) * f k := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      have a := ih (by omega)
      have b := hg (k + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at b
      have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      push_cast
      nlinarith
  have s2 : ∀ k, 1 ≤ k → ∀ j, k ≤ j → j ≤ M → (k : ℝ) * f j ≤ j * f k := by
    intro k hk j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hj ih =>
      intro hM
      have a := ih (by omega)
      have b := s1 j (by omega)
      have jp : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have kp : (0 : ℝ) ≤ k := by positivity
      refine le_of_mul_le_mul_left ?_ jp
      push_cast
      have c := mul_le_mul_of_nonneg_left b kp
      have d := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
      nlinarith
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp [h0]
  · exact s2 k h M hk le_rfl

theorem eqP {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {D D' : DegF K V}
    {δ : V ≃ₗ[K] V} (h : Near D D' 0 δ) {k : ℕ} (hk : k ≤ finrank K V) : D'.p k = D.p k := by
  have := ((hn3 K V D D').2 0 δ le_rfl h).1 k hk
  rw [zero_mul] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem pol_nonneg (h : DegreeSupermodularNorthcott) (hN : 1 ≤ N) (x : AutomorphicRepresentationsGL.GA E (Fin N)) {k : ℕ} (hk : k ≤ N) : 0 ≤ pol h x k := by
  obtain ⟨a, b, -, -, g⟩ := hn1 E (Fin N → E) (adelicDegreeFunction h x)
  have fr : finrank E (Fin N → E) = N := Module.finrank_fin_fun E
  rw [fr] at b g
  have := mul_le_mul_of_discrete_concave (adelicDegreeFunction h x).p N a (fun k h1 h2 => by
    have := g k h1 h2
    unfold DegF.gap at this
    linarith) k hk
  rw [b] at this
  have Np : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (k : ℝ) / N * deg x ⊤ ≤ (adelicDegreeFunction h x).p k := by
    rw [div_mul_eq_mul_div, div_le_iff₀ Np]
    have e2 : (adelicDegreeFunction h x).deg ⊤ = deg x ⊤ := rfl
    rw [e2] at this
    linarith
  unfold pol
  linarith

theorem pol_bdd (h : DegreeSupermodularNorthcott) (hN : 1 ≤ N) {Q : Set (AutomorphicRepresentationsGL.GA E (Fin N))} (hQ : IsCompact Q) :
    ∃ C : ℝ, ∀ y ∈ Q, ∀ k ≤ N, pol h y k ≤ C := by
  obtain ⟨B, hB0, hB⟩ := Ch.lip_cpt deg1 (hQ.union hQ.inv)
  have fr : finrank E (Fin N → E) = N := Module.finrank_fin_fun E
  refine ⟨(∑ k ∈ Finset.range (N + 1), |pol h (1 : AutomorphicRepresentationsGL.GA E (Fin N)) k|) + 2 * B * N, fun y hy k hk => ?_⟩
  have nr : Near (adelicDegreeFunction h (1 : AutomorphicRepresentationsGL.GA E (Fin N))) (adelicDegreeFunction h y) B (LinearEquiv.refl E _) := by
    intro W
    have a := hB y (Or.inl hy) 1 W
    have b := hB y⁻¹ (Or.inr (by simpa using hy)) y W
    rw [one_mul] at a
    rw [mul_inv_cancel] at b
    simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, Submodule.map_id]
    constructor
    · show deg 1 W - _ ≤ deg y W
      linarith [mul_comm B (finrank E W : ℝ)]
    · show deg y W - _ ≤ deg 1 W
      linarith [mul_comm B (finrank E W : ℝ)]
  have p := ((hn3 E _ _ _).2 B _ hB0 nr).1 k (by rw [fr]; exact hk)
  have t := hB y (Or.inl hy) 1 ⊤
  rw [one_mul, finrank_top, fr] at t
  have Np : (0 : ℝ) < N := by exact_mod_cast hN
  have kN : (k : ℝ) ≤ N := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ k := by positivity
  have s : pol h (1 : AutomorphicRepresentationsGL.GA E (Fin N)) k ≤ ∑ k ∈ Finset.range (N + 1), |pol h (1 : AutomorphicRepresentationsGL.GA E (Fin N)) k| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |pol h (1 : AutomorphicRepresentationsGL.GA E (Fin N)) k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  have q : (k : ℝ) / N * deg (1 : AutomorphicRepresentationsGL.GA E (Fin N)) ⊤ - (k : ℝ) * B ≤ (k : ℝ) / N * deg y ⊤ := by
    have := mul_le_mul_of_nonneg_left t (by positivity : (0 : ℝ) ≤ (k : ℝ) / N)
    have e : (k : ℝ) / N * (deg (1 : AutomorphicRepresentationsGL.GA E (Fin N)) ⊤ - N * B) = (k : ℝ) / N * deg (1 : AutomorphicRepresentationsGL.GA E (Fin N)) ⊤ - k * B := by
      field_simp
    linarith
  have p2 := (abs_le.1 p).2
  have kB : (k : ℝ) * B ≤ N * B := mul_le_mul_of_nonneg_right kN hB0
  unfold pol at s ⊢
  linarith

variable [IsCMField E]

theorem pol_rat (h : DegreeSupermodularNorthcott) (γ : GL (Fin N) E) (x : AutomorphicRepresentationsGL.GA E (Fin N)) {k : ℕ} (hk : k ≤ N) :
    pol h (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x) k = pol h x k := by
  have fr : finrank E (Fin N → E) = N := Module.finrank_fin_fun E
  have hd : ∀ W : Submodule E (Fin N → E), deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x) (W.map (AntidiagonalForm.glE γ).toLinearMap) = deg x W :=
    fun W => (deg1 E N x).2.1 γ W
  have nr : Near (adelicDegreeFunction h x) (adelicDegreeFunction h (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x)) 0 (AntidiagonalForm.glE γ) := by
    intro W
    have e : (W.map (AntidiagonalForm.glE γ).symm.toLinearMap).map (AntidiagonalForm.glE γ).toLinearMap = W := by
      rw [← Submodule.map_comp]; ext v; simp
    have b := hd (W.map (AntidiagonalForm.glE γ).symm.toLinearMap)
    rw [e] at b
    constructor
    · show deg x W - _ ≤ deg _ _
      rw [hd]; simp
    · show deg _ W - _ ≤ deg x _
      rw [b]; simp
  have t : deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x) ⊤ = deg x ⊤ := by
    have := hd ⊤
    rwa [Submodule.map_top, LinearEquiv.range] at this
  unfold pol
  rw [eqP nr (by rw [fr]; exact hk), t]

theorem pol_sc (h : DegreeSupermodularNorthcott) (hN : 1 ≤ N) (z : ℤ) (x : AutomorphicRepresentationsGL.GA E (Fin N)) {k : ℕ} (hk : k ≤ N) :
    pol h (sc2 E z * x) k = pol h x k := by
  have fr : finrank E (Fin N → E) = N := Module.finrank_fin_fun E
  set s : ℝ := z * AntidiagonalForm.dK E with hs
  have nr : Near (adelicDegreeFunction h x) (AntidiagonalForm.shF (adelicDegreeFunction h (sc2 E z * x)) s) 0 (LinearEquiv.refl E _) := by
    intro W
    have e : (AntidiagonalForm.shF (adelicDegreeFunction h (sc2 E z * x)) s).deg W = deg x W := by
      rw [AntidiagonalForm.shiftDegree_deg]
      show deg _ W - _ = _
      rw [AntidiagonalForm.deg_sc]; ring
    simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, Submodule.map_id, e]
    constructor
    · show deg x W - _ ≤ _
      simp
    · show _ ≤ deg x W
      simp
  have p := eqP nr (k := k) (by rw [fr]; exact hk)
  rw [AntidiagonalForm.shiftDegree_polygon _ _ (by rw [fr]; exact hk)] at p
  have Np : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have t : deg (sc2 E z * x) ⊤ = deg x ⊤ + N * s := by
    rw [AntidiagonalForm.deg_sc, finrank_top, fr]
  have e1 : (adelicDegreeFunction h (sc2 E z * x)).p k = (adelicDegreeFunction h x).p k + s * k := by linarith
  unfold pol
  rw [t, e1]
  field_simp
  ring

def stab (h : DegreeSupermodularNorthcott) (N : ℕ) (E : Type) [Field E] [NumberField E] : Subgroup (AutomorphicRepresentationsGL.GA E (Fin N)) where
  carrier := {g | ∀ x, ∀ k ≤ N, pol h (g * x) k = pol h x k}
  mul_mem' {a b} ha hb x k hk := by rw [mul_assoc, ha _ k hk, hb _ k hk]
  one_mem' x k hk := by rw [one_mul]
  inv_mem' {a} ha x k hk := by
    have := ha (a⁻¹ * x) k hk
    rw [mul_inv_cancel_left] at this
    exact this.symm

theorem sc_gen : AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) = sc2 E (N := N) 1 := by
  refine Prod.ext (Prod.ext (funext fun w => (FundamentalDomainFolding.no_real w).elim) (funext fun w => ?_)) ?_
  · refine Units.ext ?_
    have e : Complex.exp (Complex.log 2) = 2 := Complex.exp_log (by norm_num)
    ext a b
    simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, sc2, e, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  · simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, sc2]

theorem sc_pow (k : ℤ) : (sc2 E (N := N) 1) ^ k = sc2 E k := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, FundamentalDomainFolding.twoPowScalar_zero]
  | succ i ih => rw [_root_.zpow_add_one, ih, ← FundamentalDomainFolding.twoPowScalar_add]
  | pred i ih =>
    rw [_root_.zpow_sub_one, ih, eq_comm, eq_mul_inv_iff_mul_eq, ← FundamentalDomainFolding.twoPowScalar_add]
    congr 1
    ring

theorem sc_mem (k : ℤ) : sc2 E (N := N) k ∈ SimpleTraceFormula.Gam E N (Real.log 2) := by
  rw [← sc_pow, ← sc_gen]
  exact Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ _)

theorem gam_le (h : DegreeSupermodularNorthcott) (hN : 1 ≤ N) : SimpleTraceFormula.Gam E N (Real.log 2) ≤ stab h N E := by
  refine sup_le ?_ ?_
  · rintro _ ⟨γ, rfl⟩ x k hk
    exact pol_rat h γ x hk
  · rw [Subgroup.zpowers_le, sc_gen]
    intro x k hk
    exact pol_sc h hN 1 x hk

end FiniteTestFunction₂
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FiniteTestFunction₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem truncation_lattice_mul (h : DegreeSupermodularNorthcott) (hN : 1 ≤ N) (χ : ℝ → ℝ) (T : ℝ) {g : AutomorphicRepresentationsGL.GA E (Fin N)}
    (hg : g ∈ SimpleTraceFormula.Gam E N (Real.log 2)) (x : AutomorphicRepresentationsGL.GA E (Fin N)) : FT h χ T (g * x) = FT h χ T x := by
  have s := gam_le (E := E) h hN hg
  unfold FT
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : (i : ℕ) + 1 ≤ N := by have := i.2; omega
  unfold halfPolygonVector
  rw [s x _ hi, s x (N - ((i : ℕ) + 1)) (by omega)]

theorem cutoffProfile_nonneg_le_one {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (t : ℝ) : 0 ≤ χ t ∧ χ t ≤ 1 := by
  constructor
  · rw [← hχ.zero (max t (1 / 2)) (le_max_right _ _)]
    exact hχ.anti (le_max_left _ _)
  · rw [← hχ.one (min t 0) (min_le_right _ _)]
    exact hχ.anti (min_le_left _ _)

theorem sum_bd (h : DegreeSupermodularNorthcott) {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {T : ℝ} (hT : 0 < T) {x : AutomorphicRepresentationsGL.GA E (Fin N)}
    (hF : FT h χ T x ≠ 0) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ N / 2) :
    pol h x m + pol h x (N - m) ≤ T * ((N : ℝ) * N + 1) := by
  let i : Fin (N / 2) := ⟨m - 1, by omega⟩
  have im : (i : ℕ) + 1 = m := by show m - 1 + 1 = m; omega
  have f := Finset.prod_ne_zero_iff.1 hF i (Finset.mem_univ _)
  have t : halfPolygonVector h x i / T - (((i : ℕ) : ℝ) + 1) * ((N : ℝ) - (((i : ℕ) : ℝ) + 1)) < 1 / 2 := by
    by_contra c
    exact f (hχ.zero _ (not_lt.1 c))
  have mc : (((i : ℕ) : ℝ) + 1) = m := by exact_mod_cast im
  rw [mc] at t
  have e : halfPolygonVector h x i = pol h x m + pol h x (N - m) := by unfold halfPolygonVector; rw [im]
  rw [e] at t
  have mN : (m : ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
  have m0 : (0 : ℝ) ≤ m := by positivity
  have c : (m : ℝ) * ((N : ℝ) - m) ≤ N * N := by nlinarith
  have u : (pol h x m + pol h x (N - m)) / T < N * N + 1 := by linarith
  rw [div_lt_iff₀ hT] at u
  linarith

theorem pol_bd (h : DegreeSupermodularNorthcott) (hN : 1 ≤ N) {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {T : ℝ} (hT : 0 < T) {x : AutomorphicRepresentationsGL.GA E (Fin N)}
    (hF : FT h χ T x ≠ 0) {k : ℕ} (h1 : 1 ≤ k) (h2 : k < N) : pol h x k ≤ T * ((N : ℝ) * N + 1) := by
  rcases le_total k (N - k) with c | c
  · have a := sum_bd h hχ hT hF h1 (by omega)
    have b := pol_nonneg h hN x (k := N - k) (by omega)
    linarith
  · have a := sum_bd h hχ hT hF (m := N - k) (by omega) (by omega)
    have b := pol_nonneg h hN x (k := N - (N - k)) (by omega)
    rw [show N - (N - k) = k by omega] at a b
    have b' := pol_nonneg h hN x (k := N - k) (by omega)
    linarith

end FiniteTestFunction₂

theorem truncationEqOneOnCompact_holds : TruncationEqOneOnCompact := by
  intro E _ _ n h2 χ hχ Q hQ
  obtain ⟨C, hC⟩ := FiniteTestFunction₂.pol_bdd h2 (by omega : 1 ≤ n + 1) hQ
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * C)] with T hT hT2 γ hγ y hy
  rw [FiniteTestFunction₂.truncation_lattice_mul h2 (by omega) χ T hγ y]
  unfold FT
  refine Finset.prod_eq_one fun i _ => hχ.one _ ?_
  have hi := i.2
  have a := hC y hy ((i : ℕ) + 1) (by omega)
  have b := hC y hy (n + 1 - ((i : ℕ) + 1)) (by omega)
  have q : halfPolygonVector h2 y i / T ≤ 1 := by
    rw [div_le_one hT]
    unfold halfPolygonVector
    linarith
  have i1 : (1 : ℝ) ≤ ((i : ℕ) : ℝ) + 1 := by
    have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := by positivity
    linarith
  have i2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - (((i : ℕ) : ℝ) + 1) := by
    have : (i : ℕ) + 1 + 1 ≤ n + 1 := by omega
    have : (((i : ℕ) + 1 + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  have c : (1 : ℝ) ≤ (((i : ℕ) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) - (((i : ℕ) : ℝ) + 1)) := by nlinarith
  linarith

theorem truncationInvariantCompactSupport_holds : TruncationInvariantCompactSupport := by
  intro E _ _ n _ _ h2 χ hχ T hT
  have hN : 1 ≤ n + 1 := by omega
  refine ⟨fun γ hγ x => FiniteTestFunction₂.truncation_lattice_mul h2 hN χ T hγ x, FiniteTestFunction₂.measurable_FT h2 hχ T, fun x => ?_, ?_⟩
  · exact ⟨Finset.prod_nonneg fun i _ => (FiniteTestFunction₂.cutoffProfile_nonneg_le_one hχ _).1,
      Finset.prod_le_one₀ (fun i _ => (FiniteTestFunction₂.cutoffProfile_nonneg_le_one hχ _).1) fun i _ => (FiniteTestFunction₂.cutoffProfile_nonneg_le_one hχ _).2⟩
  · have dp : 0 < AntidiagonalForm.dK E := FundamentalDomainFolding.scalarDegreeShift_pos
    have fr : finrank E (Fin (n + 1) → E) = n + 1 := Module.finrank_fin_fun E
    set L : ℝ := ((n + 1 : ℕ) : ℝ) * AntidiagonalForm.dK E with hL
    have Lp : 0 < L := by positivity
    set B : ℝ := T * (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) + 1) with hB
    have Bp : 0 ≤ B := by positivity
    obtain ⟨Ω, hΩ, hc⟩ := cpt deg1 E (n + 1) h2 (B + L) hN
    refine ⟨Ω, hΩ, fun x hx => ?_⟩
    set z : ℤ := -⌊deg x ⊤ / L⌋ with hz
    have d : deg (sc2 E z * x) ⊤ = L * Int.fract (deg x ⊤ / L) := by
      rw [AntidiagonalForm.deg_sc, finrank_top, fr, Int.fract, hz, mul_sub, mul_div_cancel₀ _ Lp.ne', hL]
      push_cast
      ring
    have f0 := Int.fract_nonneg (deg x ⊤ / L)
    have f1 := Int.fract_lt_one (deg x ⊤ / L)
    obtain ⟨γ, hγ⟩ := hc (sc2 E z * x) (fun k h1 h2' => by
        rw [FiniteTestFunction₂.pol_sc h2 hN z x h2'.le]
        have := FiniteTestFunction₂.pol_bd h2 hN hχ hT hx h1 h2'
        linarith) (by rw [d]; positivity) (by rw [d]; nlinarith)
    refine ⟨AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * sc2 E z, mul_mem (Subgroup.mem_sup_left ⟨γ, rfl⟩) (FiniteTestFunction₂.sc_mem z), ?_⟩
    rwa [mul_assoc]

end C
end TwistedTraceFormula
end
end
