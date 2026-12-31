import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.GhostComponents.ValuesToCoefficients

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open PeriodBoundConeSystems Classical MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms (slotwiseTensorAction)
open MvPowerSeries (coeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g l δ : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {v : Plc K} {L : Lcl v} {z : Φ.T} {D : NodeJetData Φ K z} (E : JetsIntegralAt L D)
theorem aeval_pair_close_of_hom {σ : Type} {p : ℕ} [Fact p.Prime] {ε} (f : RegK Φ K →+* ℂ_[p]) {u : σ → RegK Φ K} {b : σ → ℂ_[p]} (h : ∀ i, (f (u i), b i) ∈ Clo p ε) (P : MvPolynomial σ ℤ) :
    (f (P.aeval u), P.aeval b) ∈ Clo p ε := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, eq_intCast, eq_intCast, map_intCast]; exact pair_intCast_mem c
  | add _ _ a b => rw [map_add, map_add, map_add]; exact pair_add_mem a b
  | mul_X _ i a => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact pair_mul_mem a (h i)
abbrev Lcl.jK (L : Lcl v) : K →+* ℂ_[v.p.1] := L.io.comp (algebraMap K ℂ)
abbrev Lcl.mK (L : Lcl v) : PS n K →+* PS n ℂ_[v.p.1] := MvPowerSeries.map L.jK
theorem Lcl.co (L : Lcl v) (F : PS n L.O) (β r) : (coeff β (L.mK (L.up F)), coeff β (L.mK (L.up F))) ∈ Frb v.p.1 r := L.frb (coeff β F) r
def JetsIntegralAt.S : RegK Φ K →+* IntS v.p.1 n := (L.mK.comp D.s).codRestrict _ fun f β => by
  rw [RingHom.comp_apply, ← E.s_eq]; exact (mem_frobeniusPairs_iff.1 (L.co _ β 0)).1
theorem JetsIntegralAt.S_eq (f) : (E.S f).1 = (Φ.ser z (ext Φ f)).map L.io := by rw [← D.s_eq]; rfl
abbrev Lcl.y (L : Lcl v) (z : Φ.T) (i : Fin n) := L.io (Φ.y z i)
include E in
theorem JetsIntegralAt.hy (r i) : (L.y z i, L.y z i) ∈ Frb v.p.1 r := by
  have := L.frb (E.y i) r
  rwa [E.y_eq, D.y_eq] at this
theorem JetsIntegralAt.cut (r) (P : MvPolynomial (Fin n) L.O) : ∃ P' : MvPolynomial (Fin n) ℂ_[v.p.1], (P' : PS n _) = L.mK (L.up (pat E.y P)) ∧
    P'.aeval (eta (L.y z) r) = L.mK (L.up (pat E.y (P.expand (v.p.1 ^ r)))) := by
  have e : ∀ i, L.mK (L.up (.C (E.y i) + .X i)) = .C (L.y z i) + .X i := fun i => by
    rw [map_add, map_add, MvPowerSeries.map_C, MvPowerSeries.map_C, MvPowerSeries.map_X, MvPowerSeries.map_X, Lcl.y, ← D.y_eq, ← E.y_eq]; rfl
  induction P using MvPolynomial.induction_on with
  | C c =>
    have : L.mK (L.up (pat E.y (.C c))) = .C (L.jK c) := by
      rw [pat, MvPolynomial.aeval_C]; exact (congrArg _ (MvPowerSeries.map_C _ _)).trans (MvPowerSeries.map_C _ _)
    exact ⟨.C (L.jK c), by rw [this, MvPolynomial.coe_C], by rw [MvPolynomial.expand_C, this, MvPolynomial.aeval_C]; rfl⟩
  | add _ _ a b =>
    obtain ⟨u, a, a'⟩ := a; obtain ⟨u', b, b'⟩ := b
    exact ⟨u + u', by simp only [MvPolynomial.coe_add, map_add, a, b], by simp only [map_add, a', b']⟩
  | mul_X _ i a =>
    obtain ⟨u, a, a'⟩ := a
    have f : pat E.y (.X i) = .C (E.y i) + .X i := MvPolynomial.aeval_X _ _
    refine ⟨u * (.C (L.y z i) + .X i), by simp only [MvPolynomial.coe_mul, MvPolynomial.coe_add, MvPolynomial.coe_C, MvPolynomial.coe_X, map_mul, a, f, e], ?_⟩
    simp only [map_mul, a', MvPolynomial.expand_X, map_pow, f, e]
    rw [map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X, eta]
    exact congrArg _ (add_sub_cancel _ _)
variable {x : Fin n → ℂ_[v.p.1]} (hx : ∀ i, ‖x i‖ < 1)
def JetsIntegralAt.ψ : RegK Φ K →+* ℂ_[v.p.1] := (integralSeriesEval₂ hx).comp E.S
theorem JetsIntegralAt.ψ_val (f) : E.ψ hx f = sm x ((Φ.ser z (ext Φ f)).map L.io) := congrArg (sm x) (E.S_eq f)
theorem JetsIntegralAt.ψ_c (h : Φ.Fam l) {f : RegK Φ K} {c : ℂ} (e : ∀ τ, f.1 τ = c) : E.ψ hx f = L.io c := by
  rw [E.ψ_val, show f.1 = cst Φ c from funext e, ser_cst h, MvPowerSeries.map_C, sm_const₂]
theorem JetsIntegralAt.ψ_y (h : Φ.Fam l) {f : RegK Φ K} {i} (e : f.1 = yy Φ i) : E.ψ hx f = L.y z i + x i := by
  rw [E.ψ_val, e, chartSeries_coordinate h, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]; exact evalSeries_C_add_X _ _ _
theorem JetsIntegralAt.ψ_0 (h : Φ.Fam l) (f) (h0) : E.ψ (x := 0) h0 f = L.io (f.1 z) := by rw [E.ψ_val, series_sum_zero_eq_coeff_zero, ← ser_const h z f.1]; rfl
include E hx in
theorem JetsIntegralAt.fr_lt (r i) : ‖fr' (L.y z) r x i‖ < 1 := norm_lt_one_of_mem_frobeniusPairs (add_pow_sub_mem_frobeniusPairs (hx i).le (E.hy r i)) (hx i)
theorem JetsIntegralAt.lift (h : Φ.Fam l) {κ : 𝓞 K →+* RegK Φ K} {y : Fin n → RegK Φ K} (hκ : ∀ x τ, (κ x).1 τ = ((x : K) : ℂ)) (hy : ∀ i, (y i).1 = yy Φ i) {s w : ℕ} {f}
    {u : Fin s → RegK Φ K} {F : MvPolynomial (Fin n ⊕ Fin s) (𝓞 K)} (hF : ∀ (Λ : Type) [CommRing Λ] (𝔪 : Ideal Λ) (χ : RegK Φ K →+* Λ) (o : Fin s → Λ),
      (∀ i, o i - χ (u i) ∈ 𝔪) → F.eval₂ (χ.comp κ) (Sum.elim (χ ∘ y) o) - χ f ∈ 𝔪 ^ w) (r) :
    (E.ψ hx (F.eval₂ κ fun i => Sum.elim y u i ^ v.p.1 ^ r), E.ψ (E.fr_lt hx r) f) ∈ Clo v.p.1 ((v.p.1 : NNReal)⁻¹ ^ w) := by
  let a : RegK Φ K →+* AnalyticFunctionsDef1 v.p.1 := (E.ψ hx).codRestrict _ fun f => norm_integralSeriesEval_le_one hx _
  let b : RegK Φ K →+* AnalyticFunctionsDef1 v.p.1 := (E.ψ (E.fr_lt hx r)).codRestrict _ fun f => norm_integralSeriesEval_le_one (E.fr_lt hx r) _
  have := gg_dvd' (hF _ _ b (fun i => a (u i) ^ v.p.1 ^ r) fun i => gg_dvd (mem_frobeniusPairs_iff.1 (seriesSum_mem_frobeniusPairs (F := (E.S (u i)).1) hx (fun i => add_pow_sub_mem_frobeniusPairs (hx i).le (E.hy r i)) fun β => by
    have := L.co (E.s (u i)) β r
    rwa [E.s_eq] at this)).2.2.2)
  have e : F.eval₂ (b.comp κ) (Sum.elim (b ∘ y) fun i => a (u i) ^ v.p.1 ^ r) = a (F.eval₂ κ fun i => Sum.elim y u i ^ v.p.1 ^ r) := by
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · exact RingHom.ext fun c => Subtype.ext ((E.ψ_c (E.fr_lt hx r) h (hκ c)).trans (E.ψ_c hx h (hκ c)).symm)
    · funext i
      rw [Function.comp, map_pow]
      cases i
      · exact Subtype.ext ((E.ψ_y (E.fr_lt hx r) h (hy _)).trans ((add_sub_cancel _ _).trans (congrArg (· ^ _) (E.ψ_y hx h (hy _)).symm)))
      · rfl
  rw [e] at this
  exact mem_close_pairs_iff.2 ⟨norm_integralSeriesEval_le_one hx _, norm_integralSeriesEval_le_one (E.fr_lt hx r) _, this⟩
theorem JetsIntegralAt.flatSectionGhostComponents_of_estimates (h : Φ.Fam l) {A μ w C : ℕ} {f : TensorCoordinates₂ g δ (PS n K)} (f2 : ∀ t, L.mK (f t) ∈ SL v.p.1 n A) (hμ : μ = (w + 1) * A + 1 + (g + g) * w * (2 * δ) + w + (g + g))
    (l₂ : 4 ^ A ≤ v.p.1) (l₃ : 3 * (n + 1) ≤ v.p.1) (l₄ : 4 * A + 2 * w + 2 ≤ C) {φR : ℕ → Mx g (RegK Φ K)} {dR : ℕ → RegK Φ K}
    (c : ∀ (x : Fin n → ℂ_[v.p.1]) (hx : ∀ i, ‖x i‖ < 1) r, ∃ (φ : Mx g ℂ_[v.p.1]) (d : ℂ_[v.p.1]), (∀ a b, ((φR r).map (E.ψ hx) a b, φ a b) ∈ Clo v.p.1 ((v.p.1 : NNReal)⁻¹ ^ μ)) ∧
      (E.ψ hx (dR r), d) ∈ Clo v.p.1 ((v.p.1 : NNReal)⁻¹ ^ μ) ∧ ‖d‖ = 1 ∧ (∃ ψ : Mx g ℂ_[v.p.1], (∀ s t, ‖ψ s t‖ ≤ 1) ∧ ψ * φ = (v.p.1 : ℂ_[v.p.1]) • 1) ∧
      ‖slotwiseTensorAction (fun _ => d⁻¹ • φ) (fun t => sm (fr' (L.y z) (r + 1) x) (L.mK (f t))) - (v.p.1 : ℂ_[v.p.1]) ^ δ • fun t => sm (fr' (L.y z) r x) (L.mK (f t))‖ ≤
        ‖fun t => sm (fr' (L.y z) (r + 1) x) (L.mK (f t))‖ / v.p.1 ^ μ) : E.FlatSectionGhostComponents w C (prd φR) (fun r => ∏ i ∈ Finset.range r, dR i) f := fun r rw' => by
  choose φ d c1 c2 c3 c4 c5 using c
  have q := one_lt_cast_prime_real₂ (p := v.p.1)
  have lt : (v.p.1 : ℝ)⁻¹ ^ μ < (v.p.1 : ℝ)⁻¹ ^ (g + g) := pow_lt_pow_right_of_lt_one₀ (by positivity) inv_cast_prime_lt_one (by omega)
  have dt : ∀ (x : Fin n → ℂ_[v.p.1]) (hx : ∀ i, ‖x i‖ < 1), (v.p.1 : ℝ)⁻¹ ^ ((g + g) * w) ≤ ‖E.ψ hx (prd φR r).det‖ := fun x hx => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, matrix_product_map, pow_mul]
    exact (pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by positivity) inv_cast_prime_lt_one.le) rw'.le).trans
      (le_norm_det_matrix_product lt (fun r => ⟨c1 x hx r, c4 x hx r⟩) r)
  have h0 : ∀ i, ‖(0 : Fin n → ℂ_[v.p.1]) i‖ < 1 := by simp
  have nz : ∀ T : RegK Φ K, E.ψ h0 T ≠ 0 → T.1 z ≠ 0 := fun T a b => a (by rw [E.ψ_0 h, b, map_zero])
  have n2 := nz _ (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (dt 0 h0)))
  have un : IsUnit ((prd φR r).map D.s).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit fun c => n2 (by rw [← ser_const h z (prd φR r).det.1, ← D.s_eq, MvPowerSeries.constantCoeff_map, c, map_zero]))
  have eq := (slot_power_mul _ ((prd φR r).map D.s)⁻¹ (((v.p.1 : PS n K) ^ (r * δ) * D.s (∏ i ∈ Finset.range r, dR i) ^ (2 * δ)) • f)).symm.trans
    (by rw [mul_nonsing_inv _ un, slot_power_one])
  refine ⟨nz _ ?_, n2, _, eq, fun M M' P t β cu l l' hβ => ?_⟩
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun r _ c => ?_
    have := (mem_close_pairs_iff.1 (c2 0 h0 r)).2.2
    rw [c, zero_sub, norm_neg, c3] at this
    exact (lt.trans_le (pow_le_one₀ (by positivity) inv_cast_prime_lt_one.le)).not_ge this
  generalize slotwiseTensorAction (fun _ => ((prd φR r).map D.s)⁻¹) _ = H at eq
  obtain ⟨P', p1, p2⟩ := E.cut r (P t)
  have := norm_coeff_le_of_values_on_small_discs (h := fun t => L.mK (H t)) (E.hy r) f2 ((prd φR r).map E.S) (v.p.1 ^ (r * δ) * E.S (∏ i ∈ Finset.range r, dR i) ^ (2 * δ))
    (funext fun t => (map_slot_power ((prd φR r).map D.s) H L.mK t).symm.trans (by
      rw [eq, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, map_pow, map_pow, map_natCast]; rfl))
    (fun x hx => by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact dt x hx) (μ := μ) (fun ρ B a B0 b x hx c t => by
      have b' := fun r => b _ fun j => norm_le_of_mem_frobenius_pairs (add_pow_sub_mem_frobeniusPairs (hx j).le (E.hy r j)) (c j) a
      have := (close_steps_compose B0 (φ := φ x hx) (φ' := fun r => (φR r).map (E.ψ hx)) (d := d x hx) (d' := fun r => E.ψ hx (dR r))
        (v := fun r t => sm (fr' (L.y z) r x) (L.mK (f t))) (norm_pow_le_one_padicComplex₂ (norm_prime_padicComplex₂₁.le.trans inv_cast_prime_lt_one.le) δ) (fun r => by
          have k := mem_close_pairs_iff.1 (c2 x hx r)
          refine ⟨c1 x hx r, mem_close_pairs_iff.2 ⟨k.2.1, k.1, (norm_sub_rev _ _).trans_le k.2.2⟩, norm_ne_zero_iff.1 ((c3 x hx r).trans_ne one_ne_zero), b' r, fun t => ?_⟩
          refine (norm_le_pi_norm _ t).trans ((c5 x hx r).trans ?_)
          rw [div_eq_inv_mul, ← inv_pow]
          exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg B0).2 (b' _)) (by positivity)) r).2 t
      rw [← matrix_product_map, ← map_prod, show fr' (L.y z) 0 x = x from funext fun _ => by simp [fr'], ← pow_mul, mul_comm δ] at this
      rw [map_mul, map_pow, map_pow, map_natCast]
      exact this) (by omega) l₂ l₃ rw' (by omega) l t P' (fun γ => by
      rw [← MvPolynomial.coeff_coe, p1]
      exact ⟨(mem_frobeniusPairs_iff.1 (L.co _ γ 0)).1, fun a => congrArg L.jK (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (cu t γ a)))⟩) β hβ
  rwa [p2, ← map_sub] at this
def xp (y : Fin n → ℂ_[v.p.1]) (r : ℕ) (x : Fin n → ℂ_[v.p.1]) (i : Fin n) := (y i + x i) ^ v.p.1 ^ r
theorem prime_power_value_pow_eq_succ (y : Fin n → ℂ_[v.p.1]) (r x) : xp y r x ^ v.p.1 = xp y (r + 1) x := funext fun _ => by rw [Pi.pow_apply, xp, xp, ← pow_mul, pow_succ]
theorem val_power_point_eq_sum_series (r) {t} (e : TensorCoordinates₂ g δ ℤ) : Φ.val L.io z (xp (L.y z) r x) (Φ.deRhamFormOfTensor e t) = sm (fr' (L.y z) r x) ((Φ.ser z (Φ.deRhamFormOfTensor e t)).map L.io) := val_eq _ _ _ _
theorem JetsIntegralAt.cl (h : Φ.Fam l) {y : Fin n → RegK Φ K} (hy : ∀ i, (y i).1 = yy Φ i) (r) {a ε} (c : (E.ψ hx a, E.ψ (E.fr_lt hx r) ⟨_, a_mem⟩) ∈ Clo v.p.1 ε) (T : MvPolynomial (Option (Fin n)) ℤ) :
    (E.ψ hx (T.aeval fun o => o.elim a fun i => y i ^ v.p.1 ^ r), T.aeval (R := ℤ) fun s : Option (Fin n) => s.elim (Φ.val L.io z (xp (L.y z) r x) Φ.a) (xp (L.y z) r x)) ∈ Clo v.p.1 ε := by
  refine aeval_pair_close_of_hom (E.ψ hx) (fun o => ?_) T
  rcases o with _ | i
  · have e : Φ.val L.io z (xp (L.y z) r x) Φ.a = E.ψ (E.fr_lt hx r) ⟨_, a_mem⟩ := by rw [E.ψ_val, ser_res h _ z.2]; exact val_eq _ _ _ _
    rw [Option.elim_none, Option.elim_none, e]; exact c
  · rw [Option.elim_some, Option.elim_some, xp, ← E.ψ_y hx h (hy i), ← map_pow]; exact self_mem_close_pairs (norm_integralSeriesEval_le_one hx _)
theorem ghost_components_of_approx_generators (P : RegularFunctionsFromApproxGenerators) : GhostComponentsStatement := fun K₀ n g l _ Φ K h k₀ fd ee δ w J _ z D e e' he ⟨C₀, fr⟩ => by
  obtain ⟨fl, κ, y, hκ, hy, κ0, pre⟩ := P K₀ n g l Φ K h k₀ fd ee
  obtain ⟨A, hA⟩ : ∃ A, A = C₀ * (2 * δ) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (w + 1) * A + 1 + (g + g) * w * (2 * δ) + w + (g + g) := ⟨_, rfl⟩
  obtain ⟨C₁, fr⟩ := fr μ
  obtain ⟨s, u, F, hF⟩ := (pre ⟨_, a_mem⟩).2 μ
  choose m hm using fun i => (pre (Sum.elim y u i)).1
  obtain ⟨m₀, h₀⟩ := (Set.finite_range m).bddAbove
  have hm : ∀ i, Sum.elim y u i ∈ RegularFunctionsOfLinearDegree Φ K m₀ := fun i => fl.1 (h₀ ⟨i, rfl⟩) (hm i)
  obtain ⟨C, hC⟩ : ∃ C, C = m₀ * (F.totalDegree + 1) * C₁ := ⟨_, rfl⟩
  refine ⟨2 * C + (4 * A + 2 * w + 2), ?_⟩
  filter_upwards [eventually_ge_atTop C₁, eventually_ge_atTop (4 ^ A), eventually_ge_atTop (3 * (n + 1)),
    eventually_all.2 fun i => eventually_all.2 fun t => far_int (e' i t)] with _ l₁ l₂ l₃ l₄ v q L
  subst q
  obtain ⟨sl, φ, d, d₁, φ₁, fr⟩ := fr v.p.1 L.io l₁ L.io_mem
  let U : ℕ → Option (Fin n) → RegK Φ K := fun r o => o.elim (F.eval₂ κ fun i => Sum.elim y u i ^ v.p.1 ^ r) fun i => y i ^ v.p.1 ^ r
  have U1 : ∀ r (T : MvPolynomial (Option (Fin n)) ℤ), T.totalDegree ≤ C₁ * v.p.1 → T.aeval (U r) ∈ RegularFunctionsOfLinearDegree Φ K (C * v.p.1 ^ (r + 1)) := fun r T a =>
    fl.1 ((Nat.mul_le_mul_left _ a).trans_eq (by rw [hC]; ring)) (eval2_mem_filtration_totalDegree fl (algebraMap ℤ _) (fun c => by simpa using κ0 c) (s := m₀ * v.p.1 ^ r * (F.totalDegree + 1)) (fun o => by
      cases o
      · exact fl.1 (by gcongr; omega) (eval2_mem_filtration_totalDegree fl κ κ0 (fun i => pow_mem_filtration fl (hm i) _) F)
      · exact fl.1 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (pow_mem_filtration fl (hm (.inl _)) _)) T)
  let φR : ℕ → Mx g (RegK Φ K) := fun r => φ.map (MvPolynomial.aeval (U r))
  refine ⟨prd φR, fun r => ∏ i ∈ Finset.range r, d.aeval (U i), fun r _ => ?_, fun i E => ?_⟩
  · have := matrix_product_mem_filtration fl v.p.2.two_le (φ := φR) (fun i => ⟨U1 i d d₁, fun a b => U1 i _ (φ₁ a b)⟩) r
    have l : 2 * C * v.p.1 ^ r ≤ (2 * C + (4 * A + 2 * w + 2)) * v.p.1 ^ r := by gcongr; omega
    exact ⟨fl.1 l this.1, fun a b => fl.1 l (this.2 a b)⟩
  let f := fun t => L.mK ((D i).f (e' i) t)
  have f1 : ∀ t, f t = (Φ.ser (z i) (Φ.deRhamFormOfTensor (e i) t)).map L.io := fun t => by rw [← (D i).dR δ _ _ (he i)]; rfl
  have f2 : ∀ t, f t ∈ SL v.p.1 n A := fun t => by
    rw [hA, show f t = _ from map_slot_power _ _ L.mK t]
    refine tensorPower_mem_growthFiltration (fun a b β => ?_) (fun t => by rw [MvPowerSeries.map_C]; exact C_mem_integralSeries ((L.io_le _).1 (l₄ i t v rfl L))) t
    have := sl i β a b
    rwa [← (D i).J_eq] at this
  refine E.flatSectionGhostComponents_of_estimates h f2 hμ l₂ l₃ (Nat.le_add_left _ _) fun x hx r => ?_
  obtain ⟨a1, a2, a3⟩ := fr i (xp (L.y (z i)) r x) (E.fr_lt hx r)
  simp only [prime_power_value_pow_eq_succ, val_power_point_eq_sum_series, ← f1] at a3
  have cl := fun T => E.cl hx h hy r (E.lift hx h hκ hy hF r) T
  exact ⟨_, _, fun a b => cl (φ a b), cl d, a1, a2, a3⟩

end TranscendenceDegreeOne.E
