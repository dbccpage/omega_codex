import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.KernelDifferences
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.AdelicCoverTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CanonicalLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.K
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 EisensteinContinuation.C EisensteinContinuation.D
theorem mz {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [MeasurableSpace H]
    [BorelSpace H] {Γ N : Subgroup H} [Countable Γ] [LocallyCompactSpace N] [SecondCountableTopology H]
    {ν : Measure N} {E S W : Set N} (q : IsQ Γ N ν E)
    (hS : ∀ u ∈ E, ∃ γ : N, γ.1 ∈ Γ ∧ ∃ Y ∈ S, ∃ w ∈ W, u = γ * Y * w) (hc : ∀ Y ∈ S, ∀ w ∈ W, Y⁻¹ * w * Y ∈ W)
    {f : N → ℂ} (c : Continuous f) (hΓ : ∀ γ : N, γ.1 ∈ Γ → ∀ u, f (γ * u) = f u)
    (hW : ∀ w ∈ W, ∀ u, f (u * w) = f u) {B : ℝ} {j : ℕ} (hB : ∀ l : List N, l.length = j + 1 → (∀ Y ∈ l, Y ∈ S) →
      ‖IteratedDifference₅ (l.map fun Y u => u * Y) f 1‖ ≤ B) : ‖f 1 - ∫ u in E, f u ∂ν‖ ≤ B := by
  have := q.prob
  refine mean_zero q.2.2.1 (S := S) (fun f => Continuous f ∧ (∀ γ : N, γ.1 ∈ Γ → ∀ u, f (γ * u) = f u) ∧
    (∀ w ∈ W, ∀ u, f (u * w) = f u) ∧ ∫ u in E, f u ∂ν = 0) (fun f h => ⟨q.integrableOn h.1, h.2.2.2⟩)
    (fun u hu => ?_) (fun f h Y hY => ⟨by have := h.1; fun_prop, fun γ a u => by simp only [mul_assoc, h.2.1 γ a],
      fun w a u => by
        beta_reduce
        rw [show u * w * Y = u * Y * (Y⁻¹ * w * Y) by group, h.2.2.1 _ (hc Y hY w a), h.2.2.1 w a], ?_⟩) B (j + 1)
    (fun u => f u - ∫ u in E, f u ∂ν) ⟨by fun_prop, fun γ a u => by simp only [hΓ γ a], fun w a u => by simp only [hW w a], ?_⟩
    fun l h1 h2 => ?_
  · obtain ⟨γ, a, Y, b, w, c, rfl⟩ := hS u hu
    exact ⟨Y, b, fun f h => by rw [h.2.2.1 w c, h.2.1 γ a]⟩
  · rw [integral_sub (q.integrableOn (by have := h.1; fun_prop)) (q.integrableOn h.1),
      q.integral_mul_right h.2.1, sub_self]
  · rw [integral_sub (q.integrableOn c) (integrable_const _)]; simp
  · rw [iteratedDifference_sub_const _ _ _ (by intro e; simp [List.map_eq_nil_iff.1 e] at h1)]; exact hB l h1 h2
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {f : AdelicMetaplecticGroup C M → ℂ} {m : SymplecticMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
  {σ : GA F S0 n → AdelicMetaplecticGroup C M}
theorem gen_R {h φ : AdelicMetaplecticGroup C M → ℂ} (hφ : Gen φ) : Gen (Rop m.μ h φ) := fun z x hz => by
  simp only [Rop, mul_assoc z, hφ z _ hz, smul_eq_mul, mul_left_comm (h _), integral_const_mul]
theorem R_fin [NeZero n] {h : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) {K : Set (GA F S0 n)} (hK : IsCompact K) :
    ∀ᶠ y in 𝓝 (1 : AdelicMetaplecticGroup C M), (prH C M y).1.1 = 1 → ∀ φ, Gen φ → ∀ x k, prH C M k ∈ K →
      Rop m.μ h φ (x * y * k) = Rop m.μ h φ (x * k) := by
  filter_upwards [kernel_fin hh hK] with y hy h1 φ hφ x k hk
  rw [mul_assoc, R_shift (GenFn.gen hh.1) hφ, R_shift (GenFn.gen hh.1) hφ]
  simp only [_root_.mul_inv_rev, hy h1 k _ hk]
theorem R_diff [NeZero n] [m.μ.IsMulRightInvariant] (hε : IsEps C M ε) (hσ : IsSect σ) {h : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h)
    {K : Set (GA F S0 n)} (hK : IsCompact K) (r : ℝ) : ∃ r' : ℝ, ∀ j : ℕ, ∃ B ε0 : ℝ, 0 ≤ B ∧ 0 < ε0 ∧
    ∃ V ∈ 𝓝 (1 : AdelicMetaplecticGroup C M), ∀ φ ∈ 𝒞 ε f, MemLp (weightAux σ r φ) 2 (m.μ.restrict m.D) → ∀ x k, prH C M k ∈ K →
      ∀ (e : ℝ) (l : List (AdelicMetaplecticGroup C M)), 0 ≤ e → e ≤ ε0 → l.length = j → (∀ y ∈ l, y ∈ V ∧ dv (prH C M y)⁻¹ ≤ e) →
      ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => Rop m.μ h φ (x * y * k)) 1‖ ≤
        B * e ^ j * (eLpNorm (weightAux σ r φ) 2 (m.μ.restrict m.D)).toReal * quotientNormSp (prH C M x) ^ r' := by
  obtain ⟨K2, hK2, H⟩ := kernel hh hK
  obtain ⟨B', r', B0', hB'⟩ := key_int (f := f) hε hσ m hK2 r
  refine ⟨r', fun j => ?_⟩
  obtain ⟨B, ε0, B0, e0, V, hV, H⟩ := H j
  refine ⟨B' * B, ε0, by positivity, e0, V, hV, fun φ hφ hL x k hk e l a1 a2 a3 a4 => ?_⟩
  have g := GenFn.gen hh.1
  have e1 : (fun y => Rop m.μ h φ (x * y * k)) =
      fun y => ∫ z, h (k⁻¹ * y⁻¹ * liftH C M z) * φ (x * liftH C M z) ∂m.μ := funext fun y => by
    rw [mul_assoc, R_shift g (GenFn.gen hφ.1.1), _root_.mul_inv_rev]
  have := m.haar
  rw [e1, (iteratedDifference_integral (fun y => ?_) _ 1).2]
  · simp only [iteratedDifference_mul_const]
    refine (hB' φ hφ hL x (B * e ^ j) _ (by positivity) (fun z => (H k _ hk e l a1 a2 a3 a4).1)
      fun z hz => by simpa [metaplecticProjection_lift] using (H k _ hk e l a1 a2 a3 a4).2 hz).trans_eq (by ring)
  · obtain ⟨Kh, hKh, eh⟩ := hh.2.1
    refine (continuous_mul_lift_of_genuine (GlobalIntertwining.gen_left hh.1 _) (GlobalIntertwining.gen_left hφ.1.1 x)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hKh.image (continuous_const_mul (prH C M (y * k)))) fun z hz => ?_)
    rw [not_not.1 (mt (eh _) fun h' => hz ⟨_, h', by simp [metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_lift, mul_assoc]⟩), zero_mul]
theorem conj_near (hn : 1 ≤ n) {V : Set (AdelicMetaplecticGroup C M)} (hV : V ∈ 𝓝 1) : ∀ᶠ g in 𝓝 (1 : GA F S0 n), ∀ j ≤ n,
    ∀ Y ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j), ∀ (p : AdelicMetaplecticGroup C M) a, ∀ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), prH C M p = mA a * u →
    (prH C M p)⁻¹ * Y * prH C M p = g → ∃ y ∈ V, prH C M y = g ∧ ∀ Φ : AdelicMetaplecticGroup C M → ℂ, Gen Φ → ∀ x t,
      Φ (x * κ C M Y * p * t) = Φ (x * p * y * t) := by
  obtain ⟨θ, h0, h1, h2, h3⟩ := exists_θ (C := C) (M := M) hn 1
  filter_upwards [near h0 h1 hV] with g hg j hj Y hY p a u hu hp e
  have pk : prH C M (p⁻¹ * κ C M Y * p) = g := by rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_inv, adelicProj_canonicalLift hj hY, e]
  have k1 : ∀ x, θ (κ C M Y * x) = θ x := fun x => by
    obtain ⟨l1, l2⟩ := lev_spec hj hY
    rw [κ, uH, mul_assoc, mul_assoc, h2, h2, h3 _ l2, GlobalIntertwining.γH_N l1, GlobalIntertwining.abDet_N l1, abDet_one]
    simp [γ1_inv, ← mul_assoc, isKernelSign_leviLift_one.2]
  obtain ⟨z, s, hz, e2⟩ := lift_eq (x := p) (y := mH C M a * nH C M u) (by rw [hp, metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_unipotentLift hu])
  have k2 : ∀ x, θ (p * x) = s * ((γH C M a)⁻¹ * (abDet a ^ (1 / 2 : ℝ) : ℝ)) * θ x := fun x => by
    rw [e2, mul_assoc, (GenFn.gen h0).isZ _ _ _ hz, mul_assoc (mH C M a), h2, h3 _ hu, mul_assoc s]
  have s0 : s * ((γH C M a)⁻¹ * (abDet a ^ (1 / 2 : ℝ) : ℝ)) ≠ 0 :=
    mul_ne_zero (fun e => by simpa [e] using isKernelSign_mul_self hz) (mul_ne_zero (inv_ne_zero (AdelicThetaCover.γH_ne _)) (ad_ne _ a))
  obtain ⟨y, hy, z', hz', e3⟩ := hg _ pk (by
    refine mul_left_cancel₀ s0 ?_
    rw [← k2, ← mul_assoc, mul_inv_cancel_left, k1, ← mul_one p, k2, h1])
  refine ⟨y, hy, by rw [← pk, e3, metaplecticProjection_mul, hz'.1, one_mul], fun Φ hΦ x t => ?_⟩
  have : x * κ C M Y * p * t = z' * (x * p * y * t) := by
    rw [← E4.ker_comm hz'.1, mul_assoc _ t, E4.ker_comm hz'.1 t, ← mul_assoc, mul_assoc _ y, E4.ker_comm hz'.1 y,
      ← e3]; group
  rw [this, hΦ.isZ _ _ _ hz', one_mul]
theorem iteratedDifference_canonicalLift_mul {N : Type} [Group N] {j} (hj : j ≤ n) (ι : N →* GA F S0 n) (hι : ∀ u, ι u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j))
    {Φ : AdelicMetaplecticGroup C M → ℂ} (hΦ : Gen Φ) (p k : AdelicMetaplecticGroup C M) (l : List N) (y : N → AdelicMetaplecticGroup C M)
    (hy : ∀ Y ∈ l, ∀ x t, Φ (x * κ C M (ι Y) * p * t) = Φ (x * p * y Y * t)) :
    IteratedDifference₅ (l.map fun Y u => u * Y) (fun u => Φ (κ C M (ι u) * p * k)) 1 =
      IteratedDifference₅ ((l.map y).map fun y u => u * y) (fun y => Φ (p * y * k)) 1 := by
  refine iteratedDifference_eq_of_forall2 (fun _ u x => ∀ t, Φ (κ C M (ι u) * p * t) = Φ (p * x * t)) l.length (fun _ _ _ h => h)
    (fun _ _ _ _ h => h k) ?_ 0 1 1 (by simp) fun t => ?_
  · rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro Y hY i u x h t
    have := (R_κκ (C := C) (M := M) hj (hι u) (hι Y)).ev hΦ.isZ 1 (p * t)
    simp only [one_mul, ← mul_assoc] at this
    rw [map_mul, this, hy Y hY, mul_assoc, h]; simp only [Function.comp, mul_assoc]
  · have := (R_κ1 (C := C) (M := M) hj).ev hΦ.isZ 1 (p * t)
    simpa [mul_assoc] using this
theorem Ω_P {Ω : Set (GA F S0 n)} (hΩ : IsΩ Ω) {ω} (hω : ω ∈ Ω) (d : AdelicGL F S0 (Fin n)) :
    ∃ a, ∃ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ω * mA d = mA a * u := by
  obtain ⟨x, hx, b, -, -, rfl⟩ := hΩ.2 ω hω
  obtain ⟨a, -, u, hu, rfl⟩ := E6.exists_borelRadical_decomposition hx
  exact ⟨a * (b * d), _, mA_conj_mem_siegelRadical (b * d)⁻¹ hu, by simp only [adelicSiegelLevi_mul, adelicSiegelLevi_inv]; group⟩
theorem fin_comm {Y w : GA F S0 n} (hY : fiP Y = 1) (hw : w.1.1 = 1) : w * Y = Y * w := by
  have a : Y.1.2 = 1 := congrArg (·.1.2) hY
  have b : Y.2 = 1 := congrArg (·.2) hY
  exact Prod.ext (Prod.ext (by simp [hw]) (by simp [a])) (by simp [b])
theorem conj_unif {K W : Set (GA F S0 n)} (hK : IsCompact K) (hW : W ∈ 𝓝 1) :
    ∀ᶠ w in 𝓝 (1 : GA F S0 n), ∀ ω ∈ K, ω⁻¹ * w * ω ∈ W :=
  hK.eventually_forall_of_forall_eventually (P := fun w ω => ω⁻¹ * w * ω ∈ W) fun ω _ =>
    (show Continuous fun p : GA F S0 n × GA F S0 n => p.2⁻¹ * p.1 * p.2 by fun_prop).continuousAt.eventually
      (by simpa using hW)
end EisensteinContinuation.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.K
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 EisensteinContinuation.C EisensteinContinuation.D
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {f : AdelicMetaplecticGroup C M → ℂ} {m : SymplecticMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
  {σ : GA F S0 n → AdelicMetaplecticGroup C M} {l : LeviMeasureData F S0 n}
theorem rpow_le_rpow_add_mul_rpow_neg {t a x N : ℝ} (ht : 0 < t) (ha : t ≤ a) (h : x ≤ -N) : a ^ x ≤ t ^ (x + N) * a ^ (-N) := by
  have a0 := ht.trans_le ha
  rw [show a ^ x = a ^ (x + N) * a ^ (-N) by rw [← Real.rpow_add a0]; congr 1; ring]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht ha (by linarith)) (Real.rpow_nonneg a0.le _)
theorem nrm_le {g : GA F S0 n} {B a r : ℝ} {c : ℕ} (ha : 0 < a) (hB : 0 ≤ B) (h : 1 + htA g ≤ B * a ^ c) :
    quotientNormSp g ^ r ≤ B ^ |r| * a ^ (c * |r|) := by
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_quotientNormSp g) (le_abs_self r)).trans
    ((Real.rpow_le_rpow (zero_le_one.trans (one_le_quotientNormSp g)) ((quotientNormSp_le_one_add_height g).trans h) (abs_nonneg r)).trans_eq ?_)
  rw [Real.mul_rpow hB (by positivity), Real.rpow_natCast_mul ha.le]
set_option maxHeartbeats 800000 in
theorem decay_j [m.μ.IsMulRightInvariant] (hn : 1 ≤ n) (hε : IsEps C M ε) (hσ : IsSect σ) {h : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h)
    (hG : ∀ φ ∈ 𝒢 f, Rop m.μ h φ ∈ 𝒢 f) {Ω : Set (GA F S0 n)} (hΩ : IsΩ Ω) {t : ℝ} (ht : 0 < t) (j : MaximalParabolicIndex n)
    {ν E} (q : IsQ (ΓG S0 n) (adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n j.1)) ν E) (r N : ℝ) :
    ∃ B, ∀ φ ∈ 𝒞 ε f, MemLp (weightAux σ r φ) 2 (m.μ.restrict m.D) → ∀ y a, InSiegelSetWithMaxRoot Ω t (prH C M y) j a →
      ‖Rop m.μ h φ y - ∫ u in E, Rop m.μ h φ (κ C M u.1 * y) ∂ν‖ ≤
        B * a ^ (-N) * (eLpNorm (weightAux σ r φ) 2 (m.μ.restrict m.D)).toReal := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨j, j1, j2⟩ := j
  obtain ⟨c, rfl⟩ : ∃ c : Fin n, j = c + 1 := ⟨⟨j - 1, by omega⟩, by simp only; omega⟩
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  have hK' := hK.image continuous_subtype_val
  obtain ⟨S, hS, hSN, hred⟩ := reduce_N c hK' (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (conj_unif hΩ.1 (conj_near hn (R_fin (m := m) hh isCompact_adelicMaximalCompact)))
  obtain ⟨r', hD⟩ := R_diff (m := m) hε hσ hh isCompact_adelicMaximalCompact r
  obtain ⟨B1, c1, B10, hB1⟩ := sieg_ht ((hK'.union isCompact_singleton (t := {1})).mul hΩ.1)
    (isCompact_singleton (x := 1)) ht
  obtain ⟨J, hJ⟩ := exists_nat_ge (N + c1 * |r'|)
  obtain ⟨B, ε0, B0, e0, V, hV, hD1⟩ := hD (J + 1)
  obtain ⟨B', e', B0', e0', V', -, hD0'⟩ := hD 0
  have hD0 := fun φ a b x k c => hD0' φ a b x k c 0 [] le_rfl e0'.le rfl (by simp)
  simp only [List.map_nil, IteratedDifference₅] at hD0
  obtain ⟨δ, d0, hδ⟩ := real_near (conj_near hn hV)
  obtain ⟨R0, hR0⟩ := (hΩ.1.prod hS).exists_bound_of_continuousOn (f := fun p => mat (p.1⁻¹ * p.2⁻¹ * p.1))
    (mat_cont.comp (by fun_prop)).continuousOn
  set c3 := Real.exp (4 * n * |Real.log t| + |Real.log t|) * |R0| with hc3
  set a0 := c3 / min ε0 δ
  set x1 : ℝ := c1 * |r'| - (J + 1 : ℕ)
  set x2 : ℝ := c1 * |r'| - J
  refine ⟨max (B * c3 ^ (J + 1) * B1 ^ |r'| * t ^ (x1 + N)) (2 * (B' * B1 ^ |r'| * a0 ^ J * t ^ (x2 + N))),
    fun φ hφ hL y a ⟨ω, hω, τ, d, hd, k0, hk0, e, ha, hr⟩ => ?_⟩
  set nE := (eLpNorm (weightAux σ r φ) 2 (m.μ.restrict m.D)).toReal
  have nE0 : 0 ≤ nE := ENNReal.toReal_nonneg
  have ta : t ≤ a := (hr ⟨n, hn, le_rfl⟩).1.trans (hr ⟨n, hn, le_rfl⟩).2
  have ap := ht.trans_le ta
  set p := liftH C M (ω * mA d)
  have pp : prH C M p = ω * mA d := metaplecticProjection_lift _
  obtain ⟨k, rfl⟩ : ∃ k, y = p * k := ⟨p⁻¹ * y, by simp⟩
  have hk : prH C M k ∈ AdelicMaximalCompactSp S0 n := by
    rw [metaplecticProjection_mul, pp] at e; rwa [mul_left_cancel e]
  have ΦC := R_C hφ (hG φ hφ.1)
  have Φg := GenFn.gen ΦC.1.1
  set Φ := Rop m.μ h φ
  have nb : ∀ u ∈ Subtype.val '' K ∪ {1}, quotientNormSp (u * (ω * mA d)) ^ r' ≤ B1 ^ |r'| * a ^ (c1 * |r'|) := fun u hu =>
    nrm_le ap B10 (by simpa [mul_assoc] using hB1 _ ⟨u, hu, ω, hω, rfl⟩ 1 rfl τ d a hd hr)
  have f1 : Φ (p * k) = Φ (κ C M (1 : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n (c + 1))).1 * (p * k)) := by
    simpa using ((R_κ1 (C := C) (M := M) j2).ev Φg.isZ 1 (p * k)).symm
  obtain ⟨a', u', hu', eP⟩ := Ω_P hΩ hω d
  by_cases hab : a0 ≤ a
  · rw [f1]
    refine (mz q (S := {Y | Y.1 ∈ S}) (W := {w | w.1.1.1 = 1 ∧ ∀ x, Φ (x * κ C M w.1 * p * k) = Φ (x * p * k)})
      (f := fun u => Φ (κ C M u.1 * (p * k))) (j := J)
      (B := B * (c3 / a) ^ (J + 1) * nE * quotientNormSp (prH C M p) ^ r') (fun u hu => ?_)
      (fun Y hY w hw => by
        rwa [mul_assoc, show w * Y = Y * w from Subtype.ext (fin_comm (hSN _ hY).2 hw.1), inv_mul_cancel_left])
      (by simpa using cont_κ hn j2 ΦC.1.1 1 (p * k)) (fun γ hγ u => ?_) (fun w hw u => ?_) fun L h1 h2 => ?_).trans ?_
    · obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK hu, rfl⟩
      refine ⟨⟨_, rationalEmbedding_mem_adelicUnipotentRadicalSp.2 h1⟩, mem_ΓG.2 ⟨η, rfl⟩, ⟨Y, (hSN Y h2).1⟩, h2, ⟨w, h4⟩, ⟨h5, fun x => ?_⟩,
        Subtype.ext h6⟩
      have h7 : (ω⁻¹ * w * ω).1.1 = 1 := by simp [h5]
      obtain ⟨y, b1, b2, b3⟩ := h3 ω hω _ j2 w h4 p a' u' hu' (pp.trans eP) (by
        rw [pp, _root_.mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc w, ← mul_assoc ω⁻¹, ← mul_assoc ω⁻¹,
          fin_comm (finitePart_levi_eq_one_of_isArchimedeanDiagonal hd) h7, inv_mul_cancel_left])
      rw [b3 Φ Φg]
      exact b1 (by rw [b2, h7]) φ (GenFn.gen hφ.1.1) _ k hk
    · obtain ⟨η, hη⟩ := mem_ΓG.1 hγ
      have := (R_κκ (C := C) (M := M) j2 γ.2 u.2).ev Φg.isZ 1 (p * k)
      simp only [one_mul] at this
      rw [Subgroup.coe_mul, this, mul_assoc, ΦC.2 _ _ (by rwa [adelicProj_canonicalLift j2 γ.2]), ← hη,
        eps_κ hε j2 (rationalEmbedding_mem_adelicUnipotentRadicalSp.1 (hη ▸ γ.2)), one_mul]
    · have := (R_κκ (C := C) (M := M) j2 u.2 w.2).ev Φg.isZ 1 (p * k)
      simp only [one_mul] at this
      rw [Subgroup.coe_mul, this, ← mul_assoc, hw.2, mul_assoc]
    · have le : c3 / a ≤ min ε0 δ := by
        rw [div_le_iff₀ ap, mul_comm, ← div_le_iff₀ (lt_min e0 d0)]; exact hab
      have ex : ∀ Y : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n (c + 1)), Y.1 ∈ S → ∃ y, (y ∈ V ∧ dv (prH C M y)⁻¹ ≤ c3 / a) ∧
          ∀ x t, Φ (x * κ C M Y.1 * p * t) = Φ (x * p * y * t) := fun Y hY => by
        have dvb : dv ((ω * mA d)⁻¹ * Y.1 * (ω * mA d))⁻¹ ≤ c3 / a := by
          have := contract hd (conj_Ω hΩ hω (inv_mem Y.2)) fun x y hxy => gap (j := ⟨c + 1, j1, j2⟩) ht hr ha hxy
          rw [show ((ω * mA d)⁻¹ * Y.1 * (ω * mA d))⁻¹ = (mA d)⁻¹ * (ω⁻¹ * Y.1⁻¹ * ω) * mA d by group]
          refine this.trans ((mul_le_mul_of_nonneg_left ((hR0 (ω, Y.1) ⟨hω, hY⟩).trans (le_abs_self _))
            (Real.exp_pos _).le).trans_eq ?_)
          rw [hc3, neg_sub, sub_sub_eq_add_sub, add_comm, Real.exp_sub, Real.exp_log ap]; ring
        obtain ⟨y, b1, b2, b3⟩ := hδ _ (by simp [finitePart_mul₂, finitePart_inv, (hSN _ hY).2]) (dvb.trans (le.trans (min_le_right _ _)))
          _ j2 Y.1 Y.2 p a' u' hu' (pp.trans eP) (by rw [pp])
        exact ⟨y, ⟨b1, b2 ▸ dvb⟩, b3 Φ Φg⟩
      choose! y hy1 hy2 using ex
      simp only [← mul_assoc]
      refine (congrArg norm (iteratedDifference_canonicalLift_mul j2 (Subgroup.subtype _) (fun u => u.2) Φg p k L y
        fun Y hY => hy2 Y (h2 Y hY))).trans_le ?_
      refine hD1 φ hφ hL p k hk _ _ (by positivity) (le.trans (min_le_left _ _)) (by simp [h1]) fun z hz => ?_
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hz
      exact hy1 Y (h2 Y hY)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg ap.le _)) nE0)
      have b := nb 1 (.inr rfl)
      rw [one_mul, ← pp] at b
      have b2 := rpow_le_rpow_add_mul_rpow_neg (x := x1) (N := N) ht ta (by simp only [x1]; push_cast; linarith)
      calc _ ≤ B * (c3 / a) ^ (J + 1) * nE * (B1 ^ |r'| * a ^ (c1 * |r'|)) := by gcongr
        _ = B * c3 ^ (J + 1) * B1 ^ |r'| * a ^ x1 * nE := by
          simp only [x1]; rw [Real.rpow_sub ap, Real.rpow_natCast, div_pow]; ring
        _ ≤ B * c3 ^ (J + 1) * B1 ^ |r'| * (t ^ (x1 + N) * a ^ (-N)) * nE := by gcongr
        _ = _ := by ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg ap.le _)) nE0)
    have b : ∀ u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n (c + 1)), u.1 ∈ Subtype.val '' K ∪ {1} → ‖Φ (κ C M u.1 * (p * k))‖ ≤
        B' * B1 ^ |r'| * a0 ^ J * t ^ (x2 + N) * a ^ (-N) * nE := fun u hu => by
      have := hD0 φ hφ hL (κ C M u.1 * p) k hk
      rw [mul_one, mul_assoc, metaplecticProjection_mul, adelicProj_canonicalLift j2 u.2, pp] at this
      have b2 := rpow_le_rpow_add_mul_rpow_neg (x := x2) (N := N) ht ta (by simp only [x2]; linarith)
      have b3 := nb _ hu
      have b4 := (not_le.1 hab).le
      have b5 := ap.le.trans b4
      calc _ ≤ B' * 0 ^ 0 * nE * (B1 ^ |r'| * a ^ (c1 * |r'|)) := this.trans (by gcongr)
        _ = B' * B1 ^ |r'| * a ^ J * a ^ x2 * nE := by
          simp only [x2]; rw [Real.rpow_sub ap, Real.rpow_natCast]; field_simp
        _ ≤ B' * B1 ^ |r'| * a0 ^ J * (t ^ (x2 + N) * a ^ (-N)) * nE := by gcongr
        _ = _ := by ring
    have i := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := E) (by simp [q.2.2.1])
      fun u hu => b u (.inl ⟨u, hEK hu, rfl⟩)
    rw [Measure.real, q.2.2.1, ENNReal.toReal_one, mul_one] at i
    rw [f1]
    refine (norm_sub_le _ _).trans ((add_le_add (b 1 (.inr rfl)) i).trans_eq (by ring))
theorem inD (hε : IsEps C M ε) (hm : InMeas m) (hc : InConv m l ε) : SmoothedFormDecay m l ε := by
  intro ρ hρ du f hf S h r N
  have := hm.1
  have hG := (hc ρ hρ du f hf S).1 h
  choose B hB using fun j => decay_j S.hn hε S.hσ h.2 hG S.hΩ S.ht j (S.q j) r N
  have : Finite (MaximalParabolicIndex n) := (Set.finite_Icc 1 n).to_subtype
  obtain ⟨B0, h0⟩ := (Set.finite_range B).bddAbove
  refine ⟨B0, fun φ hφ y j a hs => ?_⟩
  have ap : 0 < a := by obtain ⟨-, -, τ, -, -, -, -, -, e, -⟩ := hs; rw [e]; exact Real.exp_pos _
  have e : (dataOf m l ε ρ f S).constantTerm₂ j (Rop m.μ h.1 φ) y = ∫ u in S.E j, Rop m.μ h.1 φ (κ C M u.1 * y) ∂S.ν j :=
    integral_congr_ae (.of_forall fun u => gen_κ j.2.2 u.2 (gen_R (GenFn.gen hφ.1.1.1)) y)
  refine le_trans (le_of_eq (congrArg (fun z => ‖Rop m.μ h.1 φ y - z‖) e)) ((hB j φ hφ.1 hφ.2 y a hs).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h0 ⟨j, rfl⟩) (Real.rpow_nonneg ap.le _))
    ENNReal.toReal_nonneg
end EisensteinContinuation.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.K
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 EisensteinContinuation.C EisensteinContinuation.D EisensteinContinuation.L
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {f : AdelicMetaplecticGroup C M → ℂ} {m : SymplecticMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
  {l : LeviMeasureData F S0 n}
theorem contract2 {τ : Fin n → ℝ} {d : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal τ d) {c : Fin n} {Z u : GA F S0 n}
    (hY : Z ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n (c + 1))) (hZ : ∀ w, ∃ b, Z.1.1 w = mS b) (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) {s : ℝ}
    (hs : ∀ a b, a ≤ c → c < b → s ≤ τ a - τ b) : dv ((mA d)⁻¹ * Z * mA d) ≤ Real.exp (-s) * ‖mat (u * Z)‖ := by
  have p : 0 ≤ Real.exp (-s) * ‖mat (u * Z)‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg p).2 fun w => (pi_norm_le_iff_of_nonneg p).2 fun x =>
    (pi_norm_le_iff_of_nonneg p).2 fun y => ?_
  show ‖((((mA d)⁻¹).1.1 w).val * (Z.1.1 w).val * ((mA d).1.1 w).val) x y - (1 : Matrix _ _ ℝ) x y‖ ≤ _
  rw [ad_re h, ad_re' h, mul_diagonal, diagonal_mul]
  by_cases hxy : maximalParabolicWeight n (c + 1) y < maximalParabolicWeight n (c + 1) x
  · rw [one_apply_ne (fun e => by simp [e] at hxy), sub_zero, mul_right_comm, ← Real.exp_add, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    obtain ⟨b, hb⟩ := hZ w
    obtain ⟨β, hβ⟩ := (exists_siegelUnipotent_components_of_mem_radical hu).1 w
    have le := (norm_le_pi_norm (mat (u * Z) w x) y).trans
      ((norm_le_pi_norm (mat (u * Z) w) x).trans (norm_le_pi_norm (mat (u * Z)) w))
    have ev : mat (u * Z) w x y = ((nS β).val * (mS b).val) x y := by rw [← hb, ← hβ]; rfl
    rw [ev, siegelUnipotent_val, siegelLevi_val, fromBlocks_multiply] at le
    rw [hb, siegelLevi_val]
    rcases x with x | x <;> rcases y with y | y <;> simp only [maximalParabolicWeight, Sum.elim_inl, Sum.elim_inr] at hxy
    · refine mul_le_mul (Real.exp_le_exp.2 ?_) (by simpa using le) (norm_nonneg _) (Real.exp_pos _).le
      have := hs x y (by rw [Fin.le_def]; split_ifs at hxy <;> omega) (by rw [Fin.lt_def]; split_ifs at hxy <;> omega)
      simp only [lam, Sum.elim_inl]; linarith
    · simpa using p
    · simpa using p
    · refine mul_le_mul (Real.exp_le_exp.2 ?_) (by simpa using le) (norm_nonneg _) (Real.exp_pos _).le
      have := hs y x (by rw [Fin.le_def]; split_ifs at hxy <;> omega) (by rw [Fin.lt_def]; split_ifs at hxy <;> omega)
      simp only [lam, Sum.elim_inr]; linarith
  · rw [(mem_adelicRadicalSp_iff.1 hY).1 w x y (not_lt.1 hxy), one_apply]
    split_ifs with e
    · subst e; simpa [← Real.exp_add] using p
    · simpa using p
theorem ht2 [NeZero n] {K : Set (GA F S0 n)} (hK : IsCompact K) (r : ℝ) : ∃ B c : ℝ, 0 ≤ B ∧ 0 ≤ c ∧ ∀ ω ∈ K,
    ∀ τ d H, IsArchimedeanDiagonal τ d → (∀ i, |τ i| ≤ H) → quotientNormSp (ω * mA d) ^ r ≤ B * Real.exp (c * H) := by
  obtain ⟨C1, h1⟩ := htA_bdd hK
  set e := Fintype.card (InfinitePlace F)
  set A : ℝ := (2 * n) ^ e
  refine ⟨(1 + A * |C1|) ^ |r|, e * |r|, by positivity, by positivity, fun ω hω τ d H hd hH => ?_⟩
  have X1 : 1 ≤ Real.exp H ^ e := one_le_pow₀ (Real.one_le_exp ((abs_nonneg _).trans (hH ⟨0, NeZero.pos n⟩)))
  have e3 := ad_ht hd (H := H) fun y => by
    rcases y with y | y
    exacts [(abs_le.1 (hH y)).2, neg_le.1 (abs_le.1 (hH y)).1]
  have e4 := (htA_mul ω (mA d)).trans (mul_le_mul_of_nonneg_left (mul_le_mul ((h1 ω hω).trans (le_abs_self _)) e3
    (htA_pos _).le (abs_nonneg _)) (by positivity))
  refine (nrm_le (B := 1 + A * |C1|) (c := e) (Real.exp_pos H) (by positivity) (by nlinarith)).trans_eq ?_
  rw [← Real.exp_mul, mul_comm H]
theorem th_κ {θ : AdelicMetaplecticGroup C M → ℂ} (h : IsTh θ) {j} (hj : j ≤ n) {Y} (hY : Y ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)) (x) :
    θ (κ C M Y * x) = θ x := by
  obtain ⟨l1, l2⟩ := lev_spec hj hY
  rw [κ, uH, mul_assoc, mul_assoc, h.2.1, h.2.1, h.2.2 _ l2, GlobalIntertwining.γH_N l1, GlobalIntertwining.abDet_N l1, abDet_one]
  simp [γ1_inv, ← mul_assoc, isKernelSign_leviLift_one.2]
theorem pInv_dsc (hε : IsEps C M ε) {Φ θ : AdelicMetaplecticGroup C M → ℂ} (h : Φ ∈ 𝒞 ε f) (hθ : IsTh θ) : IsRationalParabolicInvariant (dsc Φ θ) := fun a b g => by
  have hb : ιG S0 (nS b) ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) := rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (mem_siegelRadical_iff.2 ⟨_, rfl⟩)
  have p1 : prH C M (mH C M (rationalToAdelicGL₃ a)) ∈ ΓG S0 n := by rw [metaplecticProjection_leviLift, mA_ratGL_eq_siegelLevi]; exact mem_ΓG.2 ⟨_, rfl⟩
  have p2 : prH C M (nH C M (ιG S0 (nS b))) ∈ ΓG S0 n := by rw [metaplecticProjection_unipotentLift hb]; exact mem_ΓG.2 ⟨_, rfl⟩
  have e : ιG S0 (mS a * nS b) * g = prH C M (mH C M (rationalToAdelicGL₃ a) * (nH C M (ιG S0 (nS b)) * liftH C M g)) := by
    rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_unipotentLift hb, metaplecticProjection_lift, mA_ratGL_eq_siegelLevi, ιG_mul, mul_assoc]
  rw [e, descendedProduct_proj h.1.1 hθ.1, h.2 _ _ p1, h.2 _ _ p2, hθ.2.1, hθ.2.2 _ hb, eps_m hε, eps_n hε, adelicAbsDet_rationalGL, dsc]
  have := AdelicThetaCover.γH_ne (C := C) (M := M) (rationalToAdelicGL₃ a)
  simp only [Real.one_rpow, Complex.ofReal_one]; field_simp
theorem cT_eq_integral_canonicalLift_mul (S : Setup C M) (j : MaximalParabolicIndex n) {Φ : AdelicMetaplecticGroup C M → ℂ} (h : Gen Φ) (y) :
    cT S j Φ y = ∫ u in S.E j, Φ (κ C M u.1 * y) ∂S.ν j :=
  integral_congr_ae (.of_forall fun u => gen_κ j.2.2 u.2 h y)
set_option maxHeartbeats 800000 in
theorem rapid_P [m.μ.IsMulRightInvariant] (e2 : E2Siegel F S0) (hε : IsEps C M ε) (S : Setup C M) {h : AdelicMetaplecticGroup C M → ℂ}
    (hh : IsTest f h) {r φ} (hφ : φ ∈ 𝒞 ε f) (hL : MemLp (weightAux S.σ r φ) 2 (m.μ.restrict m.D))
    (ΦC : Rop m.μ h φ ∈ 𝒞 ε f) (ΨG : GenFn C M (cT S ⟨n, S.hn, le_rfl⟩ (Rop m.μ h φ)))
    (hQ : ∀ j ≠ ⟨n, S.hn, le_rfl⟩, cT S j (Rop m.μ h φ) = 0) (x : AdelicMetaplecticGroup C M)
    (hΓ : ∀ γ ∈ (ΓL F S0 _).subgroupOf (G1 F S0 _), ∀ g, metaplecticLeviRestriction (cT S ⟨n, S.hn, le_rfl⟩ (Rop m.μ h φ)) x (γ * g) =
      metaplecticLeviRestriction (cT S ⟨n, S.hn, le_rfl⟩ (Rop m.μ h φ)) x g) :
    Rapid (metaplecticLeviRestriction (cT S ⟨n, S.hn, le_rfl⟩ (Rop m.μ h φ)) x) := by
  have hn := S.hn
  have : NeZero n := ⟨by omega⟩
  set pn : MaximalParabolicIndex n := ⟨n, S.hn, le_rfl⟩
  have q : IsQ (ΓG S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) _ _ := S.q pn
  have Φg := GenFn.gen ΦC.1.1
  have Ψg := GenFn.gen ΨG
  obtain ⟨ω, Ω, hω, hΩ, hN, D, D0, H⟩ := rapid_of (n := n) e2
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  have hKx : IsCompact (mA '' Ω * {prH C M x}) := (hΩ.image E4.continuous_adelicSiegelLevi).mul isCompact_singleton
  obtain ⟨r', hD⟩ := R_diff (m := m) hε S.hσ hh hKx r
  have hfin := R_fin (m := m) hh hKx
  obtain ⟨B1, c1, B10, c10, hB1⟩ := ht2 ((hK.image continuous_subtype_val).mul (hω.image E4.continuous_adelicSiegelLevi)) r'
  set nE := (eLpNorm (weightAux S.σ r φ) 2 (m.μ.restrict m.D)).toReal
  have nE0 : 0 ≤ nE := ENNReal.toReal_nonneg
  set Φ := Rop m.μ h φ
  set Ψ := cT S pn Φ
  have ΨD : ∀ j : ℕ, ∃ B ε0 : ℝ, 0 ≤ B ∧ 0 < ε0 ∧ ∃ V ∈ 𝓝 (1 : AdelicMetaplecticGroup C M), ∀ υ ∈ ω, ∀ τ d H, IsArchimedeanDiagonal τ d → (∀ i, |τ i| ≤ H) →
      ∀ p k, prH C M p = mA υ * mA d → prH C M k ∈ mA '' Ω * {prH C M x} → ∀ (e : ℝ) (l : List (AdelicMetaplecticGroup C M)), 0 ≤ e →
      e ≤ ε0 → l.length = j → (∀ y ∈ l, y ∈ V ∧ dv (prH C M y)⁻¹ ≤ e) →
      ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => Ψ (p * y * k)) 1‖ ≤ B * e ^ j * Real.exp (c1 * H) := fun j => by
    obtain ⟨B, ε0, B0, e0, V, hV, hD1⟩ := hD j
    refine ⟨B * nE * B1, ε0, by positivity, e0, V, hV, fun υ hυ τ d H hd hH p k pp hk e L a1 a2 a3 a4 => ?_⟩
    simp only [Ψ, cT_eq_integral_canonicalLift_mul S pn Φg]
    rw [(iteratedDifference_integral (fun y => q.integrableOn (by simpa using cont_κ hn le_rfl ΦC.1.1 1 (p * y * k))) _ 1).2]
    have i := norm_setIntegral_le_of_norm_le_const (μ := S.ν pn) (s := S.E pn) (by rw [q.2.2.1]; simp)
      (f := fun u => IteratedDifference₅ (L.map fun y u => u * y) (fun y => Φ (κ C M u.1 * (p * y * k))) 1)
      (C := B * nE * B1 * e ^ j * Real.exp (c1 * H)) fun u hu => by
        have := hD1 φ hφ hL (κ C M u.1 * p) k hk e L a1 a2 a3 a4
        rw [metaplecticProjection_mul, adelicProj_canonicalLift le_rfl u.2, pp, ← mul_assoc u.1] at this
        simp only [mul_assoc (κ C M u.1)] at this
        refine this.trans ((mul_le_mul_of_nonneg_left (hB1 _ ⟨_, ⟨u, hEK hu, rfl⟩, _, ⟨υ, hυ, rfl⟩, rfl⟩ τ d H hd hH)
          (by positivity)).trans_eq (by ring))
    rwa [Measure.real, q.2.2.1, ENNReal.toReal_one, mul_one] at i
  have sp : ∀ (g : NormOneAdelicGL F S0 n) υ d, ∀ k ∈ Ω, g.1 = υ * d * k → ∃ p k', prH C M p = mA υ * mA d ∧
      prH C M k' ∈ mA '' Ω * {prH C M x} ∧ ‖metaplecticLeviRestriction Ψ x g‖ = ‖Ψ (p * k')‖ := fun g υ d k hk e =>
    ⟨liftH C M (mA υ * mA d), (liftH C M (mA υ * mA d))⁻¹ * (mH C M g.1 * x), metaplecticProjection_lift _,
      ⟨_, ⟨k, hk, rfl⟩, _, rfl, by simp [metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_lift, metaplecticProjection_leviLift, e, adelicSiegelLevi_mul, mul_assoc]⟩, by
      rw [metaplecticLeviRestriction, norm_mul, norm_inv, AdelicThetaCover.γH_norm, inv_one, one_mul, mul_inv_cancel_left]⟩
  obtain ⟨B', e', B0', e0', V', -, hD0'⟩ := ΨD 0
  have hD0 := fun υ a τ d H b c p k e f => hD0' υ a τ d H b c p k e f 0 [] le_rfl e0'.le rfl (by simp)
  simp only [List.map_nil, IteratedDifference₅, mul_one, pow_zero] at hD0
  refine H _ hΓ (fun H => ⟨_, fun g υ hυ k hk τ d hd e hH => by
    obtain ⟨p, k', a, b, c⟩ := sp g υ d k hk e
    exact c ▸ hD0 υ hυ τ d H hd hH p k' a b⟩) fun c c' N hc => ?_
  have j2 : (c : ℕ) + 1 ≤ n := c.2
  have q1 : IsQ (ΓG S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n (c + 1))) _ _ := S.q ⟨c + 1, by omega, j2⟩
  obtain ⟨ν', E', q'⟩ := exists_isQ_adelicRadicalGL (F := F) (S0 := S0) c
  obtain ⟨K1, hK1, hEK1⟩ := q1.2.2.2
  obtain ⟨T, hT, hTN, hred⟩ := reduce_N c (hK1.image continuous_subtype_val) (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (conj_unif (hω.image E4.continuous_adelicSiegelLevi) (conj_near hn hfin))
  obtain ⟨J, hJ⟩ := exists_nat_ge (N + c1 * n)
  obtain ⟨B, ε0, B0, e0, V, hV, hD1⟩ := ΨD (J + 1)
  obtain ⟨δ, d0, hδ⟩ := real_near (conj_near hn hV)
  obtain ⟨R0, hR0⟩ := (hω.prod hT).exists_bound_of_continuousOn (f := fun p => mat ((mA p.1)⁻¹ * p.2⁻¹ * mA p.1))
    (mat_cont.comp (((E4.continuous_adelicSiegelLevi.comp continuous_fst).inv.mul continuous_snd.inv).mul
      (E4.continuous_adelicSiegelLevi.comp continuous_fst))).continuousOn
  have k0 := lt_min e0 d0
  refine ⟨(B + B' / min ε0 δ ^ (J + 1)) * |R0| ^ (J + 1) * Real.exp (c1 * D),
    fun g υ hυ k hk τ d s hd e s0 hH hs => ?_⟩
  obtain ⟨p, k', pp, hk', ee⟩ := sp g υ d k hk e
  rw [ee]
  set e1 := Real.exp (-s) * |R0|
  have fin : ∀ B2, 0 ≤ B2 → B2 ≤ B + B' / min ε0 δ ^ (J + 1) → B2 * e1 ^ (J + 1) * Real.exp (c1 * (D + n * s)) ≤
      (B + B' / min ε0 δ ^ (J + 1)) * |R0| ^ (J + 1) * Real.exp (c1 * D) * Real.exp (-N * s) := fun B2 b0 b1 => by
    have : Real.exp (-s) ^ (J + 1) * Real.exp (c1 * (D + n * s)) ≤ Real.exp (c1 * D) * Real.exp (-N * s) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast; nlinarith [mul_le_mul_of_nonneg_right hJ s0]
    calc _ = B2 * |R0| ^ (J + 1) * (Real.exp (-s) ^ (J + 1) * Real.exp (c1 * (D + n * s))) := by
          simp only [e1]; ring
      _ ≤ (B + B' / min ε0 δ ^ (J + 1)) * |R0| ^ (J + 1) * (Real.exp (c1 * D) * Real.exp (-N * s)) := by gcongr
      _ = _ := by ring
  by_cases hab : e1 ≤ min ε0 δ
  swap
  · refine (hD0 υ hυ τ d _ hd hH p k' pp hk').trans (le_trans ?_ (fin (B' / min ε0 δ ^ (J + 1)) (by positivity)
      (by linarith)))
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ k0.le (not_le.1 hab).le _) B0'
  obtain ⟨θ, hθ, θ1⟩ := exists_th hn (p * k')
  obtain ⟨a1, a2, a3⟩ := average_continuous_and_invariant q (continuous_dsc_of_genFn ΦC.1.1 hθ.1) (pInv_dsc hε ΦC hθ)
  have fe : ∀ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n (c + 1)), Ψ (κ C M u * (p * k')) =
      av (S.ν pn) (S.E pn) (dsc Φ θ) (u * prH C M (p * k')) := fun u hu => by
    have := cT_mul_eq_integral_dsc S pn ΦC.1.1 hθ (κ C M u * (p * k'))
    rwa [th_κ hθ j2 hu, θ1, mul_one, metaplecticProjection_mul _ (p * k'), adelicProj_canonicalLift j2 hu] at this
  have mB : mA υ ∈ adelicUnipotentRadicalSp S0 (wtB n) := mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w => siegelLevi_mem_unipotentRadical_wtB_iff.2 ((GlobalIntertwining.leviUnipotentRadical_mem_iff.1 (hN υ hυ)).1.map _),
    fun w => siegelLevi_mem_unipotentRadical_wtB_iff.2 ((GlobalIntertwining.leviUnipotentRadical_mem_iff.1 (hN υ hυ)).1.map _), siegelLevi_mem_unipotentRadical_wtB_iff.2 (GlobalIntertwining.leviUnipotentRadical_mem_iff.1 (hN υ hυ)).2⟩
  have eP : prH C M p = mA (υ * d) * 1 := by rw [pp, adelicSiegelLevi_mul, mul_one]
  have NB : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n (c + 1)) ≤ adelicUnipotentRadicalSp S0 (wtB n) := (Q_le c).trans (N'_le c)
  have z := (integral_average_eq_zero_of_cuspidal q (continuous_dsc_of_genFn ΦC.1.1 hθ.1) (pInv_dsc hε ΦC hθ) ⟨c', hc⟩ q1 q' (fun y => by
    have := cT_mul_eq_integral_dsc S ⟨c + 1, by omega, j2⟩ ΦC.1.1 hθ (liftH C M y)
    rw [hQ _ (fun e => by
        have : (c : ℕ) + 1 = n := congrArg Subtype.val e
        have := c'.2; have := Fin.lt_def.1 hc; omega),
      metaplecticProjection_lift] at this
    simpa using this.symm) (prH C M (p * k'))).2
  have := mz q1 (S := {Y | fiP Y.1 = 1 ∧ (∀ w, ∃ b, Y.1.1.1 w = mS b) ∧ ∃ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), Y.1 * u ∈ T})
    (W := {w' | ∃ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∃ w ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n (c + 1)), w.1.1 = 1 ∧
      (∀ x, Ψ (x * κ C M w * p * k') = Ψ (x * p * k')) ∧ w'.1 = u * w})
    (f := fun u => Ψ (κ C M u.1 * (p * k'))) (j := J) (B := B * e1 ^ (J + 1) * Real.exp (c1 * (D + n * s)))
    (fun u hu => ?_) (fun Y hY w' hw => ?_) (by simpa using cont_κ hn j2 ΨG 1 (p * k'))
    (fun γ hγ u => ?_) (fun w' hw u => ?_) fun L h1 h2 => ?_
  · simp only [fun u : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n (c + 1)) => fe u.1 u.2, z, sub_zero] at this
    rw [OneMemClass.coe_one, ← fe _ (one_mem _)] at this
    have f1 := (R_κ1 (C := C) (M := M) j2).ev Ψg.isZ 1 (p * k')
    simp only [one_mul] at f1
    exact (f1 ▸ this).trans (fin B B0 (le_add_of_nonneg_right (by positivity)))
  · obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK1 hu, rfl⟩
    obtain ⟨ρ, b1, u0, b2, b3⟩ := dec (Q_le c (hTN Y h2).1)
    have eY : Y = reP (mA ρ) * reP u0 := by
      rw [← realPart_mul_finitePart Y, (hTN Y h2).2, mul_one, b3]; simp [reP]
    have m1 := realPart_mem_adelicRadical (R_le_Q b1)
    have m2 : reP u0 ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n (c + 1)) := by
      have := mul_mem (inv_mem m1) (hTN Y h2).1
      rwa [eY, inv_mul_cancel_left] at this
    refine ⟨⟨_, rationalEmbedding_mem_adelicUnipotentRadicalSp.2 h1⟩, mem_ΓG.2 ⟨η, rfl⟩, ⟨_, m1⟩, ⟨rfl, fun w => ⟨_, rfl⟩, _, realPart_mem_adelicRadical b2, eY ▸ h2⟩,
      ⟨_, mul_mem m2 h4⟩, ⟨_, realPart_mem_adelicRadical b2, w, h4, h5, fun x => ?_, rfl⟩,
      Subtype.ext (by simpa [eY, mul_assoc] using h6)⟩
    have h7 : ((mA υ)⁻¹ * w * mA υ).1.1 = 1 := by simp [h5]
    obtain ⟨y, b1, b2, b3⟩ := h3 _ ⟨υ, hυ, rfl⟩ _ j2 w h4 p _ _ (one_mem _) eP (by
      rw [pp, _root_.mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc w, ← mul_assoc (mA υ)⁻¹, ← mul_assoc (mA υ)⁻¹,
        fin_comm (finitePart_levi_eq_one_of_isArchimedeanDiagonal hd) h7, inv_mul_cancel_left])
    rw [b3 Ψ Ψg]
    simp only [Ψ, cT_eq_integral_canonicalLift_mul S pn Φg, ← mul_assoc]
    exact integral_congr_ae (.of_forall fun u => b1 (by rw [b2, h7]) φ (GenFn.gen hφ.1.1) _ k' hk')
  · obtain ⟨u, h1, w, h2, h3, h4, h5⟩ := hw
    refine ⟨_, borelRadical_conj_mem_maximalParabolicRadical (NB Y.2) h1, w, h2, h3, h4, ?_⟩
    show Y.1⁻¹ * w'.1 * Y.1 = _
    rw [h5, mul_assoc, mul_assoc u, fin_comm hY.1 h3]; group
  · rw [fe _ (γ * u).2, fe _ u.2, Subgroup.coe_mul, mul_assoc, a2.B hγ (NB γ.2)]
  · obtain ⟨u0, h1, w, h2, h3, h4, h5⟩ := hw
    have m2 : u.1 * u0 ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n (c + 1)) := by
      have := mul_mem (u * w').2 (inv_mem h2)
      rwa [Subgroup.coe_mul, h5, ← mul_assoc, mul_inv_cancel_right] at this
    have := (R_κκ (C := C) (M := M) j2 m2 h2).ev Ψg.isZ 1 (p * k')
    simp only [one_mul] at this
    rw [Subgroup.coe_mul, h5, ← mul_assoc u.1, this, ← mul_assoc, h4, mul_assoc, fe _ m2, fe _ u.2,
      ← a3 _ (borelRadical_conj_mem_maximalParabolicRadical (inv_mem (NB u.2)) h1) (u.1 * _)]
    congr 1; group
  · have ex : ∀ Y : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n (c + 1)), (fiP Y.1 = 1 ∧ (∀ w, ∃ b, Y.1.1.1 w = mS b) ∧
        ∃ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), Y.1 * u ∈ T) → ∃ y, (y ∈ V ∧ dv (prH C M y)⁻¹ ≤ e1) ∧
        ∀ x t, Ψ (x * κ C M Y.1 * p * t) = Ψ (x * p * y * t) := fun Y ⟨y1, y2, u, y3, y4⟩ => by
      have dvb : dv ((mA υ * mA d)⁻¹ * Y.1 * (mA υ * mA d))⁻¹ ≤ e1 := by
        have := contract2 hd (borelRadical_conj_mem_maximalParabolicRadical mB (inv_mem Y.2)) (fun w => by
          obtain ⟨b, hb⟩ := y2 w
          exact ⟨_, by
            show (mS _)⁻¹ * (Y.1.1.1 w)⁻¹ * mS _ = _
            rw [hb, ← siegelLevi_inv, ← siegelLevi_inv, ← siegelLevi_mul, ← siegelLevi_mul]⟩) (borelRadical_conj_mem_maximalParabolicRadical mB (inv_mem y3)) hs
        rw [show ((mA υ * mA d)⁻¹ * Y.1 * (mA υ * mA d))⁻¹ = (mA d)⁻¹ * ((mA υ)⁻¹ * Y.1⁻¹ * mA υ) * mA d by group]
        refine this.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
          ((hR0 (υ, Y.1 * u) ⟨hυ, y4⟩).trans (le_abs_self _))) (Real.exp_pos _).le)
        congr 2; group
      obtain ⟨y, b1, b2, b3⟩ := hδ _ (by simp [finitePart_mul₂, finitePart_inv, y1]) (dvb.trans (hab.trans (min_le_right _ _)))
        _ j2 Y.1 Y.2 p _ _ (one_mem _) eP (by rw [pp])
      exact ⟨y, ⟨b1, b2 ▸ dvb⟩, b3 Ψ Ψg⟩
    choose! y hy1 hy2 using ex
    simp only [← mul_assoc]
    refine (congrArg norm (iteratedDifference_canonicalLift_mul j2 (Subgroup.subtype _) (fun u => u.2) Ψg p k' L y
      fun Y hY => hy2 Y (h2 Y hY))).trans_le ?_
    refine hD1 υ hυ τ d _ hd hH p k' pp hk' _ _ (by positivity) (hab.trans (min_le_left _ _)) (by simp [h1])
      fun z hz => ?_
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hz
    exact hy1 Y (h2 Y hY)
theorem constantTerm_mem_leviSpace (e2 : E2Siegel F S0) (hε : IsEps C M ε) (hm : InMeas m) (hs : InSpecL l) (hc : InConv m l ε) :
    All m l ε fun d => ∀ h r φ, d.InWeightedL2 r φ → (∀ j ≠ d.p, d.constantTerm₂ j (d.R h φ) = 0) → d.constantTerm₂ d.p (d.R h φ) ∈ d.𝒟 := by
  intro ρ hρ du f hf S h r φ hφ hQ
  have := hm.1
  have ΦC := R_C hφ.1 ((hc ρ hρ du f hf S).1 h φ hφ.1.1)
  set pn : MaximalParabolicIndex n := ⟨n, S.hn, le_rfl⟩
  have q : IsQ (ΓG S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) _ _ := S.q pn
  have ΨG := constantTerm_mem_ambientSpace hf S pn ΦC.1
  refine Submodule.subset_span ⟨ΨG, fun u hu x => ?_, fun x => ?_⟩
  · obtain ⟨θ, hθ, θ1⟩ := exists_th S.hn x
    have a := cT_mul_eq_integral_dsc S pn ΦC.1.1 hθ (nH C M u * x)
    have b := cT_mul_eq_integral_dsc S pn ΦC.1.1 hθ x
    rw [hθ.2.2 _ hu, metaplecticProjection_mul, metaplecticProjection_unipotentLift hu] at a
    rw [θ1, mul_one] at a b
    exact a.trans (((average_continuous_and_invariant q (continuous_dsc_of_genFn ΦC.1.1 hθ.1) (pInv_dsc hε ΦC hθ)).2.2 u hu _).trans b.symm)
  · obtain ⟨θ, hθ, θ1⟩ := exists_th S.hn x
    obtain ⟨a1, a2, a3⟩ := average_continuous_and_invariant q (continuous_dsc_of_genFn ΦC.1.1 hθ.1) (pInv_dsc hε ΦC hθ)
    have e := leviRestriction_constantTerm_eq_integral S pn ΦC.1.1 hθ θ1
    have hΓ : ∀ γ ∈ (ΓL F S0 _).subgroupOf (G1 F S0 _), ∀ g, metaplecticLeviRestriction (cT S pn (Rop m.μ h.1 φ)) x (γ * g) =
        metaplecticLeviRestriction (cT S pn (Rop m.μ h.1 φ)) x g := fun γ hγ g => by
      obtain ⟨δ, hδ⟩ := mem_ΓL.1 hγ
      have := a2 δ 0 (mA g.1 * prH C M x)
      rw [siegelUnipotent_zero₂, mul_one, ← mA_ratGL_eq_siegelLevi, hδ, ← mul_assoc, ← adelicSiegelLevi_mul] at this
      rw [e, e]; exact this
    have ra := rapid_P e2 hε S h.2 hφ.1 hφ.2 ΦC ΨG.1 hQ x hΓ
    have c := continuous_leviRestriction_constantTerm S pn ΦC.1.1 x
    refine ⟨⟨c, hΓ, ?_, ?_⟩, ra⟩
    · obtain ⟨B, hB⟩ := ra 0
      have := isFiniteMeasure_restrict.2 hs.2.1.ne
      exact MemLp.of_bound c.aestronglyMeasurable B (.of_forall fun a => (hB a).trans_eq (by simp))
    · rintro _ ⟨c, ⟨c', hc'⟩, rfl⟩ ν' E' q' g
      have j2 : (c : ℕ) + 1 ≤ n := c.2
      refine Eq.trans ?_ (integral_average_eq_zero_of_cuspidal q (continuous_dsc_of_genFn ΦC.1.1 hθ.1) (pInv_dsc hε ΦC hθ) ⟨c', hc'⟩ (S.q ⟨c + 1, by omega, j2⟩) q'
        (fun y => ?_) (mA g.1 * prH C M x)).1
      · refine integral_congr_ae (.of_forall fun r => (e _).trans ?_)
        simp only [av, Subgroup.coe_mul, adelicSiegelLevi_mul, mul_assoc]
        rfl
      · have := cT_mul_eq_integral_dsc S ⟨c + 1, by omega, j2⟩ ΦC.1.1 hθ (liftH C M y)
        have z : cT S ⟨c + 1, by omega, j2⟩ (Rop m.μ h.1 φ) = 0 := hQ _ fun e => by
          have : (c : ℕ) + 1 = n := congrArg Subtype.val e
          have := c'.2; have := Fin.lt_def.1 hc'; omega
        rw [z, metaplecticProjection_lift] at this
        simpa using this.symm
end EisensteinContinuation.K
end
end
