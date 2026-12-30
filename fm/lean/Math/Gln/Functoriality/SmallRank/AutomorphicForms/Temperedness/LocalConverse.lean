import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.TemperedBound
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.MatrixCoefficientDecay
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg.LocalConverseAbstract
open AdelicSymplecticBasics (Fv toV)
theorem riesz {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (p : ∀ a, a ≠ 0 → 0 < (B a a).re)
    (F : Submodule ℂ V) [FiniteDimensional ℂ F] (l : V →ₗ[ℂ] ℂ) : ∃ y ∈ F, ∀ z ∈ F, B z y = l z := by
  have h := FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := fun y : F => (B.flip y.1).comp F.subtype) (K := l.comp F.subtype)
    (fun x hx => by
      have : B x.1 x.1 = 0 := (Submodule.mem_iInf _).1 hx x
      have e : x.1 = 0 := by
        by_contra e
        have := p _ e
        simp_all
      simp [e])
  suffices s : ∀ k ∈ Submodule.span ℂ (Set.range fun y : F => (B.flip y.1).comp F.subtype), ∃ y ∈ F, ∀ z : F, B z.1 y = k z by
    obtain ⟨y, a, b⟩ := s _ h
    exact ⟨y, a, fun z hz => b ⟨z, hz⟩⟩
  intro k hk
  induction hk using Submodule.span_induction with
  | mem k h => obtain ⟨y, rfl⟩ := h; exact ⟨y.1, y.2, fun z => rfl⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, h1, h2⟩ := ha
    obtain ⟨y', h3, h4⟩ := hb
    exact ⟨y + y', add_mem h1 h3, fun z => by simp [h2, h4]⟩
  | smul c a _ ha =>
    obtain ⟨y, h1, h2⟩ := ha
    exact ⟨conj c • y, F.smul_mem _ h1, fun z => by simp [h2]⟩
theorem meas {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsMulLeftInvariant] {J : Subgroup G} (hJ : IsOpen (J : Set G)) {ι : Type} [Fintype ι] (x : ι → G)
    (hx : ∀ a b, (x a)⁻¹ * x b ∈ J → a = b) {g : G → ℝ≥0∞} {e : ℝ≥0∞} (h : ∀ a, ∀ k ∈ J, e ≤ g (x a * k)) :
    Fintype.card ι * (e * ν J) ≤ ∫⁻ y, g y ∂ν := by
  let t : ι → Set G := fun a => (fun y => (x a)⁻¹ * y) ⁻¹' J
  have hm : ∀ a, MeasurableSet (t a) := fun a => (hJ.preimage (continuous_const.mul continuous_id)).measurableSet
  refine le_trans ?_ (setLIntegral_le_lintegral (⋃ a ∈ Finset.univ, t a) g)
  rw [lintegral_biUnion_finset (fun a _ b _ e => Set.disjoint_left.2 fun y h1 h2 => e (hx a b (by
    have := mul_mem (show (x a)⁻¹ * y ∈ J from h1) (inv_mem (show (x b)⁻¹ * y ∈ J from h2))
    simpa [mul_assoc] using this))) fun a _ => hm a, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.card_nsmul_le_sum _ _ _ fun a _ => ?_
  rw [← measure_preimage_mul ν (x a)⁻¹, ← setLIntegral_const]
  exact setLIntegral_mono' (hm a) fun y hy => by simpa using h a _ hy
theorem num {a Q : ℝ} (a0 : 0 < a) (Q0 : 0 < Q) {N : ℕ} (N0 : 0 < N)
    (h : ∀ p : ℝ, 2 < p → ∃ L I : ℝ, 0 < L ∧ ∀ j, Q ^ (N * j) * ((a ^ (N * j)) ^ p * L) ≤ I) : a ^ 2 * Q ≤ 1 := by
  have h1 : ∀ p : ℝ, 2 < p → a ^ p * Q ≤ 1 := fun p hp => by
    obtain ⟨L, I, L0, hI⟩ := h p hp
    by_contra hc
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (I / L) (one_lt_pow₀ (not_le.1 hc) N0.ne')
    have := hI j
    rw [← Real.rpow_pow_comm a0.le] at this
    rw [div_lt_iff₀ L0, ← pow_mul, mul_pow] at hj
    nlinarith
  have c : ContinuousAt (fun p : ℝ => a ^ p * Q) 2 := (Real.continuousAt_const_rpow a0.ne').mul continuousAt_const
  have := le_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 2))) (eventually_nhdsWithin_of_forall h1)
  simpa using this
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
theorem sep (M : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (b : ι → Fv K v), (Fintype.card ι : ℝ) = SymplecticTransfer.qv v ^ M ∧ (∀ a, ‖b a‖ ≤ 1) ∧
    ∀ a a', ‖b a - b a'‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ M → a = a' := by
  have : Finite (𝓞 K ⧸ v.asIdeal ^ M) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ v.ne_bot)
  refine ⟨𝓞 K ⧸ v.asIdeal ^ M, Fintype.ofFinite _, fun a => toV v ((a.out : 𝓞 K) : K), ?_, fun a => SymplecticTransfer.norm_toCompletion_integer_le_one _, fun a a' h => ?_⟩
  · rw [SymplecticTransfer.qv, ← Nat.cast_pow, ← map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply, @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]
  · rw [← Ideal.Quotient.mk_out a, ← Ideal.Quotient.mk_out a', Ideal.Quotient.eq, ← v.intValuation_le_pow_iff_mem]
    have e : ((a.out - a'.out : 𝓞 K) : K) = ((a.out : 𝓞 K) : K) - ((a'.out : 𝓞 K) : K) := by simp
    rw [← map_sub, ← e, ← SymplecticTransfer.norm_unif, ← norm_pow, Valued.toNormedField.norm_le_iff, map_pow, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif] at h
    rw [← v.valuation_of_algebraMap (K := K), ← v.valuedAdicCompletion_eq_valuation' ]
    refine le_trans h (le_of_eq ?_)
    rw [← WithZero.exp_nsmul]; simp
end RamanujanSelberg.LocalConverseAbstract
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
namespace LocalConverseAbstract
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {K : Type} [Field K] [NumberField K] {n i m : ℕ} {v : Pl K} {ρ : Rp (GLv (Fin n) v)} {B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ}
def nu (n i j : ℕ) : Fin n → ℤ := TemperedCasselmanBound₂.mu n i (n * j) + fun _ => -(i * j : ℤ)
theorem nu_det (hi : i ≤ n) (j : ℕ) : tG v (nu n i j) ∈ (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker := by
  have c : ∑ a : Fin n, (if a.val < i then (1 : ℤ) else 0) = i := by
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hi]
  have s : ∑ a, nu n i j a = 0 := by
    have : ∀ a, nu n i j a = (n * j : ℤ) * (if a.val < i then (1 : ℤ) else 0) - i * j := fun a => by
      simp only [nu, TemperedCasselmanBound₂.mu, Pi.add_apply]; split_ifs <;> simp [sub_eq_add_neg]
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, c]
    simp; ring
  refine MonoidHom.mem_ker.2 (Units.ext ?_)
  rw [GeneralLinearGroup.val_det_apply, uniformizerTorus_val, det_diagonal]
  have k : ∀ (S : Finset (Fin n)) (μ : Fin n → ℤ), ∏ a ∈ S, (SymplecticTransfer.unif v ^ μ a).val = (SymplecticTransfer.unif v ^ ∑ a ∈ S, μ a).val := fun S μ => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, _root_.zpow_add, Units.val_mul]
  rw [k, s]; simp
theorem key (hs : SymplecticTransfer.Smooth ρ.π) (hm : 0 < m) (hB : IsInvariantInnerProduct₂ ρ B) {x} (hx : x ∈ fx ρ.π ((glD v (Fin n)).J m)) (j : ℕ) :
    ∃ z ∈ fx ρ.π ((glD v (Fin n)).J m), z - ρ.π (tG v (nu n i j)) x ∈ cv ρ.π (SymplecticTransfer.unipotentRadicalGL (TemperedCasselmanBound₂.mu n i 1) (Fv K v)) ∧
      ∀ y ∈ fx ρ.π ((glD v (Fin n)).J m), ∀ k ∈ (glD v (Fin n)).J m, B (ρ.π (k * tG v (nu n i j)) x) y = B z y := by
  set D := glD v (Fin n)
  have et : D.t (nu n i j) = tG v (nu n i j) := D.φ_t trivial
  refine ⟨_, (D.Uop hs m (nu n i j) ⟨x, hx⟩).2, ?_, fun y hy k hk => ?_⟩
  · rw [← et]
    exact cv_mono inf_le_left (D.Uop_sub hs hm (ν := nu n i j) (μ := TemperedCasselmanBound₂.mu n i 1) trivial trivial (fun p hp a b e => hp a b (by
      simp only [nu, TemperedCasselmanBound₂.mu, Pi.add_apply, Pi.neg_apply] at e ⊢
      split_ifs at e ⊢ <;> omega)) ⟨x, hx⟩)
  · have iv : ∀ k ∈ D.J m, ∀ ξ, B (ρ.π k ξ) y = B ξ y := fun k hk ξ => by
      have := hB.1 k ξ y
      rwa [hy k hk] at this
    rw [pi_mul, iv k hk, D.Uop_val, et, eq_comm, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
    exact coinvariantsKer_le₂ (S := LinearMap.ker (B.flip y)) (fun j hj ξ => by simpa [sub_eq_zero] using iv j hj ξ) (ej_sub_mem_cv hs _ _)
theorem st (μ ν : Fin n → ℤ) : ∀ w ∈ cv ρ.π (SymplecticTransfer.unipotentRadicalGL μ (Fv K v)), ρ.π (tG v ν) w ∈ cv ρ.π (SymplecticTransfer.unipotentRadicalGL μ (Fv K v)) :=
  fun w => action_mem_coinvariantsKer_of_conj fun a => par_norm (tG_mem_levGL (ν := μ)).1
theorem supercuspidal_of_compactly_supported_coefficients (ad : SymplecticTransfer.Admis ρ.π) (hB : IsInvariantInnerProduct₂ ρ B) (h : ∀ y y', Cpt fun h => B (ρ.π h y) y') : AutomorphicRepresentationsGL.SCusp ρ := by
  rintro c ⟨b, hb⟩ y
  set D := glD v (Fin n)
  have e : (fun a : Fin n => if a ≤ c then (1 : ℤ) else 0) = TemperedCasselmanBound₂.mu n (c.val + 1) 1 := funext fun a => by
    simp [TemperedCasselmanBound₂.mu, Nat.lt_succ_iff]
  rw [e]
  by_contra hy
  obtain ⟨m, hm, hx⟩ := D.exists_mem_fixedVectors_congruence ad.1 y
  have := (D.adm_iff.1 ad).2 m hm
  let β := Module.finBasis ℂ (fx ρ.π (D.J m))
  obtain ⟨C, hC⟩ := (isCompact_iUnion fun s => h y (β s).1).bddAbove_image
    (f := fun g => ‖g.1.val b b‖) (((SymplecticTransfer.gl_entry_cont b b).comp continuous_subtype_val).norm.continuousOn)
  have hb' : c.val < b.val := hb
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C (one_lt_pow₀ (SymplecticTransfer.one_lt_residueCard₇ v) c.val.succ_ne_zero)
  obtain ⟨z, hz, h1, h2⟩ := key (i := c.val + 1) ad.1 hm hB hx j
  have z0 : z ≠ 0 := fun e => hy (by
    have := st _ (-nu n (c.val + 1) j) _ (neg_mem h1)
    rwa [e, zero_sub, neg_neg, tG_map_neg, pi_inv] at this)
  obtain ⟨s, hs⟩ : ∃ s, B z (β s).1 ≠ 0 := by
    by_contra hc
    have : (B z).comp (fx ρ.π (D.J m)).subtype = 0 := β.ext fun s => by simpa using not_exists.1 hc s
    have h3 : B z z = 0 := LinearMap.congr_fun this ⟨z, hz⟩
    have := hB.2.2 z z0
    simp [h3] at this
  have := hC ⟨⟨_, nu_det (i := c.val + 1) (by omega) j⟩, Set.mem_iUnion.2 ⟨s, subset_tsupport _ (by
    have := h2 _ (β s).2 1 (one_mem _)
    rw [one_mul] at this
    exact fun e => hs (this.symm.trans e))⟩, rfl⟩
  simp only [uniformizerTorus_val, diagonal_apply_eq, SymplecticTransfer.norm_unif_zpow, nu, TemperedCasselmanBound₂.mu, Pi.add_apply, if_neg (show ¬ b.val < c.val + 1 by omega),
    zero_add, neg_neg] at this
  rw [← pow_mul, ← zpow_natCast, Nat.cast_mul] at hj
  exact absurd this hj.not_ge
theorem fam (hm : 0 < m) (hi : i ≤ n) (j : ℕ) : ∃ (ι : Type) (_ : Fintype ι)
    (x : ι → (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker), (Fintype.card ι : ℝ) = (q v ^ (i * (n - i))) ^ (n * j) ∧
    (∀ a, ∃ k ∈ (glD v (Fin n)).J m, (x a).1 = k * tG v (nu n i j)) ∧
    ∀ a a', ((x a)⁻¹ * x a').1 ∈ (glD v (Fin n)).J m → a = a' := by
  obtain ⟨ι, _, b, h1, h2, h3⟩ := sep (v := v) (n * j)
  set D := glD v (Fin n)
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have ud : ∀ u : Blk n i → Fv K v, (uni u : GLv (Fin n) v) ∈ (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker := fun u =>
    MonoidHom.mem_ker.2 (Units.ext (SymplecticTransfer.Rad.det (wt := TemperedCasselmanBound₂.mu n i 1) fun a b h => by
      have : ¬ (a.val < i ∧ i ≤ b.val) := by
        simp only [TemperedCasselmanBound₂.mu] at h
        split_ifs at h <;> omega
      simp [uni, blk, dif_neg this]))
  let u : (Blk n i → ι) → Blk n i → Fv K v := fun f p => (SymplecticTransfer.unif v).val ^ m * b (f p)
  refine ⟨Blk n i → ι, inferInstance, fun f => ⟨_, mul_mem (ud (u f)) (nu_det hi j)⟩, ?_, fun f => ⟨_, ?_, rfl⟩, fun f f' h => ?_⟩
  · rw [Fintype.card_fun, UnipotentHeckeOperator.card_blk hi, Nat.cast_pow, h1, ← pow_mul, ← pow_mul, mul_comm]; rfl
  · refine (D.mem_J hm).2 fun a c => ?_
    show ‖(1 + blk (u f) - 1 : Matrix _ _ _) a c‖ ≤ _
    rw [add_sub_cancel_left]
    by_cases h : a.val < i ∧ i ≤ c.val
    · simp only [blk, of_apply, dif_pos h, u, norm_mul, norm_pow, SymplecticTransfer.norm_unif]
      exact mul_le_of_le_one_right (by positivity) (h2 _)
    · simp only [blk, of_apply, dif_neg h, norm_zero]; positivity
  · have e : ((uni (u f) : GLv (Fin n) v) * tG v (nu n i j))⁻¹ * (uni (u f') * tG v (nu n i j)) =
        tG v (-nu n i j) * uni (u f' - u f) * (tG v (-nu n i j))⁻¹ := by
      have : (uni (u f') : GLv (Fin n) v) = uni (u f) * uni (u f' - u f) := by rw [UnipotentHeckeOperator.uni_add]; congr 1; abel
      rw [this, tG_map_neg]; group
    have h4 : SymplecticTransfer.Cong v m (((uni (u f) : GLv (Fin n) v) * tG v (nu n i j))⁻¹ * (uni (u f') * tG v (nu n i j))).val :=
      (D.mem_J hm).1 h
    rw [e, uniformizerTorus_conj_val] at h4
    funext p
    have h5 := h4 p.1.1 p.1.2
    have e2 : ((-nu n i j) p.1.2 - (-nu n i j) p.1.1 : ℤ) = (n * j : ℕ) := by
      simp [nu, TemperedCasselmanBound₂.mu, p.2.1, p.2.2.not_gt]
    have e3 : ((uni (u f' - u f) : GLv (Fin n) v).val - 1) p.1.1 p.1.2 = (SymplecticTransfer.unif v).val ^ m * (b (f' p) - b (f p)) := by
      show (1 + blk (u f' - u f) - 1 : Matrix _ _ _) _ _ = _
      rw [add_sub_cancel_left]
      simp only [blk, of_apply, dif_pos p.2, u, Pi.sub_apply, mul_sub]
    rw [norm_torusConj_sub_one, e2, e3, norm_mul, norm_pow, SymplecticTransfer.norm_unif, zpow_natCast, mul_left_comm] at h5
    refine (h3 _ _ ?_).symm
    rw [inv_pow, ← mul_one (_⁻¹), le_inv_mul_iff₀ (by positivity)]
    exact (mul_le_iff_le_one_right (by positivity)).1 h5
theorem jb (g : ρ.Good) (ad : SymplecticTransfer.Admis ρ.π) (hB : IsInvariantInnerProduct₂ ρ B) (h : ∀ y y', L2e fun h => B (ρ.π h y) y') : CasselmanExponentBound₂ ρ := by
  intro i i0 hi ϖ hϖ y c hy he
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  obtain ⟨N, N0, hN⟩ := TemperedCasselmanBound₂.pow_fix g.1 (TemperedCasselmanBound₂.blockScalarDiagonal_uniformizerRatio_mem_integralGL (i := i) hϖ) y
  rw [TemperedCasselmanBound₂.jacquetModuleKernel_eq_coinvariantKernel Nat.one_pos] at hy he
  set W := cv ρ.π (SymplecticTransfer.unipotentRadicalGL (TemperedCasselmanBound₂.mu n i 1) (Fv K v))
  set D := glD v (Fin n)
  have st' : ∀ w ∈ W, ρ.π (blockScalarDiagonal i ϖ) w ∈ W := fun w => action_mem_coinvariantsKer_of_conj fun a => par_norm (show _ ∈ weightLeviGL v (TemperedCasselmanBound₂.mu n i 1) from
    mem_weightLeviGL.2 fun a b e => diagonal_apply_ne _ (fun e' => e (by rw [e']))).1
  have p : ∀ m : ℕ, ρ.π (blockScalarDiagonal i ϖ ^ m) y - c ^ m • y ∈ W := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      convert add_mem (st' _ ih) (W.smul_mem (c ^ m) he) using 1
      rw [pow_succ', map_mul]; simp [smul_sub, smul_smul, pow_succ]
  have hN' : ∀ k : ℕ, ρ.π ((blockScalarDiagonal i ((SymplecticTransfer.unif v)⁻¹ * ϖ) ^ N) ^ k) y = y := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pi_mul, hN, ih]
  have y0 : y ≠ 0 := fun e => hy (e ▸ zero_mem _)
  have p2 : ∀ j : ℕ, ∃ ω : ℂ, ‖ω‖ = 1 ∧ ρ.π (tG v (nu n i (N * j))) y - (ω * c ^ (n * (N * j))) • y ∈ W := fun j => by
    obtain ⟨ω, hω⟩ := D.cen_scalar g.1 g.2 (fun _ => -(i * (N * j : ℕ) : ℤ)) trivial fun _ _ _ => rfl
    rw [show D.t _ = tG v _ from D.φ_t trivial] at hω
    refine ⟨ω, ?_, ?_⟩
    · have e := congrArg norm (hB.1 (tG v fun _ => -(i * (N * j : ℕ) : ℤ)) y y)
      have b0 : ‖B y y‖ ≠ 0 := norm_ne_zero_iff.2 fun e => by simpa [e] using hB.2.2 y y0
      rw [hω] at e
      simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, map_smulₛₗ, smul_eq_mul, norm_mul, RCLike.norm_conj,
        ← mul_assoc, mul_eq_right₀ b0, RingHom.id_apply] at e
      exact (mul_self_eq_one_iff.1 e).resolve_right (by linarith [norm_nonneg ω])
    · have := p (n * (N * j))
      rw [TemperedCasselmanBound₂.blockScalarDiagonal_pow_eq_mul, pi_mul, show blockScalarDiagonal i ((SymplecticTransfer.unif v)⁻¹ * ϖ) ^ (n * (N * j)) = (blockScalarDiagonal i ((SymplecticTransfer.unif v)⁻¹ * ϖ) ^ N) ^ (n * j) by
        rw [← pow_mul, mul_left_comm], hN'] at this
      rw [nu, tG_map_add, pi_mul, hω]
      simpa [smul_sub, smul_smul] using W.smul_mem ω this
  obtain ⟨m, hm, hx⟩ := D.exists_mem_fixedVectors_congruence ad.1 y
  have := (D.adm_iff.1 ad).2 m hm
  obtain ⟨l, l0, hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  replace hl : ∀ w ∈ W, l w = 0 := fun w hw => by simpa [hl] using Submodule.mem_map_of_mem (f := l) hw
  obtain ⟨y', hy', hl'⟩ := riesz B hB.2.2 (fx ρ.π (D.J m)) l
  have := D.tg
  letI : MeasurableSpace (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker := borel _
  haveI : BorelSpace (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker := ⟨rfl⟩
  have : LocallyCompactSpace (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker :=
    CoefficientDecayFromExponents.MatrixCoefficientDecay.ker_compact.locallyCompactSpace_of_mem_nhds_of_group (x := 1)
      ((SymplecticTransfer.integralGLSubgroup_open.preimage continuous_subtype_val).mem_nhds (one_mem (SymplecticTransfer.IntegralGLSubgroup v (Fin n))))
  let J := (D.J m).subgroupOf (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker
  have hJ : IsOpen (J : Set (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker) := (D.J_open m).preimage continuous_subtype_val
  let ν : Measure (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker := Measure.haar
  have J0 : ν J ≠ 0 := (hJ.measure_pos ν ⟨1, one_mem J⟩).ne'
  have J1 : ν J ≠ ⊤ := ne_top_of_le_ne_top CoefficientDecayFromExponents.MatrixCoefficientDecay.ker_compact.measure_lt_top.ne (measure_mono fun x hx => by exact D.J_le m hx)
  have q0 : 0 < q v := SymplecticTransfer.residueCard_pos₃ v
  have fin := num (a := ‖c‖) (Q := q v ^ (i * (n - i))) (norm_pos_iff.2 c0) (by positivity) (N := n * N)
    (Nat.mul_pos (by omega) N0) fun r hr => by
    have r0 : 0 < r := by linarith
    have I := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := ENNReal.ofReal r) (by simpa using r0) ENNReal.ofReal_ne_top
      (MemLp.eLpNorm_lt_top (h y y' ν inferInstance r hr))
    rw [ENNReal.toReal_ofReal r0.le] at I
    refine ⟨‖l y‖ ^ r * (ν J).toReal, (∫⁻ x, ‖B (ρ.π x.1 y) y'‖ₑ ^ r ∂ν).toReal,
      mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 l0) _) (ENNReal.toReal_pos J0 J1), fun j => ?_⟩
    obtain ⟨ι, _, x, x1, x2, x3⟩ := fam (v := v) hm hi.le (N * j)
    obtain ⟨z, hz, z1, z2⟩ := key (i := i) ad.1 hm hB hx (N * j)
    obtain ⟨ω, w1, w2⟩ := p2 j
    have lz : l z = ω * c ^ (n * (N * j)) * l y := by simpa [sub_eq_zero] using hl _ (add_mem z1 w2)
    have M := meas ν hJ x x3 (g := fun x => ‖B (ρ.π x.1 y) y'‖ₑ ^ r) (e := ‖l z‖ₑ ^ r) fun a k hk => by
      obtain ⟨k', a1, a2⟩ := x2 a
      show _ ≤ ‖B (ρ.π ((x a).1 * k.1) y) y'‖ₑ ^ r
      rw [pi_mul, hx _ hk, a2, z2 _ hy' _ a1, hl' z hz]
    have M' := ENNReal.toReal_mono I.ne M
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm, ENNReal.toReal_natCast, x1, lz, norm_mul, norm_mul,
      w1, one_mul, norm_pow, Real.mul_rpow (by positivity) (by positivity), mul_assoc] at M'
    rwa [mul_assoc n]
  refine (sq_le_one_iff₀ (by positivity)).1 ?_
  rwa [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt q0.le]
end LocalConverseAbstract
theorem casselmanCriterionConverse_holds : CasselmanCriterionConverse := fun K _ _ n v ρ B g ad hB => ⟨LocalConverseAbstract.jb g ad hB, LocalConverseAbstract.supercuspidal_of_compactly_supported_coefficients ad hB⟩
end RamanujanSelberg
end
end
