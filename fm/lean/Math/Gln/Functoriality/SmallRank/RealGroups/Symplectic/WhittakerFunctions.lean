import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.WhittakerUniqueness
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.ExtensionFromFiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.AnalyticBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
theorem kFinite_smul_add {H : Type} [Group H] [TopologicalSpace H] {E : URep H} {K : Set H} (c : ℂ) {u u' : E.E}
    (h : E.IsKFiniteVector K u) (h' : E.IsKFiniteVector K u') : E.IsKFiniteVector K (c • u + u') := by
  unfold URep.IsKFiniteVector at *
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => E.ρ k u) '' K) ⊔
    Submodule.span ℂ ((fun k => E.ρ k u') '' K)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  simp only [map_add, map_smul]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩))
    (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem kFinite_zero {H : Type} [Group H] [TopologicalSpace H] {E : URep H} {K : Set H} : E.IsKFiniteVector K 0 := by
  unfold URep.IsKFiniteVector
  refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, -, rfl⟩; simp
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {σ : Submodule ℂ (GA F S0 n → ℂ)}
  {E : URep (SAdicSymplecticGroup F S0 n)} {j : E.E →ₗ[ℂ] (GA F S0 n → ℂ)}
def jR (g : SAdicSymplecticGroup F S0 n) : GA F S0 n := (g, 1)
theorem continuous_localProductEmbedding : Continuous (jR : SAdicSymplecticGroup F S0 n → _) := continuous_id.prodMk continuous_const
theorem emb_conv (hM : InMeas m) (hσ : IsCusp m σ) (hj : Emb m σ E j) {u} (hu : E.IsKFiniteVector (SemilocalMaximalCompact S0 n) u)
    {η : SAdicSymplecticGroup F S0 n → ℂ} (hη : Continuous η) (hs : HasCompactSupport η)
    (hb : ∃ C, ∀ g, ‖j u g‖ ≤ C) (hu' : E.IsKFiniteVector (SemilocalMaximalCompact S0 n) (∫ g, η g • E.ρ g u ∂haarAny _)) :
    j (∫ g, η g • E.ρ g u ∂haarAny _) = WhittakerL2Bounds.conv (haarAny _) jR η (j u) := by
  have := m.haar
  have := hM.1
  set u' := ∫ g, η g • E.ρ g u ∂haarAny _ with e'
  have iη : Integrable η (haarAny _) := hη.integrable_of_hasCompactSupport hs
  have c1 := hσ.1.1 (hj u hu).1
  have c2 := hσ.1.1 (hj u' hu').1
  have c3 := WhittakerL2Bounds.conv_C2 m.fd continuous_localProductEmbedding.measurable iη (.of_bdd hb) c1
  have cj : ∀ {f : GA F S0 n → ℂ}, MemLp f 2 (m.μ.restrict m.D) →
      MemLp (fun x => starRingEnd ℂ (f x)) 2 (m.μ.restrict m.D) := fun h => h.star
  have rtm : ∀ {f}, f ∈ C2 (ΓG S0 n) (𝒩G S0 n) m.μ m.D → ∀ y, MemLp (fun x => f (x * y)) 2 (m.μ.restrict m.D) :=
    fun h y => by
      rw [memLp_iff, WhittakerL2Bounds.eLpNorm_mul_right_restrict m.fd h.2.1]; exact h.2.2.1
  have pr : ∀ f, MemLp f 2 (m.μ.restrict m.D) → ∫ x in m.D, WhittakerL2Bounds.conv (haarAny _) jR η (j u) x * f x ∂m.μ =
      ∫ g, η g * ∫ x in m.D, j u (x * jR g) * f x ∂m.μ ∂haarAny _ := fun f hf =>
    WhittakerL2Bounds.pair iη (WhittakerL2Bounds.measurable_uncurry_mul_right continuous_localProductEmbedding.measurable c1.1) c1.2.2.1.eLpNorm_ne_top (fun g _ => (WhittakerL2Bounds.eLpNorm_mul_right_restrict m.fd c1.2.1 _).le) hf
  have im : ∀ {f f' : GA F S0 n → ℂ}, MemLp f 2 (m.μ.restrict m.D) → MemLp f' 2 (m.μ.restrict m.D) →
      Integrable (fun x => f x * f' x) (m.μ.restrict m.D) := fun a b => a.integrable_mul b
  have sw : ∀ f f' : GA F S0 n → ℂ, ∫ x in m.D, f x * starRingEnd ℂ (f' x) ∂m.μ = 0 →
      ∫ x in m.D, f' x * starRingEnd ℂ (f x) ∂m.μ = 0 := fun f f' h => by
    have := congrArg (starRingEnd ℂ) h
    rw [← integral_conj, map_zero] at this
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) this
    simp only [map_mul, Complex.conj_conj]; exact mul_comm _ _
  let C := j u' - WhittakerL2Bounds.conv (haarAny _) jR η (j u)
  have mC : MemLp C 2 (m.μ.restrict m.D) := c2.2.2.1.sub c3.2.2.1
  have orth : ∀ w, E.IsKFiniteVector (SemilocalMaximalCompact S0 n) w → ∀ h, ∫ x in m.D, C x * starRingEnd ℂ (j w (x * jR h)) ∂m.μ = 0 := by
    intro w hw h
    have mw := cj (rtm (hσ.1.1 (hj w hw).1) (jR h))
    simp only [C, Pi.sub_apply, sub_mul]
    rw [integral_sub (im c2.2.2.1 mw) (im c3.2.2.1 mw), pr _ mw, sub_eq_zero]
    have h1 := (hj u' hu').2.2 w hw 1 h
    simp only [Prod.mk_one_one, mul_one, map_one] at h1
    simp only [jR, (hj u hu).2.2 w hw, h1]
    have := integral_inner (𝕜 := ℂ) (f := fun g => η g • E.ρ g u) (μ := haarAny _)
      ((hη.smul (E.cont u)).integrable_of_hasCompactSupport hs.smul_right) (E.ρ h w)
    simp only [inner_smul_right] at this
    exact this.symm
  have o1 : ∫ x in m.D, j u' x * starRingEnd ℂ (C x) ∂m.μ = 0 := by
    have := sw _ (fun x => j u' (x * jR 1)) (orth u' hu' 1)
    simpa only [jR, Prod.mk_one_one, mul_one] using this
  have o2 : ∫ x in m.D, WhittakerL2Bounds.conv (haarAny _) jR η (j u) x * starRingEnd ℂ (C x) ∂m.μ = 0 := by
    rw [pr _ (cj mC)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun g => ?_)
    have := sw _ (fun x => j u (x * jR g)) (orth u hu g)
    simp only [this, Pi.zero_apply, mul_zero]
  have o3 : ∫ x in m.D, C x * starRingEnd ℂ (C x) ∂m.μ = 0 := by
    have := integral_sub (im c2.2.2.1 (cj mC)) (im c3.2.2.1 (cj mC))
    rw [o1, o2, sub_zero] at this
    simpa only [C, Pi.sub_apply, sub_mul] using this
  have o4 : ∫ x in m.D, ‖C x‖ ^ 2 ∂m.μ = 0 := by
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal] at o3
    exact_mod_cast o3
  have o5 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖C x‖) (mC.norm.integrable_sq)).1 o4
  refine sub_eq_zero.1 (WhittakerL2Bounds.zero_of_norm m.fd (c2.1.sub c3.1)
    (fun γ hγ g => by simp only [Pi.sub_apply, c2.2.1 γ hγ, c3.2.1 γ hγ]) ?_)
  refine (lintegral_congr_ae (o5.mono fun x hx => ?_)).trans lintegral_zero
  have : C x = 0 := by simpa using hx
  change ‖C x‖ₑ ^ 2 = 0
  simp [this]
theorem isWhittakerMap_of_cuspidal_embedding (hM : InMeas m) (hσ : IsCusp m σ) (hj : Emb m σ E j)
    (hb : ∀ φ ∈ σ, IsSmoothKFiniteSp φ → ∃ C, ∀ g, ‖φ g‖ ≤ C) (h0 : FiniteAdelicSymplecticGroup F S0 n) :
    IsWhittakerMap ψ E fun u g => Wφ ψ m (j u) (g, h0) := by
  have ct : ∀ u, E.IsKFiniteVector (SemilocalMaximalCompact S0 n) u → Continuous (j u) := fun u hu => (hσ.1.1 (hj u hu).1).1
  refine ⟨fun c u u' hu hu' => funext fun g => ?_, fun u hu => ?_⟩
  · beta_reduce
    rw [map_add, map_smul, WhittakerL2Bounds.W_add ψ m ((ct u hu).const_smul c) (ct u' hu'), WhittakerL2Bounds.W_smul]; rfl
  have b := hb _ (hj u hu).1 (hj u hu).2.1
  refine ⟨(WhittakerL2Bounds.W_cont ψ m (ct u hu)).comp (continuous_id.prodMk continuous_const),
    b.imp fun _ h _ => WhittakerL2Bounds.W_le ψ m fun _ _ => h _, fun x hx g => ?_, fun η h1 h2 h3 => funext fun y => ?_⟩
  · obtain ⟨a1, a2, -⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hx
    rw [← WhittakerL2Bounds.W_left ψ m hM (hσ.1.1 (hj u hu).1).2.1 (a := (x.1, 1)) (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨a1, a2, one_mem _⟩)]
    exact congrArg _ (Prod.ext rfl (one_mul _).symm)
  · beta_reduce
    rw [emb_conv hM hσ hj hu h1 h2 b h3, WhittakerL2Bounds.W_conv ψ m continuous_localProductEmbedding.measurable
      (h1.integrable_of_hasCompactSupport h2) (ct u hu) (.of_bdd b)]
    simp [jR]
theorem W_sum {N : ℕ} (f : Fin N → GA F S0 n → ℂ) (hf : ∀ a, Continuous (f a)) (g) :
    Wφ ψ m (∑ a, f a) g = ∑ a, Wφ ψ m (f a) g := by
  simp only [Wφ, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum _ fun a _ => WhittakerL2Bounds.W_int ψ m (hf a) g
theorem commonWhittakerFunction_holds (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) : CommonWhittakerFunction ψ m σ0 := by
  intro hn I hP hU ⟨E, hE⟩ hR σ 𝒲 h1 h2
  refine ⟨fun σ' h1' WR ⟨φ', p1, p2, h', e⟩ => ?_, hR σ 𝒲 h1 h2⟩
  have bd : ∀ σ, InT ψ m σ0 σ → ∀ φ ∈ σ, IsSmoothKFiniteSp φ → ∃ C, ∀ g, ‖φ g‖ ≤ C := fun σ h φ a b => by
    obtain ⟨𝒲, h𝒲⟩ := I.flath σ h.1 h.2.1
    obtain ⟨B, hB⟩ := (hR σ 𝒲 h h𝒲).2 φ a b 0
    exact ⟨B, fun g => by obtain ⟨γ, h⟩ := hB g; simpa using h⟩
  have hd : StDense m := tDense F S0 n κ ψ m σ0 hn I (tCount F S0 n)
  obtain ⟨j, u0, h0, g0, ej, k0, nz⟩ : ∃ (j : E.E →ₗ[ℂ] (GA F S0 n → ℂ)) (u0 : E.E) (h0 : FiniteAdelicSymplecticGroup F S0 n)
      (g0 : SAdicSymplecticGroup F S0 n), Emb m σ E j ∧ E.IsKFiniteVector (SemilocalMaximalCompact S0 n) u0 ∧ Wφ ψ m (j u0) (g0, h0) ≠ 0 := by
    by_contra! H
    obtain ⟨φ, a, b, c, d⟩ := WhittakerL2Bounds.exists_bdd ψ m hd h1.1 h1.2.1
    have Wc : Continuous fun g : SAdicSymplecticGroup F S0 n => Wφ ψ m φ (g, 1) :=
      (WhittakerL2Bounds.W_cont ψ m (h1.1.1.1 a).1).comp (continuous_id.prodMk continuous_const)
    obtain ⟨β, b1, -, b2, b3⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : SAdicSymplecticGroup F S0 n)))
      isClosed_empty (Set.disjoint_empty _)
    have vc : Continuous fun g : SAdicSymplecticGroup F S0 n => starRingEnd ℂ (Wφ ψ m φ (g, 1)) * (β g : ℂ) :=
      (Complex.continuous_conj.comp Wc).mul (Complex.continuous_ofReal.comp β.continuous)
    have bs : HasCompactSupport fun g => (β g : ℂ) := b2.comp_left (g := Complex.ofReal) rfl
    have := E5.ext_W (ψ := ψ) hP I.meas h1.1 (vc.integrable_of_hasCompactSupport bs.mul_left)
      (fun W ⟨φ, q1, q2, h, e⟩ => by
        obtain ⟨N, j, u, r1, rfl⟩ := hE σ h1 φ q1 q2
        subst e
        simp [W_sum _ fun a => (h1.1.1.1 ((r1 a).1 _ (r1 a).2).1).1, H _ _ _ _ (r1 _).1 (r1 _).2]) ⟨a, b, c⟩
    simp only [← mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, integral_complex_ofReal,
      Complex.ofReal_eq_zero] at this
    refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
      ((Complex.continuous_normSq.comp Wc).mul β.continuous) b2.mul_left
      (fun g => mul_nonneg (Complex.normSq_nonneg _) (b3 g).1) ?_).ne' this
    have : β 1 = 1 := b1 rfl
    simpa [this, Prod.mk_one_one] using d
  have T := isWhittakerMap_of_cuspidal_embedding (ψ := ψ) I.meas h1.1 ej (bd σ h1) h0
  obtain ⟨N, j', u, r1, rfl⟩ := hE σ' h1' φ' p1 p2
  have pc : ∀ a, ∃ c : ℂ, ∀ g, Wφ ψ m (j' a (u a)) (g, h') = c * Wφ ψ m (j (u a)) (g, h0) := fun a => by
    obtain ⟨c, c', o, hc⟩ := hU E _ _ T (isWhittakerMap_of_cuspidal_embedding I.meas h1'.1 (r1 a).1 (bd σ' h1') h')
    have c0 : c' ≠ 0 := fun z => by
      have := congrFun (hc u0 k0) g0
      simp only [z, Pi.smul_apply, smul_eq_mul, zero_mul, mul_eq_zero] at this
      exact this.elim (o.resolve_right (not_not.2 z)) nz
    refine ⟨c / c', fun g => ?_⟩
    have := congrFun (hc _ (r1 a).2) g
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [div_mul_eq_mul_div, eq_div_iff c0, mul_comm]
    exact this.symm
  choose c hc using pc
  have kf : ∀ s : Finset (Fin N), E.IsKFiniteVector (SemilocalMaximalCompact S0 n) (∑ a ∈ s, c a • u a) := fun s => by
    classical
    induction s using Finset.induction with
    | empty => simpa using kFinite_zero
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact kFinite_smul_add _ (r1 a).2 ih
  refine ⟨j (∑ a, c a • u a), (ej _ (kf _)).1, (ej _ (kf _)).2.1, h0, ?_⟩
  rw [e]; funext g
  rw [W_sum _ fun a => (h1'.1.1.1 ((r1 a).1 _ (r1 a).2).1).1, map_sum,
    W_sum _ fun a => by rw [map_smul]; exact (h1.1.1.1 (ej _ (r1 a).2).1).1.const_smul _]
  exact Finset.sum_congr rfl fun a _ => by rw [hc, map_smul, WhittakerL2Bounds.W_smul]
end WhittakerFunctionals
