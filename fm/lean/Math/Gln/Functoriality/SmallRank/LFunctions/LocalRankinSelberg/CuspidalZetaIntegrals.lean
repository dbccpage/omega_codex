import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Ja
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
  {ρ : Representation ℂ (GG n v) V} {ρ' : Representation ℂ (GG m v) V'}
def Cu (ρ : Representation ℂ (GG n v) V) : Prop := ∀ k, 0 < k → k < n → cv ρ (unipotentRadicalGL (om n k) (Fv F v)) = ⊤
theorem hasTrivialJacquetModules_of_supercuspidal {ρ : AutomorphicComparison.Rp (GG n v)} (h : SCusp ρ) : Cu ρ.π := fun k a b => eq_top_iff.2 fun y _ => by
  have := h ⟨k - 1, by omega⟩ ⟨⟨k, b⟩, by simp [Fin.lt_def]; omega⟩ y
  rwa [show (fun a : Fin n => if a ≤ ⟨k - 1, by omega⟩ then (1 : ℤ) else 0) = om n k from funext fun a =>
    if_congr (by simp [Fin.le_def]; omega) rfl rfl] at this
def U1 (ρ : Representation ℂ (GG n v) V) (ψ : AddChar (Fv F v) Circle) (Λ : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ l, IsWhittakerFunctionalGL ρ ψ l → ∃ c : ℂ, l = c • Λ
theorem u1_of (S : WhittakerFunctionalData ρ ψ Λ) : U1 ρ ψ Λ := fun _ h => whittaker_functional_unique S.c S.c1 S.s S.i S.w h S.ne
theorem contragredient_smooth (h : Smooth ρ) : Smooth (tρ ρ) := Jac.smooth_comp h _ (Units.continuous_iff.2
    ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩)
theorem antidiagonal_mul_inverseTranspose (g : GG n v) : Jn n _ * invTranspose g = starGL g * Jn n _ := by
  rw [starGL_eq, mul_assoc _ (Jn n _), Jn_mul_self_eq_one, mul_one]
theorem contragredient_whittaker (h : IsWhittakerFunctionalGL ρ ψ Λ) : IsWhittakerFunctionalGL (tρ ρ) ψ⁻¹ (tΛ ρ Λ) := fun u hu y => by
  rw [tΛ, LinearMap.comp_apply, tρ_app, ← pi_mul, antidiagonal_mul_inverseTranspose, pi_mul, h _ hu.star, superdiagonalSum_starGL hu,
    AddChar.inv_apply]; rfl
def HasBoundedRootSupport (W : GG n v → ℂ) : Prop := ∃ b : ℕ, ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n), W (tμ n v μ * k) ≠ 0 →
  ∀ i j : Fin n, j.val = i + 1 → μ j - b ≤ μ i ∧ μ i - b ≤ μ j
theorem whittaker_torus_eq_zero_of_mem_jacquetKernel (h : Cond ψ c) (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) {i j : Fin n} (l : j.val = i + 1) {y}
    (hy : y ∈ cv ρ (unipotentRadicalGL (om n j) (Fv F v))) : ∀ᶠ b : ℕ in atTop, ∀ μ : Fin n → ℤ, μ j < μ i - b → Λ (ρ (tμ n v μ) y) = 0 := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => exact (a.and b).mono fun _ e μ h => by simp [e.1 μ h, e.2 μ h]
  | smul _ _ _ a => exact a.mono fun _ e μ h => by simp [e μ h]
  | mem _ m =>
    obtain ⟨u, hu, ξ, rfl⟩ := m
    have r := mem_unipotentRadicalGL.1 hu
    have u1 : UniT u := fun a b l => r a b (by have : b.val ≤ a.val := l; simp only [om]; split_ifs <;> omega)
    obtain ⟨d, hd⟩ := exists_le_residueCard_zpow (v := v) ‖u.val i j‖
    filter_upwards [eventually_ge_atTop (d - c).toNat] with b hb μ e
    rw [map_sub, map_sub, ← pi_mul, ← inv_mul_cancel_right (tμ n v μ * u) (tμ n v μ),
      pi_mul, hΛ (tμ n v μ * u * (tμ n v μ)⁻¹) (u1.conj_diagonalGL _), h.1, sub_eq_zero]
    · simp
    rw [superdiagonalSum_eq_sum]
    refine norm_sum_le_of_le_local _ _ (residueCard_zpow_pos _).le fun a _ => ?_
    split_ifs with p
    · rw [norm_tμ_conj]
      by_cases q : a = i
      · subst q
        rw [show (⟨a + 1, p⟩ : Fin n) = j from Fin.ext l.symm]
        refine (mul_le_mul_of_nonneg_left hd (residueCard_zpow_pos _).le).trans ?_
        rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; exact residueCard_zpow_mono (by omega)
      · have : a.val ≠ i := fun e => q (Fin.ext e)
        rw [r _ _ (by simp only [om]; split_ifs <;> omega), one_apply_ne (by simp [Fin.ext_iff]), norm_zero, mul_zero]
        exact (residueCard_zpow_pos _).le
    · exact norm_zero.le.trans (residueCard_zpow_pos _).le
theorem fs_of (S : WhittakerFunctionalData ρ ψ Λ) (C : Cu ρ) (y) : HasBoundedRootSupport (Wf ρ Λ y) := by
  obtain ⟨c, h⟩ := exists_conductor ψ S.c S.c1
  obtain ⟨b, _, _, _, g⟩ := S.gauge y
  have : ∀ᶠ b : ℕ in atTop, ∀ x ∈ (fun g => ρ g y) '' IntegralGLSubgroup v (Fin n), ∀ i j : Fin n, j.val = i + 1 → ∀ μ : Fin n → ℤ,
      μ j < μ i - b → Λ (ρ (tμ n v μ) x) = 0 :=
    (eventually_all_finite (Jac.orb_fin S.s integralGLSubgroup_compact y)).2 fun x _ => eventually_all.2 fun i =>
      eventually_all.2 fun j => eventually_imp_distrib_left.2 fun l =>
        whittaker_torus_eq_zero_of_mem_jacquetKernel h S.w l (by rw [C j (by omega) j.2]; trivial)
  obtain ⟨b', p, q⟩ := (this.and (eventually_ge_atTop b)).exists
  refine ⟨b', fun μ k hk z i j l => ⟨?_, not_lt.1 fun e => z ?_⟩⟩
  · have := (g μ k hk).1 z i j l; omega
  · rw [Wf, pi_mul]; exact p _ ⟨k, hk, rfl⟩ i j l μ e
theorem HasBoundedRootSupport.tilde_boundedRootSupport {W : GG n v → ℂ} (h : HasBoundedRootSupport W) : HasBoundedRootSupport (tilde W) := by
  obtain ⟨b, h⟩ := h
  refine ⟨b, fun μ k hk z i j l => ?_⟩
  rw [tilde, toGL_eq (M := ((tμ n v μ * k)⁻¹).valᵀ) (g := invTranspose (tμ n v μ * k)) rfl, antidiagonal_mul_inverseTranspose, starGL_mul, starGL_tμ,
    mul_assoc] at z
  have := h _ _ (mul_mem (starGL_mem_integralGLSubgroup.2 hk) Jn_mem_integralGL) z j.rev i.rev (by simp [Fin.val_rev]; omega)
  simp only [Fin.rev_rev] at this; omega
def HasCompactSupportModN (f : GG m v → ℂ) : Prop := Continuous f ∧ {μ | ∃ k ∈ IntegralGLSubgroup v (Fin m), f (tμ m v μ * k) ≠ 0}.Finite
theorem HasBoundedRootSupport.cs {W : GG n v → ℂ} (h : HasBoundedRootSupport W) (hc : Continuous W) (hm : m < n) : HasCompactSupportModN fun g : GG m v => W (emb hm.le g) := by
  obtain ⟨b, h⟩ := h
  refine ⟨hc.comp (emb_cont _), (Set.finite_Icc (fun _ => -(b * m : ℤ)) fun _ => b * m).subset ?_⟩
  rintro μ ⟨k, hk, z⟩
  simp only [map_mul, emb_t] at z
  have e := h _ _ (emb_K hm.le hk) z
  have a := fun i : Fin m => chain (fun i j l => (e i j l).1) (m - i) (i.castLE hm.le) ⟨m, hm⟩ (by simp)
  have a' := fun i : Fin m => chain (ν := -ext n μ) (c := b) (fun i j l => by have := (e i j l).2; simp only [Pi.neg_apply]; omega)
    (m - i) (i.castLE hm.le) ⟨m, hm⟩ (by simp)
  have l : ∀ i : Fin m, b * (m - i) ≤ b * m := fun i => Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  simp only [MirabolicRankinSelberg.ext, lt_irrefl, dif_neg, not_false_eq_true, Fin.val_castLE, Fin.is_lt, dif_pos, ← Nat.cast_mul,
    Pi.neg_apply, Fin.eta] at a a'
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> have := a i <;> have := a' i <;> have := l i <;>
    simp only [← Nat.cast_mul] <;> omega
theorem HasCompactSupportModN.mul {f g : GG m v → ℂ} (h : HasCompactSupportModN f) (hg : Continuous g) : HasCompactSupportModN fun x => f x * g x :=
  ⟨h.1.mul hg, h.2.subset fun _ ⟨k, a, b⟩ => ⟨k, a, left_ne_zero_of_mul b⟩⟩
theorem HasCompactSupportModN.cv {f : GG m v → ℂ} (h : HasCompactSupportModN f) (hN : ∀ u, UniT u → ∀ g, f (u * g) = f g) : Cv f := by
  obtain ⟨L, hL⟩ := (h.2.image fun μ => ∑ i, (μ i).natAbs).bddAbove
  obtain ⟨C, hC⟩ := ((h.2.image (tμ m v)).isCompact.mul integralGLSubgroup_compact).exists_bound_of_continuousOn h.1.continuousOn
  refine ⟨h.1, hN, L, |C|, 1, le_rfl, fun μ k hk => ⟨fun z i => ?_, ?_⟩⟩
  · have := (Finset.single_le_sum (f := fun i => (μ i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (hL ⟨μ, ⟨k, hk, z⟩, rfl⟩)
    omega
  · rw [one_pow, mul_one]
    by_cases z : f (tμ m v μ * k) = 0
    · rw [z, norm_zero]; exact abs_nonneg _
    · exact (hC _ ⟨_, ⟨μ, ⟨k, hk, z⟩, rfl⟩, k, hk, rfl⟩).trans (le_abs_self _)
theorem HasCompactSupportModN.la {f : GG m v → ℂ} (h : HasCompactSupportModN f) (c : ℂ) : La v (QuotientZetaIntegral c f) := by
  have : QuotientZetaIntegral c f = ∑ μ ∈ h.2.toFinset, (fun _ => ((δnh v μ ^ 2)⁻¹ : ℝ) *
      ∫ k : IntegralGLSubgroup v (Fin m), f (tμ m v μ * k.1) ∂normalizedHaar _ Set.univ) *
        fun s => nt (GeneralLinearGroup.det (invTranspose (tμ m v μ))) (c - s) := funext fun s => by
    rw [QuotientZetaIntegral, AutomorphicRepresentationsGL.intN, tsum_eq_sum (s := h.2.toFinset) fun μ e => ?_, Finset.sum_apply]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [Pi.mul_apply, E2.normDetPow_mul, fun k : IntegralGLSubgroup v (Fin m) => E2.normDetPow_of_mem_integralGL (s - c) k.2, mul_one, integral_mul_const,
        ← nd_eq_nt_det, nd_invT_eq_nd_neg, neg_sub, mul_assoc]
    · have : ∀ k : IntegralGLSubgroup v (Fin m), f (tμ m v μ * k) = 0 := fun k => by_contra fun z => e (by simpa using ⟨k, k.2, z⟩)
      simp [this]
  rw [this]
  exact Finset.sum_induction _ (La v) (fun _ _ => IsLaurentPolynomialIn₂.add) (isLaurentPolynomialIn_const 0) fun μ _ => (isLaurentPolynomialIn_const _).mul (La_nt_sub _ c)
theorem quot_one {e : ℂ → ℂ} (h : La v e) : Quot v 1 e e := quot_iff.2 ⟨h, by simp⟩
theorem lGenerator_one_of_laurent {X : Type} {Ψ : X → ℂ → ℂ} (h : ∀ x, La v (Ψ x)) {x0 a} (a0 : a ≠ 0) (ha : ∀ᶠ s in lR, Ψ x0 s = a) :
    GeneratesLFactorIdeal v (Set.range Ψ) 1 := ⟨by simp, by rintro _ ⟨x, rfl⟩; exact ⟨_, quot_one (h x)⟩, a⁻¹ • Ψ x0,
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), quot_iff.2 ⟨isLaurentPolynomialIn_const 1, ha.mono fun s e => by simp [e, a0]⟩⟩
theorem bilinear_eq_zero_of_test_vectors_cuspidal (h : Cond ψ c) (hs : Smooth ρ) (hs' : Smooth ρ') (hΛ : IsWhittakerFunctionalGL ρ ψ Λ) (hΛ' : IsWhittakerFunctionalGL ρ' ψ⁻¹ Λ') {y1 y1'}
    (e : Λ y1 = 1) (e' : Λ' y1' = 1) (k : ℕ) : ∀ (hn : k < n) (hm : k ≤ m), ∃ y0,
    Gd (fun g : GG k v => Λ (ρ (emb hn.le g) y0) * Λ' (ρ' (emb hm g) y1')) ∧ (Cu ρ → U1 ρ ψ Λ → U1 ρ' ψ⁻¹ Λ' →
    ∀ (E : Type) [AddCommGroup E] [Module ℂ E] τ (B : V →ₗ[ℂ] V' →ₗ[ℂ] E), MirabolicDescentStep ψ ρ ρ' hn hm τ B → B y0 y1' = 0 →
      ∀ y y', B y y' = 0) := by
  induction k with
  | zero =>
    refine fun hn _ => ⟨y1, ⟨by simp [e, e'], fun g => .inr ⟨by
      rw [show g = 1 from Units.ext (Subsingleton.elim _ _)]; simp [e, e'], by simp⟩⟩, fun _ U U' E _ _ τ B S z y y' => ?_⟩
    refine GelfandKazhdan.dual_ext fun ℓ => ?_
    obtain ⟨a, ha⟩ := U (ℓ ∘ₗ B.flip y') (fun u hu x => by simp [S.w u (Yk_one_of_uniT hu)])
    obtain ⟨b, hb⟩ := U' (ℓ ∘ₗ B y1)
      (fun u hu x => by simp only [LinearMap.comp_apply, S.w' u (Yk_one_of_uniT hu), map_smul, smul_eq_mul])
    have p := LinearMap.congr_fun ha y
    have q := LinearMap.congr_fun ha y1
    have r := LinearMap.congr_fun hb y'
    have s := LinearMap.congr_fun hb y1'
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, e, e', z, map_zero, smul_eq_mul,
      mul_one] at p q r s
    rw [p, ← q, r, ← s]; simp
  | succ k ih =>
    intro hn hm
    obtain ⟨y0, G, K⟩ := ih hn.le (Nat.le_of_succ_le hm)
    obtain ⟨j, s⟩ := (eventually_isCommonLevel (Jac.smooth_comp hs _ (emb_cont hn.le)) (Jac.smooth_comp hs' _ (emb_cont hm)) y0 y1').exists
    let X := XD_xk_of_smooth hn hs
    refine ⟨X.act h y0 (bl (eA _ _) (-j)), ?_, fun C U U' E _ _ τ B S z y y' => ?_⟩
    · convert isUnitDetIndicator_succ hn.le hm hΛ hΛ' s G using 3 with g
      refine X.functional_act_eq_apply_mul h y0 _ (Λ ∘ₗ ρ (emb hn.le g)) _ fun u _ => ?_
      rw [LinearMap.comp_apply, ← pi_mul, embed_mul_columnUnipotent, pi_mul, hΛ _ (uniT_xk _ _), supA_xk_eq_dotProduct, dotProduct_comm,
        dotProduct_mulVec, dotProduct_comm]; rfl
    obtain ⟨D, fl, hD, I, H, S'⟩ := S.desc h hs hs'
    have z' : fl y0 y1' = 0 := by
      have := I j _ _ s _ fun x => norm_sub_le_of_bl_ne_zero
      rw [hD, z, schwartzBruhatIntegral_ballIndicator] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (qC _)
    have k1 : ∀ u y y', B (ρ (xk hn u) y) y' = B y y' := fun u y y' => X.kill h (B.flip y')
      (fun y φ e => (hD y y' φ).symm.trans (I.zero H 1 (fun _ => Commute.one_left _) (K C U U' E _ fl S' z') y y' φ e)) u y
    refine coinvariantsKer_le₂ (S := LinearMap.ker (B.flip y')) (fun w hw ξ => ?_) (C (k + 1) k.succ_pos hn ▸ Submodule.mem_top (x := y))
    obtain ⟨u, w', a, b, rfl⟩ := rad_dec hn hw
    rw [LinearMap.mem_ker, map_sub, LinearMap.flip_apply, pi_mul, k1]
    simp [S.w w' a, b]
end LocalHarmonicAnalysis.Ja
