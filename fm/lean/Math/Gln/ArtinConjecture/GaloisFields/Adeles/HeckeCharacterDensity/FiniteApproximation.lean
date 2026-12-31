import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterDensity.FiniteComponents
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain WithZero Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.e_dens
variable {K : Type} [Field K] [NumberField K]

theorem fin (S : Finset (HeightOneSpectrum (𝓞 K))) (τ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ →* ℂˣ) (hτ : Continuous τ)
    (hn : ∀ a, ‖(τ a : ℂ)‖ = 1) (C : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (hC : IsCompact C) (hCS : ∀ a ∈ C, ∀ v ∉ S, a.val v = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ : AutomorphicRepresentationsGL.Hecke K, ArchimedeanWhittakerTheory.UHe μ ∧ (∀ x, μ.χ (x, 1) = 1) ∧ ∀ a ∈ C, ‖((μ.χ (1, a) : ℂˣ) : ℂ) - τ a‖ < δ := by
  set E := (fun a : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ => fun v : S => ord v.1 a) '' C with hEdef
  have hE : E.Finite := (hC.image (isLocallyConstant_ord S).continuous).finite_of_discrete
  have hev : ∀ᶠ w : S → ℂ in 𝓝 1, ∀ e ∈ E, ‖(∏ v : S, w v ^ e v) - 1‖ < δ := by
    refine (Filter.eventually_all_finite hE).2 fun e _ => ?_
    have hc : Tendsto (fun w : S → ℂ => ∏ v : S, w v ^ e v) (𝓝 1) (𝓝 (∏ v : S, (1 : S → ℂ) v ^ e v)) :=
      tendsto_finsetProd _ fun v _ => ((continuous_apply v).continuousAt.zpow₀ (e v) (Or.inl one_ne_zero)).tendsto
    have h1 : (∏ v : S, (1 : S → ℂ) v ^ e v) = 1 := by simp
    rw [h1] at hc
    exact Filter.mem_of_superset (hc (Metric.ball_mem_nhds 1 hδ)) fun w hw => by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 hev
  choose q hq using fun v : S => roots (τ (πI v.1) : ℂ) (hn _) ε0
  let ζ : S → ℂˣ := fun v =>
    Units.mk0 (Complex.exp (((2 * Real.pi * (q v : ℝ) : ℝ) : ℂ) * Complex.I)) (Complex.exp_ne_zero _)
  have hζn1 : ∀ v, ‖((ζ v : ℂˣ) : ℂ)‖ = 1 := fun v => Complex.norm_exp_ofReal_mul_I _
  have hζ : ∀ v, ζ v ^ (q v).den = 1 := fun v => Units.ext (by
    have e2 : ((q v : ℚ) : ℂ) * ((q v).den : ℂ) = ((q v).num : ℂ) := by
      exact_mod_cast Rat.mul_den_eq_num (q v)
    rw [Units.val_pow_eq_pow_val, show ((ζ v : ℂˣ) : ℂ) = Complex.exp (((2 * Real.pi * (q v : ℝ) : ℝ) : ℂ) * Complex.I)
      from rfl, ← Complex.exp_nat_mul, Units.val_one,
      show (((q v).den : ℕ) : ℂ) * (((2 * Real.pi * (q v : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((q v).num : ℂ) * (2 * Real.pi * Complex.I) by
        rw [← e2]; push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _)
  set n := ∏ v : S, (q v).den with hndef
  have n0 : 0 < n := Finset.prod_pos fun v _ => (q v).den_pos
  have hζn : ∀ v, ζ v ^ n = 1 := fun v => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun v => (q v).den) (Finset.mem_univ v)
    rw [show n = (q v).den * k from hk, pow_mul, hζ, one_pow]
  let w : S → ℂˣ := fun v => τ (πI v.1) * (ζ v)⁻¹
  have hw : dist (fun v => ((w v : ℂˣ) : ℂ)) 1 < ε := by
    refine (dist_pi_lt_iff ε0).2 fun v => ?_
    rw [dist_eq_norm, Pi.one_apply]
    have hz0 : ((ζ v : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have e1 : ((w v : ℂˣ) : ℂ) - 1 = ((τ (πI v.1) : ℂ) - (ζ v : ℂ)) * ((ζ v : ℂ))⁻¹ := by
      show ((τ (πI v.1) * (ζ v)⁻¹ : ℂˣ) : ℂ) - 1 = _
      rw [Units.val_mul, Units.val_inv_eq_inv_val, sub_mul, mul_inv_cancel₀ hz0]
    rw [e1, norm_mul, norm_inv, hζn1, inv_one, mul_one, norm_sub_rev]
    exact hq v
  let G : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ →* ℂˣ := τ * rho S w
  have hGπ : ∀ v : S, G (πI v.1) = ζ v := fun v => by
    show τ (πI v.1) * rho S w (πI v.1) = ζ v
    rw [rho_πI]
    show τ (πI v.1) * (τ (πI v.1) * (ζ v)⁻¹)⁻¹ = ζ v
    rw [mul_inv_rev, inv_inv, mul_comm (ζ v), mul_inv_cancel_left]
  let τU : AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K →* ℂˣ := τ.comp (AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K).subtype
  have : CompactSpace (AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K) := isCompact_iff_compactSpace.1 AutomorphicRepresentationsGL.isCompact_UO
  have hkU : IsOpen (τU.ker : Set (AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K)) := (TotallyRealModularity.IdeleCharacterExtension₃.ker_open τ hτ).preimage continuous_subtype_val
  have : Finite (AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K ⧸ τU.ker) := Subgroup.quotient_finite_of_isOpen _ hkU
  set m := τU.ker.index with hmdef
  have m0 : 0 < m := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  have hm : ∀ u ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K, τ u ^ m = 1 := fun u hu => by
    have h := Subgroup.pow_index_mem τU.ker ⟨u, hu⟩
    rw [MonoidHom.mem_ker, map_pow] at h
    exact h
  have hfinG : ∀ c : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ, (∀ v ∉ S, c.val v = 1) → G c ^ (m * n) = 1 := fun c hc => by
    set b := c * ∏ v : S, πI v.1 ^ ord v.1 c with hb
    have hbU : b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K := mem_UO_of_ord_eq_zero b (ord_mul_prod_uniformizer_eq_zero S c hc)
    have hbo : ∀ v ∈ S, ord v b = 0 := fun v _ => ord_mul_prod_uniformizer_eq_zero S c hc v
    have hcb : c = b * (∏ v : S, πI v.1 ^ ord v.1 c)⁻¹ := by rw [hb, mul_inv_cancel_right]
    have hGb : G b = τ b := by
      show τ b * rho S w b = τ b
      rw [rho_of_ord S w b hbo, mul_one]
    rw [hcb, map_mul, map_inv, map_prod, hGb, mul_pow, inv_pow, ← Finset.prod_pow]
    have h1 : τ b ^ (m * n) = 1 := by rw [pow_mul, hm b hbU, one_pow]
    have h2 : ∀ v : S, (G (πI v.1 ^ ord v.1 c)) ^ (m * n) = 1 := fun v => by
      rw [map_zpow, hGπ, ← zpow_natCast, ← zpow_mul,
        show ord v.1 c * ((m * n : ℕ) : ℤ) = (n : ℤ) * (ord v.1 c * m) by push_cast; ring,
        zpow_mul, zpow_natCast, hζn, one_zpow]
    rw [h1, Finset.prod_eq_one fun v _ => h2 v, inv_one, one_mul]
  let l : WeilDeligneTheory.IdeleGroup₄ K →* ℂˣ := (G.comp (pS S)).comp (MonoidHom.snd _ _)
  have hpS : ∀ a : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ, ∀ v ∉ S, (pS S a).val v = 1 := fun a v hv => by rw [pS_apply, if_neg hv]
  have hl_fin : ∀ x, l x ^ (m * n) = 1 := fun x => hfinG _ (hpS x.2)
  have index_eq_prime_pow_of_proP : IsOpen (l.ker : Set (WeilDeligneTheory.IdeleGroup₄ K)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have ho : IsOpen {x : WeilDeligneTheory.IdeleGroup₄ K | pS S x.2 ∈ IdelesNearOneAt S ∩ (τ.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ)} :=
      ((isOpen_VS S).inter (TotallyRealModularity.IdeleCharacterExtension₃.ker_open τ hτ)).preimage ((pS_cont S).comp continuous_snd)
    refine Filter.mem_of_superset (ho.mem_nhds ?_) fun x hx => ?_
    · show pS S (1 : WeilDeligneTheory.IdeleGroup₄ K).2 ∈ IdelesNearOneAt S ∩ (τ.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ)
      rw [show (1 : WeilDeligneTheory.IdeleGroup₄ K).2 = 1 from rfl, map_one]
      exact ⟨one_mem_idelesNearOneAt S, τ.ker.one_mem⟩
    · show τ (pS S x.2) * rho S w (pS S x.2) = 1
      rw [MonoidHom.mem_ker.1 hx.2, rho_of_ord S w _ fun v hv => ord_eq_zero_of_mem_idelesNearOneAt hx.1 hv, mul_one]
  obtain ⟨μ, ho, hp, ⟨N, N0, hN⟩, hμ⟩ := RankinSelbergTheory.clozel_harris_taylor K S (A := ℂˣ) (fun k hk x => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) (Nat.pos_of_ne_zero hk)
      exact ⟨Units.mk0 z (by rintro rfl; exact x.ne_zero (by rw [← hz, zero_pow hk])), Units.ext (by simpa using hz)⟩)
    l index_eq_prime_pow_of_proP (Nat.mul_pos m0 n0) hl_fin
  have hc : Continuous μ := by
    refine continuous_of_continuousAt_one μ (tendsto_const_nhds.congr' ?_)
    filter_upwards [ho.mem_nhds (one_mem _)] with x hx
    rw [map_one]; exact (MonoidHom.mem_ker.1 hx).symm
  let χ : AutomorphicRepresentationsGL.Hecke K := ⟨μ, hc, fun a => hp a⟩
  have hU : ArchimedeanWhittakerTheory.UHe χ := fun x => by
    have h := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (hN x)
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) N0.ne').1 h
  refine ⟨χ, hU, fun x => ?_, fun a ha => ?_⟩
  · show μ (x, 1) = 1
    rw [hμ (x, 1) fun v _ => Units.ext (by rw [WeilDeligneTheory.coe_ideleComponent₃]; rfl)]
    show G (pS S 1) = 1
    rw [map_one, map_one]
  · show ‖((μ (1, a) : ℂˣ) : ℂ) - τ a‖ < δ
    rw [hμ (1, a) fun v hv => Units.ext ((WeilDeligneTheory.coe_ideleComponent₃ v _).trans (hCS a ha v hv))]
    show ‖((G (pS S a) : ℂˣ) : ℂ) - τ a‖ < δ
    rw [pS_fix S a (hCS a ha)]
    show ‖((τ a * rho S w a : ℂˣ) : ℂ) - τ a‖ < δ
    have hr : ((rho S w a : ℂˣ) : ℂ) = ∏ v : S, ((w v : ℂˣ) : ℂ) ^ ord v.1 a := by
      rw [rho_apply, Units.coe_prod]
      exact Finset.prod_congr rfl fun v _ => Units.val_zpow_eq_zpow_val _ _
    rw [Units.val_mul, hr]
    have h3 := hε hw _ ⟨a, ha, rfl⟩
    calc ‖(τ a : ℂ) * (∏ v : S, ((w v : ℂˣ) : ℂ) ^ ord v.1 a) - (τ a : ℂ)‖
        = ‖(τ a : ℂ)‖ * ‖(∏ v : S, ((w v : ℂˣ) : ℂ) ^ ord v.1 a) - 1‖ := by rw [← norm_mul, mul_sub, mul_one]
      _ < δ := by rw [hn, one_mul]; exact h3

end ArtinGaloisProofs.e_dens
