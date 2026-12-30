import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.UnramifiedFamilies
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ReducedHypotheses02
import Mathlib.RingTheory.Nullstellensatz
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Sph
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle} {𝔣 : Fam n v}
  {χ z : 𝔣.Z}
theorem exists_log (v : Pl F) {x : ℂ} (h : x ≠ 0) : ∃ s : ℂ, (qv v : ℂ) ^ s = x := by
  have : Complex.log (qv v) ≠ 0 := by
    rw [← Complex.ofReal_log (residueCard_pos₃ v).le]; exact_mod_cast (Real.log_pos (one_lt_residueCard₇ v)).ne'
  exact ⟨Complex.log x / Complex.log (qv v), by
    rw [Complex.cpow_def_of_ne_zero LA.ofReal_residueCard_ne_zero, mul_div_cancel₀ _ this, Complex.exp_log h]⟩
theorem unit_laurent {r : ℕ} {G : (Fin r → ℂ) → ℂ} (h : LocalFactorsTheory.Laurent (qv v) G) (h0 : ∀ z, G z ≠ 0) :
    ∃ (c : ℂ) (e : Fin r → ℤ), c ≠ 0 ∧ ∀ z, G z = c * ∏ i, (qv v : ℂ) ^ (e i * z i) := by
  obtain ⟨P, N, h⟩ := h
  have : (∏ i, MvPolynomial.X i : MvPolynomial (Fin r) ℂ) ∈ (Ideal.span {P}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    by_contra c
    simp only [map_prod, MvPolynomial.aeval_X, prod_eq_zero_iff, mem_univ, true_and, not_exists] at c
    choose z hz using fun i => exists_log v (c i)
    have := h z
    rw [show LocalFactorsTheory.powerPoint (qv v) z = x from funext hz, show MvPolynomial.eval x P = 0 from
      hx P (Ideal.mem_span_singleton_self P)] at this
    exact mul_ne_zero (h0 z) (pow_ne_zero _ (prod_ne_zero_iff.2 fun i _ => c i)) this
  obtain ⟨M, hM⟩ := this
  rw [Ideal.mem_span_singleton, show (∏ i, MvPolynomial.X i : MvPolynomial (Fin r) ℂ) ^ M =
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => M) 1 by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), ← prod_pow]; simp,
    MvPolynomial.dvd_monomial_one_iff_exists] at hM
  obtain ⟨m, u, -, hu, rfl⟩ := hM
  refine ⟨u, fun i => m i - N, hu.ne_zero, fun z => mul_right_cancel₀ (pow_ne_zero N
    ((prod_ne_zero_iff (s := univ)).2 fun i _ => LA.qp_residueCard_ne_zero (v := v) z i)) ?_⟩
  rw [h, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), mul_assoc, ← prod_pow, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.cpow_int_mul]
  change _ = LocalFactorsTheory.powerPoint (qv v) z i ^ ((m i : ℤ) - N) * _
  rw [zpow_sub₀ (LA.qp_residueCard_ne_zero z i), zpow_natCast, zpow_natCast]
  exact (div_mul_cancel₀ _ (pow_ne_zero _ (LA.qp_residueCard_ne_zero z i))).symm
theorem CC_ne (hU : 𝔣.Unr) (hχ : 𝔣.IsSat χ) (hz : Antitone fun i => (z i).re) (c) : ShintaniConstantProduct (Φy v (𝔣.y χ z)) c ≠ 0 := by
  have n1 : ∀ i, ‖χ i‖ = 1 := fun i => by
    obtain ⟨a, rfl⟩ := 𝔣.β.surj i
    have := uq hU.1 a
    have := (𝔣.δ (𝔣.β.blk a)).irr.1
    obtain ⟨x, hx⟩ := exists_ne (0 : (𝔣.δ (𝔣.β.blk a)).V)
    have e := (𝔣.δ _).ip_inv (sc1 (unif v)) x x
    have n0 : (𝔣.δ _).ip x x ≠ 0 := fun e => by simpa [e] using (𝔣.δ _).ip_pos x hx
    rw [hχ (𝔣.β.blk a) _ (sc1_det (unif v))] at e
    simp only [LinearMap.smul_apply, Module.End.one_apply, map_smulₛₗ, RingHom.id_apply, smul_eq_mul, ← mul_assoc,
      mul_eq_right₀ n0, Complex.mul_conj, Complex.normSq_eq_norm_sq] at e
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact_mod_cast e)
  have nm : ∀ a, ‖𝔣.y χ z a‖ = qv v ^ (-(z (𝔣.β.blk a)).re) := fun a => by
    rw [Fam.y, norm_mul, n1, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v)]; simp
  refine prod_ne_zero_iff.2 fun l hl => ?_
  rw [bb_eq_bx_mul, bb_eq_bx_mul, mul_div_assoc, ← mul_sub]
  refine mul_ne_zero (mul_ne_zero (by exact_mod_cast (δnh_pos _).ne') (prod_ne_zero_iff.2 fun _ _ => y_ne hU.1 hχ _ _))
    (sub_ne_zero.2 fun e => ?_)
  have := congrArg norm e
  rw [norm_div, nm, nm, Complex.norm_real, Real.norm_of_nonneg (residueCard_pos₃ v).le] at this
  have le := Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le
    (neg_le_neg (hz (𝔣.β.mono (Fin.rev_le_rev.2 (mem_Ioi.1 hl).le))))
  exact (div_lt_self (Real.rpow_pos_of_pos (residueCard_pos₃ v) _) (one_lt_residueCard₇ v)).not_ge (le.trans this.le)
variable (e : 𝔣.Y ≃ₗ[ℂ] ℂ)
theorem gen_Pi (hU : 𝔣.Unr) (hχ : 𝔣.IsSat χ) (hz : Antitone fun i => (z i).re) {c : ℂ} (hc : c ≠ 0) :
    Submodule.span ℂ (Set.range fun a => rt a (c • ofL e _ (fE (Φy_L (y_ne hU.1 hχ z)) 0))) = 𝔣.InducedFamilySpace z := by
  refine le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩; exact 𝔣.isRightInvariantSpace_inducedFamilySpace z a _ (Submodule.smul_mem _ _ (ofL_mem_Pi e hU hχ _)))) fun ξ h => ?_
  obtain ⟨x, rfl⟩ := exists_ofL_eq_of_mem_Pi e hU hχ h
  refine Submodule.mem_comap.1 (gen_sph (Φy_L (y_ne hU.1 hχ z)) (CC_ne hU hχ hz) (fun g x hx => ?_) ?_ x)
  · rw [Submodule.mem_comap, ← rt_ofL]
    exact isRightInvariantSpace_span (by rintro g _ ⟨g', rfl⟩; exact Submodule.subset_span ⟨g * g', rightTranslate_mul₂ _ _ _⟩) g _ hx
  · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ hc).1 (Submodule.subset_span ⟨1, rightTranslate_one₃ _⟩))
theorem sph_Pi (hU : 𝔣.Unr) (hχ : 𝔣.IsSat χ) {ξ} (h : ξ ∈ 𝔣.InducedFamilySpace z) (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k ξ = ξ) :
    ξ = e (ξ 1) • ofL e _ (fE (Φy_L (y_ne hU.1 hχ z)) 0) := by
  obtain ⟨x, rfl⟩ := exists_ofL_eq_of_mem_Pi e hU hχ h
  have f : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρL _ k x = x := fun k hk => Subtype.ext (funext fun g => by
    simpa [ofL_apply₂, mul_assoc, longestElement_mul_longestElement_mul] using congrFun (hK k hk) (w0 n v * g))
  have := congrFun (congrArg Subtype.val (f _ w0_K)) 1
  rw [← map_smul, ofL_apply₂, LinearEquiv.apply_symm_apply, mul_one, show x.1 (w0 n v) = x.1 1 by simpa using this,
    ← sph_fix (y_ne hU.1 hχ z) f]
theorem whittaker_comp_ofL_unipotent (hU : 𝔣.Unr) (hχ : 𝔣.IsSat χ) {Λ} (h : 𝔣.IsWhittakerFunctional₂ ψ z Λ) : ∀ u, UniT u → ∀ x : LowerBorelInducedSpace (Φy v (𝔣.y χ z)),
    (Λ ∘ₗ ofL e _) (ρL _ u x) = ψ (supA u.val) * (Λ ∘ₗ ofL e _) x := fun u hu x => by
  simpa [rt_ofL] using h u hu _ (ofL_mem_Pi e hU hχ x)
omit e in
theorem exists_isCasselmanShalika (hψ : Unram v ψ) (y : Fin n → ℂ) : ∃ W, IsCasselmanShalika ψ y W := by
  choose u μ k a b c using iwasawa_GL (n := n) (v := v)
  refine ⟨fun g => ψ (supA (u g).val) * if Antitone (μ g) then δnh v (μ g) * schur (μ g) y else 0,
    fun u' ν k' a' b' => ?_⟩
  have e := c (u' * tμ n v ν * k')
  have a := a (u' * tμ n v ν * k')
  have b := b (u' * tμ n v ν * k')
  beta_reduce
  generalize u _ = u0, μ _ = μ0, k _ = k0 at *
  obtain rfl := iwasawa_unique b' b a' a e
  split_ifs with h
  · have m : (tμ n v ν)⁻¹ * (u0⁻¹ * u') * tμ n v ν ∈ SphericalWhittakerSubgroup n v := Subgroup.mem_inf.2 ⟨by
      rw [mem_unitriangularSubgroup]; simpa [tμ, diagonalGL_inv₃] using (b.inv.mul b').conj_diagonalGL (fun i => unif v ^ ν i)⁻¹, by
      rw [show (tμ n v ν)⁻¹ * (u0⁻¹ * u') * tμ n v ν = (tμ n v ν)⁻¹ * u0⁻¹ * (u' * tμ n v ν * k') * k'⁻¹ by group, e]
      simpa [mul_assoc] using mul_mem a (inv_mem a')⟩
    have := addChar_supA_eq_one_of_unram hψ (conj_mem_sphericalWhittakerSubgroup h m)
    rw [show tμ n v ν * _ * (tμ n v ν)⁻¹ = u0⁻¹ * u' by group] at this
    rw [← mul_inv_cancel_left u0 u', superdiagonalSum_mul b (b.inv.mul b'), AddChar.map_add_eq_mul, this, mul_one]
  · simp
theorem cs_fam (hψ : Unram v ψ) (hU : 𝔣.Unr) (hχ : 𝔣.IsSat χ) {Λ} (h : 𝔣.IsWhittakerFunctional₂ ψ z Λ) {W} (hW : IsCasselmanShalika ψ (𝔣.y χ z) W) (a) :
    Λ (rt a (ofL e _ (fE (Φy_L (y_ne hU.1 hχ z)) 0))) = Λ (ofL e _ (fE (Φy_L (y_ne hU.1 hχ z)) 0)) * W a := by
  obtain ⟨u, μ, k, p, q, rfl⟩ := iwasawa_GL a
  have := whittaker_torus_eq_mul_dominantSchur (y_ne hU.1 hχ z) hψ (whittaker_comp_ofL_unipotent e hU hχ h) μ
  simp only [LinearMap.comp_apply] at this
  rw [hW u μ k p q, mul_assoc, rightTranslate_mul₂, h u q _ (𝔣.isRightInvariantSpace_inducedFamilySpace z _ _ (ofL_mem_Pi e hU hχ _)), rt_ofL, map_mul,
    Module.End.mul_apply, fix_fE _ 0 k (mem_partialIwahori_iff.2 ⟨p, by simp⟩), this, dominantSchur]
  split_ifs <;> ring
omit e in
theorem casselmanShalikaGL_holds (𝔣 : Fam n v) {ψ : AddChar (Fv F v) Circle} (hc : Continuous ψ) : CasselmanShalikaGL 𝔣 ψ := by
  rintro ⟨⟨-, hψ⟩, hU⟩ χ hχ Λ hΛ ξ hξ hK h0
  obtain ⟨e⟩ := exists_equiv hU.1
  have e1 : ∀ z, ξ z = e (ξ 0 1) • ofL e _ (fE (Φy_L (y_ne hU.1 hχ z)) 0) := fun z => by
    rw [← hξ.2 z 0 1 (one_mem _)]; exact sph_Pi e hU hχ (hξ.1 z) (hK z)
  have c0 : e (ξ 0 1) ≠ 0 := fun z => h0 (by rw [e1, z, zero_smul])
  refine ⟨?_, fun z hz => by rw [e1]; exact gen_Pi e hU hχ hz c0⟩
  have fl : 𝔣.Flat fun z => ofL e _ (fE (Φy_L (y_ne hU.1 hχ z)) n) := ⟨fun z => ofL_mem_Pi e hU hχ _, fun z z' k hk => by
    classical simp only [ofL_apply₂, fE, Set.indicator_apply, (Φy_L (y_ne hU.1 hχ _)).K (mul_mem w0_K hk)]⟩
  obtain ⟨c, m, c1, c2⟩ := unit_laurent (by simpa using hΛ.2.1 _ fl 1) (open_ne e hc hψ hU hχ hΛ)
  refine ⟨e (ξ 0 1) * c, m, mul_ne_zero c0 c1, fun z => ?_⟩
  obtain ⟨W, hW⟩ := exists_isCasselmanShalika hψ (𝔣.y χ z)
  refine ⟨W, hW, fun a => ?_⟩
  have := whittaker_fE_zero_eq_mul_prod (y_ne hU.1 hχ z) hψ (whittaker_comp_ofL_unipotent e hU hχ (hΛ.1 z).1)
  simp only [LinearMap.comp_apply] at this
  rw [e1, rightTranslate_smul, map_smul, cs_fam e hψ hU hχ (hΛ.1 z).1 hW, this, c2, smul_eq_mul]; ring
omit e in
theorem e7Sph (F : Type) [Field F] [NumberField F] (n : ℕ) : SphericalWhittakerProperties F n := by
  intro v ψ 𝔣 z hc h1 hU hz
  obtain ⟨e⟩ := exists_equiv hU.1
  obtain ⟨χ, hχ⟩ := exists_sat hU.1
  obtain ⟨Λ, hΛ⟩ := inJac_ps hc h1 𝔣 hU.1
  let T : 𝔣.Fn →ₗ[ℂ] GL (Fin n) (Fv F v) → ℂ := LinearMap.pi fun a => Λ z ∘ₗ rtL a
  have Tr : ∀ g ξ, T (rt g ξ) = rt g (T ξ) := fun g ξ => funext fun a => by simp [T, rightTranslate_mul₂]
  have eW : 𝔣.FamilyWhittakerModel ψ z = (𝔣.InducedFamilySpace z).map T := le_antisymm (fun W h => let ⟨ξ, a, b⟩ := exists_eq_jacquet_of_mem_whittakerModel hΛ h; ⟨ξ, a, b.symm⟩)
    (by rintro _ ⟨ξ, a, rfl⟩; exact Submodule.subset_span ⟨Λ z, (hΛ.1 z).1, ξ, a, rfl⟩)
  set φ := ofL e _ (fE (Φy_L (y_ne hU.1 hχ z)) 0) with hφ
  have φK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k φ = φ := fun k hk => by rw [hφ, rt_ofL, fix_fE _ 0 k (mem_partialIwahori_iff.2 ⟨hk, by simp⟩)]
  have gen : ∀ c : ℂ, c ≠ 0 → Submodule.span ℂ (Set.range fun g => rt g (T (c • φ))) = 𝔣.FamilyWhittakerModel ψ z := fun c hc => by
    rw [eW, ← gen_Pi e hU hχ hz hc, Submodule.map_span, ← Set.range_comp]; simp only [← Tr]; rfl
  have n0 : ∀ c : ℂ, c ≠ 0 → T (c • φ) ≠ 0 := fun c hc k => by
    obtain ⟨W, a, b⟩ := exists_mem_whittakerModel_one_ne_zero ⟨Λ, hΛ⟩ z
    rw [← gen c hc, k] at a
    simp only [rightTranslate_zero, Set.range_const, Submodule.span_zero_singleton, Submodule.mem_bot] at a
    exact b (by simp [a])
  obtain ⟨c, c0, c1⟩ : ∃ c : ℂ, c ≠ 0 ∧ (Unram v ψ → T (c • φ) 1 = 1) := by
    by_cases hψ : Unram v ψ
    · obtain ⟨W, hW⟩ := exists_isCasselmanShalika hψ (𝔣.y χ z)
      have : Λ z φ ≠ 0 := fun k => n0 1 one_ne_zero (funext fun a => by
        simpa [T, k] using (cs_fam e hψ hU hχ (hΛ.1 z).1 hW a).trans (by rw [← hφ, k, zero_mul]))
      exact ⟨_, inv_ne_zero this, fun _ => by simp [T, this]⟩
    · exact ⟨1, one_ne_zero, fun h => (hψ h).elim⟩
  refine ⟨T (c • φ), eW ▸ ⟨_, Submodule.smul_mem _ _ (ofL_mem_Pi e hU hχ _), rfl⟩, n0 c c0,
    fun k hk => by rw [← Tr, rightTranslate_smul, φK k hk], c1, fun W' h hK => ?_, gen c c0⟩
  obtain ⟨ξ, a, rfl⟩ := eW ▸ h
  obtain ⟨x, rfl⟩ := exists_ofL_eq_of_mem_Pi e hU hχ a
  let D : AD (ρL (Φy v (𝔣.y χ z))) (IntegralGLSubgroup v (Fin n)) fun _ => 1 := ⟨ρL_smooth, integralGLSubgroup_compact, chr_one _⟩
  have e1 := map_average_eq_of_forall D (T ∘ₗ ofL e _) (y := x) fun k hk => by
    rw [one_smul, LinearMap.comp_apply, ← rt_ofL, Tr, hK k hk]
  rw [sph_fix (y_ne hU.1 hχ z) (x := av D x) fun k hk => by simpa using smul_action_average D hk x] at e1
  exact ⟨(av D x).1 1 / c, by rw [← e1, ← map_smul, smul_smul, div_mul_cancel₀ _ c0, map_smul, map_smul]; rfl⟩
end LocalHarmonicAnalysis.Sph
