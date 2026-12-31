import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.Projection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.Statement


namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries

theorem projection_of_isNormProperties_atEveryPrime (hI : IsNormProperties p) (hP : FractionFieldNormCompletion) : LogarithmicDerivativeProjectionBoundAtEveryPrime p := by
  intro _ g m G B Y H C0 hH r ν hG hN hC
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  obtain ⟨V⟩ := rr_env hI hP B Y r ν hG hN
  have hne : ∀ u (hu : u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ), u ≠ 0 → V.j ⟨u, V.AlmostInvariantOrderField1 _ hu⟩ ≠ 0 :=
    fun u hu h0 h => h0 (congrArg Subtype.val (V.inj _ h))
  refine ⟨fun u hu h0 => by simpa only [V.norm_j] using norm_pos_iff.2 (hne u hu h0), fun η hη => ?_⟩
  obtain ⟨Φ, hfin, hb, hψ, hgood⟩ := exists_finite_stable_extension_brackets V hr H
  have hfin' : FiniteDimensional (fixedRationalFunctionClosure V H) Φ.toSubalgebra.toSubmodule := hfin
  have hp1 : 1 < ‖polynomialToCompletion V (MvPolynomial.C ((p : G.CC)⁻¹))‖ := by
    rw [evC_norm, norm_inv, G.norm_p, inv_inv]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hη' : 0 < η / (|C0| + 1) := by positivity
  obtain ⟨S, ⟨U, hU, hUS⟩, hS⟩ := exists_subfield_approx_almost_invariant (fixedRationalFunctionClosure V H) (isClosed_fixedRationalFunctionClosure V H)
    ⟨_, K0_K V H (C_mem_fixedRationalFunctionField V H (inv_mem (natCast_mem _ p))), hp1⟩ Φ.toSubalgebra.toSubmodule Φ.one_mem
    (openSubgroupFilter Y.Γ) V.ψ V.iso ⟨H, hH, fun σ hσ => ⟨K_psi V H hσ, hψ σ hσ⟩⟩ hgood _ hη'
  refine ⟨U ⊓ H, hU.inter hH, inf_le_right, fun u hu v hv hu0 hv0 i => ?_⟩
  let u1 : V.R := ⟨u, V.AlmostInvariantOrderField1 _ hu⟩
  let v1 : V.R := ⟨v, V.AlmostInvariantOrderField1 _ hv⟩
  let du : V.R := ⟨_, V.AlmostInvariantOrderField1 _ (pderiv_of_mem_Gp B Y H i hu)⟩
  let dv : V.R := ⟨_, V.AlmostInvariantOrderField1 _ (pderiv_of_mem_Gp B Y H i hv)⟩
  have hu1 : V.j u1 ≠ 0 := hne u hu hu0
  have hv1 : V.j v1 ≠ 0 := hne v hv hv0
  have hyΦ : V.j du / V.j u1 - V.j dv / V.j v1 ∈ Φ :=
    sub_mem (div_mem (j_mem_intermediateField_of_mem_Gp V H Φ hb du (pderiv_of_mem_Gp B Y H i hu)) (j_mem_intermediateField_of_mem_Gp V H Φ hb u1 hu))
      (div_mem (j_mem_intermediateField_of_mem_Gp V H Φ hb dv (pderiv_of_mem_Gp B Y H i hv)) (j_mem_intermediateField_of_mem_Gp V H Φ hb v1 hv))
  have hy : ‖V.j du / V.j u1 - V.j dv / V.j v1‖ ≤ C0 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hu1), V.norm_j, V.norm_j]; exact hC u hu i
    · rw [norm_neg, norm_div, div_le_iff₀ (norm_pos_iff.2 hv1), V.norm_j, V.norm_j]; exact hC v hv i
  have hdl := fun σ (hσ : σ ∈ H) t => dl_of_pderiv_bound V H hC u1 v1 du dv hu hv hu1 hv1 i rfl rfl hσ t
  generalize V.j du / V.j u1 - V.j dv / V.j v1 = y at hyΦ hy hdl
  obtain ⟨q, hqK, hqn, hq⟩ := hS y hyΦ
  obtain ⟨gq, kq, hg, hk, hk0, hd⟩ := exists_rational_approx_fixed_coeff V H hqK (lt_min hη one_pos)
  have hkn : 0 < ‖polynomialToCompletion V kq‖ := norm_pos_iff.2 hk0
  refine ⟨gq, kq, hg, hk, fun h => hk0 (by rw [h, map_zero]), ?_, fun σ hσ t => ?_⟩
  · rw [← norm_polynomialToCompletion V, ← norm_polynomialToCompletion V, ← div_le_iff₀ hkn, ← norm_div]
    have := norm_sub_norm_le (polynomialToCompletion V gq / polynomialToCompletion V kq) q
    rw [norm_sub_rev] at this
    linarith [min_le_right η 1]
  have hc1 : ‖polynomialToCompletion V (MvPolynomial.C (Y.ch σ (B.wt i)))‖ = 1 := by rw [evC_norm, norm_gal_ch_eq_one]
  have h1 := hq σ (hUS hσ.1) _ (K0_K V H (C_mem_fixedRationalFunctionField V H (ch_mem_F Y H σ (B.wt i)))) _
    (K0_K V H (C_mem_fixedRationalFunctionField V H (beta_F B Y H i t))) hc1
  have h2 := hdl σ hσ.2 t
  have hk1 : V.ψ σ (polynomialToCompletion V kq) ≠ 0 := (map_ne_zero _).2 hk0
  have h3 : η / (|C0| + 1) * ‖y‖ ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self C0]) hη.le
  rw [← norm_polynomialToCompletion V, ← norm_polynomialToCompletion V, ← norm_polynomialToCompletion V]
  simp only [map_add, map_sub, map_mul, ← psi_polynomialToCompletion]
  rw [← norm_mul, ← div_le_iff₀ (norm_pos_iff.2 (mul_ne_zero hk0 hk1)), ← norm_div]
  generalize polynomialToCompletion V (MvPolynomial.C (Y.ch σ (B.wt i))) = c at hc1 h1 h2 ⊢
  generalize polynomialToCompletion V (MvPolynomial.C (B.β i t)) = b at h1 h2 ⊢
  have e : (c * V.ψ σ (polynomialToCompletion V gq) * polynomialToCompletion V kq - polynomialToCompletion V gq * V.ψ σ (polynomialToCompletion V kq) +
      b * polynomialToCompletion V kq * V.ψ σ (polynomialToCompletion V kq)) / (polynomialToCompletion V kq * V.ψ σ (polynomialToCompletion V kq)) =
      (c * V.ψ σ q - q + b) + (-(c * V.ψ σ (q - polynomialToCompletion V gq / polynomialToCompletion V kq)) + (q - polynomialToCompletion V gq / polynomialToCompletion V kq)) := by
    rw [map_sub, map_div₀]; field_simp; ring
  rw [e]
  have h4 := (hd.trans_le (min_le_left η 1)).le
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans (max_le_max ?_ h3)) ?_)
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 zero_le_two
  · refine ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h4)).trans (le_max_right _ _)
    rwa [norm_neg, norm_mul, hc1, one_mul, V.iso]

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
