import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.FieldPolynomials
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} {B : LatticeWithFormBasis G m} {Y : Gal G B.H0} {r : Fin (m + 1) → ℝ}
  {ν : PS m G.CC → ℝ} (V : rr_Env B Y r ν)
open AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries

theorem exists_level_lt_expConvergenceRadius (B : LatticeWithFormBasis G m) (hr : ∀ i, 0 ≤ r i) :
    ∃ N : ℕ, ∀ (b : Fin B.h → ℤ_[p]) i, r i * ‖B.β i ((p : ℤ_[p]) ^ N • b)‖ < expConvergenceRadius p := by
  obtain ⟨B0, -, hB⟩ := exists_norm_linearForm_le G.io_norm (beta_eq_sum_single B)
  have hom : 0 < expConvergenceRadius p := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pos
  have h1 : ∀ᶠ N : ℕ in atTop, ∀ i, r i * (((p : ℝ)⁻¹) ^ N * B0) < expConvergenceRadius p := by
    refine eventually_all.2 fun i => ?_
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
      AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.inv_prime_lt_one₃).mul_const B0).const_mul (r i)
    rw [zero_mul, mul_zero] at h2
    exact h2.eventually (gt_mem_nhds hom)
  obtain ⟨N, hN⟩ := h1.exists
  refine ⟨N, fun b i => lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (hr i)) (hN i)⟩
  rw [beta_map_smul, norm_mul, G.io_norm, GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, norm_pow, PadicInt.norm_p]
  exact mul_le_mul_of_nonneg_left (hB i b) (by positivity)

theorem bE_nsmul (n : ℕ) (a : Fin B.h → ℤ_[p]) : bracketInCompletion V (n • a) = bracketInCompletion V a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, bE_zero]
  | succ n ih => rw [succ_nsmul, bE_add₂, ih, pow_succ]

theorem exists_finite_stable_extension_brackets (hr : ∀ i, 0 ≤ r i) (H : Subgroup Y.Γ) : ∃ Φ : IntermediateField (fixedRationalFunctionClosure V H) V.E,
    FiniteDimensional (fixedRationalFunctionClosure V H) Φ ∧ (∀ a, bracketInCompletion V a ∈ Φ) ∧ (∀ σ ∈ H, ∀ z ∈ Φ, V.ψ σ z ∈ Φ) ∧
      ∀ z ∈ Φ, z ∈ tendstoIdentitySubfield (openSubgroupFilter Y.Γ) V.ψ := by
  classical
  obtain ⟨N, hN⟩ := exists_level_lt_expConvergenceRadius B hr
  let S : Set V.E := Set.range fun l : Fin B.h => bracketInCompletion V (Pi.single l 1)
  let Φ := IntermediateField.adjoin (fixedRationalFunctionClosure V H) S
  have hK : ∀ z ∈ fixedRationalFunctionClosure V H, z ∈ Φ := fun z hz => Φ.algebraMap_mem ⟨z, hz⟩
  have hb : ∀ a, bracketInCompletion V a ∈ Φ := fun a => by
    choose d hd using fun l => Ideal.mem_span_singleton.1 (PadicInt.appr_spec N (a l))
    have e : a = (∑ l, (a l).appr N • (Pi.single l 1 : Fin B.h → ℤ_[p])) + (p : ℤ_[p]) ^ N • d := by
      funext l
      rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single l (fun j _ hj => by simp [Pi.single_eq_of_ne' hj])
        (by simp), Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← hd l]
      simp
    rw [e, bE_add₂]
    refine mul_mem ?_ (hK _ (bE_mem_K_of_lt_expConvergenceRadius V hr H (hN d)))
    refine Finset.sum_induction _ (fun x => bracketInCompletion V x ∈ Φ) (fun x y hx hy => ?_) ?_ fun l _ => ?_
    · rw [bE_add₂]; exact mul_mem hx hy
    · rw [bE_zero]; exact one_mem _
    · rw [bE_nsmul]; exact pow_mem (IntermediateField.subset_adjoin _ S (Set.mem_range_self l)) _
  have hle : ∀ L : Subfield V.E, fixedRationalFunctionClosure V H ≤ L → (∀ a, bracketInCompletion V a ∈ L) → ∀ z ∈ Φ, z ∈ L := fun L h1 h2 z hz => by
    have : Φ ≤ L.toIntermediateField fun x => h1 x.2 := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨l, rfl⟩
      exact h2 _
    exact this hz
  refine ⟨Φ, ?_, hb, fun σ hσ => hle (Φ.toSubfield.comap (V.ψ σ)) (fun z hz => hK _ (K_psi V H hσ z hz))
    fun a => ?_, hle _ (rationalFunctionClosure_le_tendstoIdentitySubfield V H) (bE_mem_good V hr)⟩
  · refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨l, rfl⟩
    refine IsIntegral.of_pow (n := p ^ N) (pow_pos (Fact.out : p.Prime).pos N) ?_
    have h1 := bE_mem_K_of_lt_expConvergenceRadius V hr H (hN (Pi.single l 1))
    rw [show (p : ℤ_[p]) ^ N • (Pi.single l 1 : Fin B.h → ℤ_[p]) = (p ^ N : ℕ) • Pi.single l 1 by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul], bE_nsmul] at h1
    exact isIntegral_algebraMap (x := (⟨_, h1⟩ : fixedRationalFunctionClosure V H))
  · rw [Subfield.mem_comap, psi_bE_eq_bE_ac]; exact hb _

theorem j_mem_intermediateField_of_mem_Gp (H : Subgroup Y.Γ) (Φ : IntermediateField (fixedRationalFunctionClosure V H) V.E) (hb : ∀ a, bracketInCompletion V a ∈ Φ)
    (u : V.R) (hu : (u : PS m G.CC) ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ) : V.j u ∈ Φ := by
  have : GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ ≤ (Φ.toSubfield.toSubring.comap V.j).map V.R.subtype := by
    refine Subring.closure_le.2 ?_
    rintro x (⟨c, hc, rfl⟩ | ⟨a, -, rfl⟩)
    · exact ⟨V.pR (MvPolynomial.C c), Φ.algebraMap_mem ⟨_, K0_K V H (C_mem_fixedRationalFunctionField V H hc)⟩,
        (V.almostInvariantOrderField2 _).trans (MvPolynomial.coe_C c)⟩
    · exact ⟨_, hb a, rfl⟩
  obtain ⟨x, hx, e⟩ := this hu
  obtain rfl : x = u := Subtype.ext e
  exact hx

theorem exists_rational_approx_fixed_coeff (H : Subgroup Y.Γ) {q : V.E} (hq : q ∈ fixedRationalFunctionClosure V H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ gq kq : MvPolynomial (Fin (m + 1)) G.CC, (∀ I, MvPolynomial.coeff I gq ∈ Y.RestrictionKernelFixedSet H) ∧
      (∀ I, MvPolynomial.coeff I kq ∈ Y.RestrictionKernelFixedSet H) ∧ polynomialToCompletion V kq ≠ 0 ∧ ‖q - polynomialToCompletion V gq / polynomialToCompletion V kq‖ < δ := by
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 hq δ hδ
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  rw [Subring.closure_eq] at hy hz
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := hz
  have hc : ∀ (f : MvPolynomial (Fin (m + 1)) (characterKernelFixedField Y H)) I,
      MvPolynomial.coeff I (MvPolynomial.map (characterKernelFixedField Y H).subtype f) ∈ Y.RestrictionKernelFixedSet H := fun f I => by
    rw [CompatibilityTheory.MvPolynomial.coeff_map]; exact (MvPolynomial.coeff I f).2
  rw [dist_eq_norm] at hd
  by_cases h0 : polynomialToCompletion V (MvPolynomial.map (characterKernelFixedField Y H).subtype z) = 0
  · refine ⟨_, _, hc 0, hc 1, by simp, ?_⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, h0] at hd
    simpa using hd
  · exact ⟨_, _, hc y, hc z, h0, hd⟩

theorem dl_of_pderiv_bound (H : Subgroup Y.Γ) {C0 : ℝ}
    (hC : ∀ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, ∀ i, ν (pderiv (R := G.CC) i u) ≤ C0 * ν u)
    (u v du dv : V.R) (hu : (u : PS m G.CC) ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ)
    (hv : (v : PS m G.CC) ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ) (hu0 : V.j u ≠ 0) (hv0 : V.j v ≠ 0) (i : Fin (m + 1))
    (hdu : (du : PS m G.CC) = pderiv (R := G.CC) i u) (hdv : (dv : PS m G.CC) = pderiv (R := G.CC) i v)
    {σ : Y.Γ} (hσ : σ ∈ H) (t : Fin B.h → ℤ_[p]) :
    ‖polynomialToCompletion V (MvPolynomial.C (Y.ch σ (B.wt i))) * V.ψ σ (V.j du / V.j u - V.j dv / V.j v) -
      (V.j du / V.j u - V.j dv / V.j v) + polynomialToCompletion V (MvPolynomial.C (B.β i t))‖ ≤
      C0 * (ν (Y.act B.wt σ u * br B.β t * v - u * Y.act B.wt σ v) / (ν u * ν v)) := by
  have hA := fun {x : PS m G.CC} (hx : x ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ) => act_mem_Gp B Y H hσ hx
  have hD := fun {x : PS m G.CC} (hx : x ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ) => pderiv_of_mem_Gp B Y H i hx
  let u' : V.R := ⟨_, V.AlmostInvariantOrderField1 _ (hA hu)⟩
  let v' : V.R := ⟨_, V.AlmostInvariantOrderField1 _ (hA hv)⟩
  let du' : V.R := ⟨_, V.AlmostInvariantOrderField1 _ (hA (hD hu))⟩
  let dv' : V.R := ⟨_, V.AlmostInvariantOrderField1 _ (hA (hD hv))⟩
  let t' : V.R := ⟨br B.β t, V.AlmostInvariantOrderField1 ∅ (br_mem_Gp B _ t)⟩
  let c := V.pR (MvPolynomial.C (Y.ch σ (B.wt i)))
  let b := V.pR (MvPolynomial.C (B.β i t))
  have hc : (c : PS m G.CC) = C (Y.ch σ (B.wt i)) := (V.almostInvariantOrderField2 _).trans (MvPolynomial.coe_C _)
  have hb : (b : PS m G.CC) = C (B.β i t) := (V.almostInvariantOrderField2 _).trans (MvPolynomial.coe_C _)
  have e1 : V.ψ σ (V.j u) = V.j u' := V.ψ_j σ _ _ rfl
  have e2 : V.ψ σ (V.j v) = V.j v' := V.ψ_j σ _ _ rfl
  have e3 : V.ψ σ (V.j du) = V.j du' := V.ψ_j σ _ _ (by rw [hdu])
  have e4 : V.ψ σ (V.j dv) = V.j dv' := V.ψ_j σ _ _ (by rw [hdv])
  have m2 : (u : PS m G.CC) * Y.act B.wt σ v ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ := mul_mem hu (hA hv)
  have m1 : Y.act B.wt σ u * br B.β t * v - u * Y.act B.wt σ v ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ :=
    sub_mem (mul_mem (mul_mem (hA hu) (br_mem_Gp B _ t)) hv) m2
  have d2 : pderiv (R := G.CC) i ((u : PS m G.CC) * Y.act B.wt σ v) = ((du * v' + u * (c * dv') : V.R) : PS m G.CC) := by
    push_cast
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_act, hc, hdu]
    ring
  have d1 : pderiv (R := G.CC) i (Y.act B.wt σ u * br B.β t * v - u * Y.act B.wt σ v) =
      ((c * du' * t' * v + u' * (b * t') * v + u' * t' * dv - (du * v' + u * (c * dv')) : V.R) : PS m G.CC) := by
    rw [map_sub, d2]
    push_cast
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, pderiv_act,
      hc, hb, hdv, show pderiv (R := G.CC) i (br B.β t) = C (B.β i t) * br B.β t from pderiv_ex _ _]
    ring
  have n1 : ν (Y.act B.wt σ u * br B.β t * v - u * Y.act B.wt σ v) =
      ‖V.j u' * V.j t' * V.j v - V.j u * V.j v'‖ := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_sub, V.norm_j]; rfl
  have h1 := hC _ m1 i
  have h2 := hC _ m2 i
  rw [d1, ← V.norm_j, n1] at h1
  rw [d2, ← V.norm_j, show ν ((u : PS m G.CC) * Y.act B.wt σ v) = ‖V.j u * V.j v'‖ by
    rw [← map_mul, V.norm_j]; rfl] at h2
  simp only [map_add, map_mul] at h2
  rw [n1, ← V.norm_j, ← V.norm_j, map_sub, map_div₀, map_div₀, e1, e2, e3, e4]
  refine norm_dlog_sub_le (c := V.j c) (b := V.j b) hu0 hv0 (by rw [← e1, V.iso]) (by rw [← e2, V.iso])
    (norm_bE_eq_one V t) ?_ h1 h2
  simp only [map_add, map_mul, map_sub]

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
