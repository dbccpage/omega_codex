import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Kuznetsov.Formula

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.KuznetsovSpectralSide
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.Arcs (Bump zInf FarRight)
variable {n r : ℕ}

theorem orth (H : HilbertSpaceProperties n) (C : ∀ σ : Class n, CuspidalClassProperties σ) {χ : Class n → Fn n} (h : ∀ σ : Class n, σ.Has (χ σ)) {a : Class n → ℂ} (ha : ∀ σ, ‖a σ‖ = 1)
    (F : Finset (Class n)) : Fa (∑ σ ∈ F, a σ • χ σ) ∧ nrm (∑ σ ∈ F, a σ • χ σ) ^ 2 = ∑ σ ∈ F, nrm (χ σ) ^ 2 := by
  obtain ⟨e, he⟩ := H.emb
  have z : Fa (0 : Fn n) := ⟨⟨⟨continuous_const, 0, by simp⟩, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
  have k : Fa (∑ σ ∈ F, a σ • χ σ) ∧ e (∑ σ ∈ F, a σ • χ σ) = ∑ σ ∈ F, a σ • e (χ σ) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨z, norm_eq_zero.1 ((he 0 0 0 z z).2.2.2.symm.trans (by simp [nrm]))⟩
    | insert i F hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      obtain ⟨a1, a2, -⟩ := he (a i) (χ i) _ (h i).toFa ih.1
      exact ⟨a1, by rw [a2, ih.2]⟩
  refine ⟨k.1, ?_⟩
  rw [(he 0 _ _ k.1 k.1).2.2.2, k.2, norm_sq_sum_smul_of_orthogonal (fun i j ne => (he 0 _ _ (h j).toFa (h i).toFa).2.2.1.symm.trans ((C j).orth i _ _ ne.symm (h j) (h i))) ha]
  exact Finset.sum_congr rfl fun σ _ => by rw [(he 0 _ _ (h σ).toFa z).2.2.2]

theorem key (hr : 1 ≤ r) (lo : St_local) (H : HilbertSpaceProperties (r + 1)) (C : ∀ σ : Class (r + 1), CuspidalClassProperties σ) (sob : SobolevTypeConvolutionSupBound) (hker : St_ker) {S : Finset (Pl ℚ)} {w : Pl ℚ}
    (hw : w ∉ S) (K : Cut r) {β : BumpFunctionData (r + 1)} (hβ : Bump β) (m₀ : ℕ) (y : ℝ) : ∃ B, 0 ≤ B ∧ ∀ (m : ℕ) (χ : Class (r + 1) → Fn (r + 1)), (∀ σ : Class (r + 1), σ.Has (χ σ)) →
      (∀ σ, (∀ v ∈ S, IsFixedByLocalSet v (princ v (r + 1) m₀) (χ σ)) ∧ IsFixedByLocalSet w (lastRowCongruence w (r + 1) m) (χ σ) ∧ SphOff (insert w S) (χ σ)) → ∀ s : ℂ, |s.re| ≤ y → ∀ F : Finset (Class (r + 1)),
      ∑ σ ∈ F, ‖zI S K 0 (sm β (χ σ)) s‖ ≤ B * q w ^ ((r + 1) * m) * √(∑ σ ∈ F, nrm (χ σ) ^ 2) := by
  obtain ⟨kc, ks, -⟩ := hker r hr S K 0 fun _ _ _ => by simp
  have lc : Continuous (lnd : G ℚ r → ℝ) := (adelic_analysis_logarithm_statement ℚ).cont.comp GeneralLinearGroup.continuous_det
  have ki : Integrable (fun h => ‖ker S K 0 h‖ * Real.exp ((y + 1 + r) * |lnd h|)) Measure.haar :=
    (kc.norm.mul (continuous_const.mul lc.abs).rexp).integrable_of_hasCompactSupport ks.norm.mul_right
  obtain ⟨Ω, cΩ, hΩ⟩ := exists_compact_norm_whittaker_le (ks.isCompact.image (Proofs₂.LastRowFamilies.cont_up r.le_succ))
  obtain ⟨Cs, hs⟩ := sob (r + 1) (by omega) β Ω ((1 - (r + 1 : ℕ) : ℂ) / 2).re hβ cΩ
  obtain ⟨Ω₀, L₀, -, O⟩ := exists_isAdmissibleOperator_smoothing H hβ
  have q0 (v : Pl ℚ) : 0 < q v := zero_lt_one.trans (q_one v)
  refine ⟨(∫ h, ‖ker S K 0 h‖ * Real.exp ((y + 1 + r) * |lnd h|) ∂Measure.haar) * √(|Cs| * ∏ v ∈ S, q v ^ ((r + 1) * (r + 1) * m₀)),
    mul_nonneg (integral_nonneg fun h => by positivity) (Real.sqrt_nonneg _), fun m χ hχ l s sy F => ?_⟩
  choose a a1 a2 using fun σ => Complex.exists_norm_eq_mul_self (zI S K 0 (sm β (χ σ)) s)
  have e (h : G ℚ r) : ‖ker S K 0 h * cexp ((s - 1 + r / 2) * lnd h)‖ ≤ ‖ker S K 0 h‖ * Real.exp ((y + 1 + r) * |lnd h|) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (exp_strip sy r _) (norm_nonneg _)
  have hk : Integrable (fun h => ker S K 0 h * cexp ((s - 1 + r / 2) * lnd h)) Measure.haar :=
    ki.mono' (kc.mul (continuous_const.mul (continuous_ofReal.comp lc)).cexp).aestronglyMeasurable (.of_forall e)
  have b σ : Bc (χ σ) := (hχ σ).toFa.toAu.toBc
  have E : zI S K 0 (sm β (∑ σ ∈ F, a σ • χ σ)) s = (∑ σ ∈ F, ‖zI S K 0 (sm β (χ σ)) s‖ : ℝ) := by
    rw [O.sum _ F a χ fun σ _ => b σ, zI_finset_sum_smul hk F a fun σ => (O.keep _).1 (b σ), ofReal_sum]
    exact Finset.sum_congr rfl fun σ _ => (a2 σ).symm
  obtain ⟨fa, nf⟩ := orth H C hχ a1 F
  have fx v U (h : ∀ σ, IsFixedByLocalSet v U (χ σ)) : IsFixedByLocalSet v U (∑ σ ∈ F, a σ • χ σ) := fixedAt_sum F fun σ => fixedAt_smul _ (h σ)
  obtain ⟨U, eU⟩ : ∃ U : ∀ v : Pl ℚ, Set (AdicGeneralLinear v (r + 1)), ∀ v, U v = if v = w then lastRowCongruence v (r + 1) m else princ v (r + 1) m₀ := ⟨_, fun _ => rfl⟩
  have U1 : U w = lastRowCongruence w (r + 1) m := by simp [eU]
  have U2 v (hv : v ∈ S) : U v = princ v (r + 1) m₀ := by
    have c : v ≠ w := fun c => hw (c ▸ hv)
    simp [eU, c]
  have hU : ∀ v ∈ insert w S, IsOpen (U v) ∧ U v ⊆ KO v (r + 1) ∧ IsFixedByLocalSet v (U v) (∑ σ ∈ F, a σ • χ σ) := by
    refine Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, fun v hv => ?_⟩
    · rw [U1]
      exact ⟨(lo.grp w _ m _ (.tail _ (.head _))).2.1, fun _ hx => hx.1, fx w _ fun σ => (l σ).2.1⟩
    · rw [U2 v hv]
      exact ⟨(lo.grp v _ m₀ _ (.head _)).2.1, fun _ hx => hx.1, fx v _ fun σ => (l σ).1 v hv⟩
  have hV : 1 ≤ (∏ v ∈ insert w S, vol (U v)) * (q w ^ ((r + 1) * m) * ∏ v ∈ S, q v ^ ((r + 1) * (r + 1) * m₀)) := by
    rw [Finset.prod_insert hw, U1, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    refine one_le_mul_of_one_le_of_one_le (lo.row _ _ _) (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun v hv => ?_)
    rw [U2 v hv]
    exact (lo.grp v _ m₀ _ (.head _)).2.2.2
  have sup : ∀ g ∈ Ω, ‖sm β (∑ σ ∈ F, a σ • χ σ) g‖ ≤ √(|Cs| * ∏ v ∈ S, q v ^ ((r + 1) * (r + 1) * m₀)) * q w ^ ((r + 1) * m) * √(∑ σ ∈ F, nrm (χ σ) ^ 2) := fun g hg => by
    have t := hs β ((1 - (r + 1 : ℕ)) / 2) (insert w S) U _ hβ (fun _ => le_rfl) rfl fa (fun v hv => fx v _ fun σ => (l σ).2.2 v hv) hU g hg
    rw [nf] at t
    exact sq_step t (Finset.sum_nonneg fun _ _ => sq_nonneg _) hV (one_le_pow₀ (q_one w).le) (Finset.prod_nonneg fun v _ => (pow_pos (q0 v) _).le)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← norm_real, ← E, mul_assoc, mul_assoc, ← mul_assoc (√_)]
  exact norm_zetaIntegral_le ki e (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_pos (q0 w) _).le) (Real.sqrt_nonneg _)) fun h hh =>
    hΩ _ _ sup _ ⟨h, subset_tsupport _ hh, rfl⟩

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.KuznetsovSpectralSide

namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions KuznetsovSpectralSide

theorem s_kuznetsov (lo : St_local) (hil : HilbertPeterssonConvolutionStatement) (sob : SobolevTypeConvolutionSupBound) (cls : St_class) (dec : St_dec) (hker : St_ker) (hon : St_only) (row : St_row) :
    St_kuznetsov := by
  intro r hr S c hc w hw D hD
  have H := hil (r + 1) (by omega)
  have C := (cls (r + 1) (by omega)).1
  have De := dec (r + 1) (by omega)
  have dc : Disc S c := fun i v hv => (hc i v hv).le
  have q0 : 0 < q w := zero_lt_one.trans (q_one w)
  obtain ⟨Cr, hrow⟩ := row r hr w (c · w) fun i => hc i w hw
  refine ⟨Cr + (r + 1 : ℕ) * Real.log (q w), fun K β m₀ hβ => ?_⟩
  choose B B0 hB using key hr lo H C sob hker hw K hβ m₀
  have θ0 : 0 ≤ q w ^ (-(1 / 4) : ℝ) := by positivity
  have θ1 : q w ^ (-(1 / 4) : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (q_one w) (by norm_num)
  have hθ := @pw _ (q_one w).le
  generalize q w ^ (-(1 / 4) : ℝ) = θ at θ0 θ1 hθ
  have θ2 : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.2 (sub_nonneg.2 θ1.le)
  refine ⟨(1 - θ)⁻¹ * B 2, fun m hm Φ φ dΦ lΦ => ?_⟩
  choose μ hμ using hrow m hm
  have A := De _ _ dΦ
  have d' := A.inf β hβ
  have lφ σ : Level S m₀ w m (φ σ) := level_map' lΦ fun v U e => A.fix v U e σ
  have au σ : Au (φ σ) := (dΦ.1 σ).toFa.toAu
  have au' σ : Au (sm β (φ σ)) := (d'.1 σ).toFa.toAu
  have ha j (σ : Class (r + 1)) : σ.Has (actAt w (μ j) (φ σ)) := ((C σ).keep _ (dΦ.1 σ)).2.1 _
  have hs j σ : Au (sm β (actAt w (μ j) (φ σ))) := (((C σ).keep _ (ha j σ)).2.2.1 β _ hβ).toFa.toAu
  obtain ⟨u, eu⟩ : ∃ u : ℕ → Class (r + 1) → ℂ → ℂ, ∀ j σ, u j σ = fun s => qs w s ^ j * zI S K 0 (sm β (actAt w (μ j) (φ σ))) s := ⟨_, fun _ _ => rfl⟩
  rw [exp_level q0]
  have ub y (s : ℂ) (h1 : 1 < s.re) (h2 : s.re ≤ y) j (F : Finset (Class (r + 1))) :
      ∑ σ ∈ F, ‖u j σ s‖ ≤ θ ^ j * (B y * (Real.exp (Cr * m) * q w ^ ((r + 1) * m)) * √(∑ σ ∈ F, nrm (φ σ) ^ 2)) := by
    have a := hB y m _ (ha j) (fun σ => ⟨fun v hv => fixedAt_actAt_of_ne (fun e : v = w => hw (e ▸ hv)) _ ((lφ σ).1 v hv), (hμ j _ (au σ) (lφ σ).2.1).1,
      fun v hv => fixedAt_actAt_of_ne (fun e : v = w => hv (e ▸ Finset.mem_insert_self _ _)) _ ((lφ σ).2.2 v hv)⟩) s (by rw [abs_of_pos (by linarith)]; exact h2) F
    have b := sqrt_sum (by positivity) (fun _ => nrm_nonneg _) (fun σ => (hμ j _ (au σ) (lφ σ).2.1).2.2 σ (dΦ.1 σ)) F
    have := B0 y
    simp only [eu, norm_mul, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left b (by positivity))) (norm_nonneg _)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hθ h1.le j) (by positivity))
    rw [qs]; ring
  have jb y (s : ℂ) h1 h2 := geo_sum θ0 θ1 (ub y s h1 h2)
  have jd σ : DifferentiableOn ℂ (fun s => ∑' j, u j σ s) {s | 1 < s.re} := strips fun x hx y => by
    refine differentiableOn_tsum_of_summable_norm ((summable_geometric_of_lt_one θ0 θ1).mul_right _) (fun j => ?_) (open_strip x y) fun j s h =>
      (Finset.sum_singleton (fun σ => ‖u j σ s‖) σ).ge.trans (ub y s (hx.trans h.1) h.2.le j {σ})
    rw [eu]
    exact (((differentiable_id.neg.const_cpow (.inl (ofReal_ne_zero.2 q0.ne'))).pow j).mul (hon r hr S K _ (hs j σ)).1).differentiableOn
  have je σ (s : ℂ) (h : r + 2 < s.re) : ∑' j, u j σ s = zI S K (only w c) (sm β (φ σ)) s := by
    simp only [eu]
    refine ((hon r hr S K _ (au' σ)).2 c dc w hw _ (fun j => ⟨hs j σ, ?_⟩) s h.le).tsum_eq
    have a := hμ j _ (au' σ) (fixedAt_smoothing H hβ (lφ σ).2.1)
    rw [sm_actAt_comm H hβ _ (au σ).toBc]
    exact ⟨fun x hx => a.1 _ (up_row hx m), a.2.1⟩
  refine ⟨fun σ s => ∑' j, u j σ s, fun σ => ⟨jd σ, _, je σ⟩, ⟨strips fun x hx y => ?_, ?_⟩, fun s h F => ?_⟩
  · obtain ⟨L, hL⟩ := hD.bdd x hx
    refine diff_tsum (fun _ => sq_nonneg _) A.bessel (open_strip x y) (fun σ => ((hD.hol σ).mul (jd σ)).mono fun s h => hx.trans h.1)
      (M := |L| * ((1 - θ)⁻¹ * (B y * (Real.exp (Cr * m) * q w ^ ((r + 1) * m))))) fun s h F => ?_
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (jb y s (hx.trans h.1) h.2.le F) (abs_nonneg L)).trans_eq (by ring))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hL σ s h.1.le).trans (le_abs_self L)) (norm_nonneg _)
  · obtain ⟨x, hx⟩ := hD.eq
    refine ⟨max x (r + 2), fun s h => ?_⟩
    have h1 := (le_max_left _ _).trans_lt h
    have h2 := (le_max_right _ _).trans_lt h
    have i := (hker r hr S K c dc).2.2.2.2 (s - 1 + r / 2) (by
      rw [show (s - 1 + r / 2).re = s.re - 1 + r / 2 by simp]; linarith [r.cast_nonneg (α := ℝ)])
    refine (tsum_congr fun σ => ?_).trans (hasSum_zI_of_Dec i d' (De _ _ d').fa.toAu.toBc).tsum_eq
    rw [hx s h1 K σ _ (d'.1 σ) fun v hv => fixedAt_smoothing H hβ ((lφ σ).2.2 v hv), ← je σ s h2]
  · have := B0 2
    refine (jb 2 s h.1 h.2 F).trans ?_
    rw [mul_assoc (1 - θ)⁻¹, mul_assoc (1 - θ)⁻¹]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨nrm_nonneg _, A.bessel F⟩) (by positivity)) θ2

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
