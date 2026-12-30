import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.RationalFunctions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Lemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction
namespace Loc
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {β : Multiset ℂ} {P Q : ℂ[X]} {μ : Measure (v.adicCompletion K)} [μ.IsAddHaarMeasure] {c : ℤ → ℂ} {N : ℤ} {w r e : ℂ}

def F4 (v : Pl K) (μ : Measure (v.adicCompletion K)) {n : ℕ} (Ψ : ℝ → Mx n (v.adicCompletion K) → ℂ) (φ : G K n → ℂ) (β : Multiset ℂ) (N : ℤ) (w r : ℂ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g, w * qs v s ^ N * eulerFactorPolynomial β (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (Ψ R) φ s g = r * eul' v β (qs v s) * φ g

section
variable {n : ℕ} {φ : G K n → ℂ}
theorem haar (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] : (muM μ n n).IsAddHaarMeasure := by
  have := (s_GodementJacquet_St_lcF K v).1
  have : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  exact Measure.pi.isAddHaarMeasure _

theorem zetaIntegral_neg_test (h : ∀ g, φ (g * finitePlaceEmbedding v (-1)) = e * φ g) (Ψ s g) : LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => Ψ (-x)) φ s g = e * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := haar (n := n) μ
  have := Measure.IsAddHaarMeasure.isNegInvariant_of_regular (muM μ n n)
  rw [LocalGodementJacquetZeta, LocalGodementJacquetZeta, ← integral_neg_eq_self, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have d : ‖(of (-x)).det‖ = ‖(of x).det‖ := by rw [← neg_of, det_neg]; simp
  simp only [neg_neg, d]
  by_cases u : IsUnit (of x)
  · have u' : IsUnit (of (-x)) := u.neg
    rw [dif_pos u, dif_pos u', show u'.unit = u.unit * -1 from Units.ext (by simp [neg_of]), map_mul, ← mul_assoc, h]; ring
  · rw [dif_neg u, dif_neg fun u' : IsUnit (of (-x)) => u ((IsUnit.neg_iff _).1 u')]; ring

theorem Zt_conj_eq_conj_Zt_neg (R s g) : LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (TruncatedTraceCharacter₂ v n R) (fun g => conj (φ g)) (conj s) g = conj (LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => TruncatedTraceCharacter₂ v n R (-x)) φ s g) := by
  obtain ⟨ρ, χ⟩ := s_LocalZetaFunction_St_chr K v
  rw [LocalGodementJacquetZeta, LocalGodementJacquetZeta, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have : conj (psi (ev v (-(of x).trace))) = psi (ev v (of x).trace) := by
    rw [← inv_eq_conj ((adelic_analysis_additive_character K).2.1 _)]
    exact inv_eq_of_mul_eq_one_right ((χ.add _ _).symm.trans (χ.one _ (by simpa using χ.pos.le)))
  simp only [TruncatedTraceCharacter₂, map_mul, ← exp_conj, apply_dite conj, apply_ite conj, ← neg_of, trace_neg, norm_neg, this]
  simp [-ofReal_log, map_ofNat]

theorem zetaIntegral_change_haar (μ μ' : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] (n : ℕ) :
    ∃ t > (0 : ℝ), ∀ Ψ (φ : G K n → ℂ) s g, LocalGodementJacquetZeta μ' (finitePlaceEmbedding v) Ψ φ s g = t * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := haar (n := n) μ
  have := haar (n := n) μ'
  refine ⟨_, NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (muM μ' n n) (muM μ n n)), fun Ψ φ s g => ?_⟩
  rw [LocalGodementJacquetZeta, LocalGodementJacquetZeta, ← real_smul, ← NNReal.smul_def, ← integral_smul_nnreal_measure, ← Measure.isAddLeftInvariant_eq_smul]

theorem F4.bar (h : F4 v μ (fun R x => TruncatedTraceCharacter₂ v n R (-x)) φ β N w r) : F4 v μ (TruncatedTraceCharacter₂ v n) (fun g => conj (φ g)) (β.map conj) N (conj w) (conj r) :=
  h.mono fun R ⟨σ, h⟩ => ⟨σ, fun s hs g => by
    rw [← conj_conj s, Zt_conj_eq_conj_Zt_neg, residueCpow_conj, eul_conj, eul'_conj, ← map_zpow₀]
    simpa only [map_mul] using congrArg conj (h (conj s) hs g)⟩
end

variable {f : Form K} {φ : G K f.n → ℂ} {d : Pl K → ℕ} {a : ℤ}
theorem localEquation_iff_rel (hG : HasScalarZetaCoefficients v μ f c) (hR : Rep v f.n c P Q) (hφ : InCuspidalClass f φ) (hw : w ≠ 0) : F4 v μ (TruncatedTraceCharacter₂ v f.n) φ β N w r ↔ Rel v P Q β (-N) (r / w) := by
  obtain ⟨hQ, σ, hσ⟩ := hR
  have k : ∀ᶠ R : ℝ in atTop, ∀ s : ℂ, max σ ((f.n + 1) / 2) < s.re → ∀ g, Q.eval (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (TruncatedTraceCharacter₂ v f.n R) φ s g = P.eval (qs v s) * φ g :=
    (s_LocalZetaFunction_St_gs3 K v μ f c φ hG hφ).mono fun R h s hs g =>
      ((h s g (max_lt_iff.1 hs).2.le).mul_left _).unique (by simpa only [mul_assoc] using (hσ s (max_lt_iff.1 hs).1).mul_right (φ g))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨R, k, τ, h⟩ := (k.and h).exists
    obtain ⟨g, hg : φ g ≠ 0⟩ := Function.ne_iff.1 hφ.1.ne
    refine eq_of_eq_on_residueCpow (v := v) (fun X _ => P.differentiableAt.mul (eul_diff β X)) (fun X hX => ?_) fun s (hs : max τ (max σ ((f.n + 1) / 2)) < _) => ?_
    · simp only [eul'_eq]
      exact (((differentiableAt_zpow.2 (.inl hX)).const_mul _).mul Q.differentiableAt).mul ((eul_diff _ _).comp X ((differentiableAt_inv hX).const_mul _))
    have := zpow_ne_zero N (residueCpow_ne_zero (v := v) s)
    rw [_root_.zpow_neg]
    field_simp
    apply mul_right_cancel₀ hg
    linear_combination Q.eval (qs v s) * h s (max_lt_iff.1 hs).1 g - w * qs v s ^ N * eulerFactorPolynomial β (qs v s) * k s (max_lt_iff.1 hs).2 g
  · obtain ⟨τ, hτ⟩ := far v hQ
    refine k.mono fun R k => ⟨max τ (max σ ((f.n + 1) / 2)), fun s hs g => mul_left_cancel₀ (hτ s (max_lt_iff.1 hs).1) ?_⟩
    have := zpow_ne_zero N (residueCpow_ne_zero (v := v) s)
    have h := h _ (residueCpow_ne_zero (v := v) s)
    rw [_root_.zpow_neg] at h
    field_simp at h
    linear_combination φ g * h + w * qs v s ^ N * eulerFactorPolynomial β (qs v s) * k s (max_lt_iff.1 hs).2 g

theorem eventually_localEquation_iff {D : (Ad K)ˣ} (hd : ‖pv v D.val‖ = q v ^ d v) : (∀ᶠ R : ℝ in atTop, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g, w * ((q v ^ a * ‖pv v D.val‖ ^ f.n : ℝ) : ℂ) ^ (-s) * eulerFactorPolynomial β (qs v s) *
    LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => TruncatedTraceCharacter₂ v f.n R (-x)) φ s g = r * conj (eulerFactorPolynomial β (qs v (1 - conj s))) * φ g) ↔ F4 v μ (fun R x => TruncatedTraceCharacter₂ v f.n R (-x)) φ β (a + f.n * d v) w r := by
  rw [hd, ← pow_mul', ← zpow_natCast, ← zpow_add₀ (one_pos.trans (q1 v)).ne']
  simp only [cpow_neg_eq_residueCpow_zpow, conj_euler_residueCpow_reflect, F4, Nat.cast_mul]

theorem neg_iff (hG : HasScalarZetaCoefficients v μ f c) (hR : Rep v f.n c P Q) (hφ : InCuspidalClass f φ) (hw : w ≠ 0) (he : Sgn v f e) :
    F4 v μ (fun R x => TruncatedTraceCharacter₂ v f.n R (-x)) φ β N w r ↔ Rel v P Q β (-N) (r * (e / w)) := by
  obtain ⟨g, hg : φ g ≠ 0⟩ := Function.ne_iff.1 hφ.1.ne
  have e2 : e * e = 1 := mul_right_cancel₀ hg (by rw [mul_assoc, ← he φ hφ, ← he φ hφ, mul_assoc, ← map_mul]; simp)
  have e0 := left_ne_zero_of_mul_eq_one e2
  rw [show r * (e / w) = r / (w * e) by field_simp; linear_combination r * e2, ← localEquation_iff_rel hG hR hφ (mul_ne_zero hw e0)]
  simp only [F4, zetaIntegral_neg_test (he φ hφ), mul_assoc, mul_left_comm e]

theorem sgn (v : Pl K) (hf : Eigen f) : ∃ e, e ^ 2 = 1 ∧ Sgn v f e := by
  obtain ⟨φ, hφ⟩ := s_LocalZetaFunction_eigenformClassNonempty K f hf
  obtain ⟨ω, -, hω⟩ := s_LocalZetaFunction_St_cau K f φ {v} hφ
  obtain ⟨y, hy⟩ := JacquetLanglandsSteinberg.exists_localEmbedding_scalarMatrix_eq (n := f.n) v (-1)
  rw [show blockScalarDiagonal f.n (-1) = (-1 : GL (Fin f.n) (v.adicCompletion K)) from Units.ext (by simp [JacquetLanglandsSteinberg.scalarUnit_val_eq_smul_one])] at hy
  have J := (adelicAnalysis_aux_three_holds K f.n).jF v
  have cm := fun g => hy ▸ Proofs₂.FourierCoefficientOneStep.scalarMatrix_mul_comm₁₁ y g
  have ac : ∀ (F : G K f.n → ℂ) g, act (.single (finitePlaceEmbedding v (-1)) 1 - .single 1 (ω y)) F g = F (g * finitePlaceEmbedding v (-1)) - ω y * F g := fun F g => by
    rw [act, Finsupp.sum_sub_index (fun _ _ _ => by ring), Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring), one_mul, mul_one]
  have he : Sgn v f (ω y) := fun ψ hψ g => by
    obtain ⟨-, -, M, -, hM⟩ := id hψ
    rw [← sub_eq_zero, ← ac]
    refine congrFun (s_WhittakerRays_St_adm2 K v f φ ψ M _ hφ hψ (fun x hx => ?_) (fun F hF x g hx => ?_) (fun F hF _ => _root_.funext fun g => ?_)
      fun x g hx => hM x g ⟨hx.1, by simp [IsTrivialOff], hx.2.2⟩) g
    · obtain h | h := Finset.mem_union.1 (Finsupp.support_sub hx) <;> rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
      exacts [⟨(J _).1, fun u hu => (J _).2.2 u (by simpa using hu)⟩, ⟨map_one _, fun _ _ => map_one _⟩]
    · rw [ac, ac, mul_assoc, ← cm, ← mul_assoc, hF x _ hx, hF x _ hx]
    · rw [ac, ← cm, hy, (hω F hF).2.2, sub_self, Pi.zero_apply]
  obtain ⟨g, hg : φ g ≠ 0⟩ := Function.ne_iff.1 hφ.1.ne
  exact ⟨_, mul_right_cancel₀ hg (by rw [sq, mul_assoc, ← he φ hφ, ← he φ hφ, mul_assoc, ← map_mul]; simp), he⟩

theorem dif : ∃ d : Pl K → ℕ, Dif d ∧ ∀ᶠ v in cofinite, d v = 0 := by
  have B := adelic_analysis_basis_statement K
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  have : ∀ v, ∃ d : ℕ, ‖pv v D.val‖ = q v ^ d := fun v => by
    have h := ((B.nrm v (pv v D.val)).2.1 (-WithZero.log (Valued.v (pv v D.val)))).1 (by rw [neg_neg, WithZero.exp_log (by simpa using (D.isUnit.map (pv v)).ne_zero)])
    have l := hD.2.1 v
    rw [map_units_inv, norm_inv, h, ← _root_.zpow_neg, zpow_le_one_iff_right₀ (q1 v), neg_nonpos] at l
    exact ⟨_, by rw [h, ← zpow_natCast, Int.toNat_of_nonneg l]⟩
  choose d hd using this
  refine ⟨d, fun D' h v => hd v ▸ (Proofs₂.UnramifiedAdditiveCharacterProof.dif_le B v h hD).antisymm (Proofs₂.UnramifiedAdditiveCharacterProof.dif_le B v hD h), (B.ae D.val).mono fun v h => ?_⟩
  by_contra d0
  exact (one_lt_pow₀ (q1 v) d0).not_ge (hd v ▸ h)

theorem n0 (h : ‖w‖ = 1) : w ≠ 0 := norm_ne_zero_iff.1 (h ▸ one_ne_zero)
theorem isEps {r : ℝ} (hβ : ∀ z ∈ β, z ≠ 0 ∧ ‖z‖ ≤ 1) (hw : ‖w‖ = 1) (hd : Dif d) (hG : HasScalarZetaCoefficients v μ f c) (hR : Rep v f.n c P Q) (he : Sgn v f e) (hr : 0 < r)
    (h : Rel v P Q β (-(a + f.n * d v)) (r * (e / w))) : IsEps v f β a w := ⟨hβ, hw, fun μ' _ D hD => by
  obtain ⟨t, t0, ht⟩ := zetaIntegral_change_haar μ μ' f.n
  refine ⟨t * r, mul_pos t0 hr, fun φ hφ => (eventually_localEquation_iff (hd D hD v)).2 (((neg_iff hG hR hφ (n0 hw) he).2 h).mono fun R ⟨σ, h⟩ => ⟨σ, fun s hs g => ?_⟩)⟩
  rw [ht, ofReal_mul]
  linear_combination t * h s hs g⟩

theorem f4 (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] (h : IsEps v f β a w) (hf : Eigen f) (hd : Dif d) :
    ∃ r > (0 : ℝ), ∃ φ, InCuspidalClass f φ ∧ F4 v μ (fun R x => TruncatedTraceCharacter₂ v f.n R (-x)) φ β (a + f.n * d v) w r :=
  let ⟨D, hD⟩ := adelic_analysis_aux_one K; let ⟨φ, hφ⟩ := s_LocalZetaFunction_eigenformClassNonempty K f hf; let ⟨r, hr, h⟩ := h.2.2 μ D hD
  ⟨r, hr, φ, hφ, (eventually_localEquation_iff (hd D hD v)).1 (h φ hφ)⟩

theorem has (hf : Eigen f) : Has ⟨1, fun _ => f, 0⟩ (FunctorialLifts₂.sat f) := ⟨fun _ => rfl, hf.mono fun v h => ⟨fun _ => FunctorialLifts₂.sat f v, fun _ => FunctorialLifts₂.HasSatakeParameterAt.sat h, by simp⟩⟩

theorem lr_eq (L : LocalRootRules K) (hf : Eigen f) (hG : HasScalarZetaCoefficients v μ f c) (hR : Rep v f.n c P Q) (h : Rel v P Q β N r) (hβ : ∀ z ∈ β, z ≠ 0 ∧ ‖z‖ ^ 2 < q v) : lr (FunctorialLifts₂.sat f) v = β := by
  obtain ⟨φ, hφ⟩ := s_LocalZetaFunction_eigenformClassNonempty K f hf
  obtain ⟨o, ho⟩ := s_WhittakerRays_St_o0 K v f hf
  obtain ⟨P', Q', σ, hP, hQ, o', hS⟩ := s_LocalZetaFunction_seriesQuotientWithOrders K v μ f o c φ hφ ho hG
  rw [← neg_neg N, ← div_one r, ← localEquation_iff_rel hG hR hφ one_ne_zero, localEquation_iff_rel hG ⟨hQ, σ, hS⟩ hφ one_ne_zero] at h
  exact L.eq _ v β ⟨_, fun _ => o, has hf, fun _ => ho, by simpa using h.poles hP hβ o'⟩

theorem loc (b : Base K) : Local K := fun f v hf => by
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  obtain ⟨c, P, Q, β, C, j, hG, hR, -, -, ray, hC, h⟩ := s_SelbergMembership_St_loc K v μ f hf
  obtain ⟨e, e2, he⟩ := sgn v hf
  obtain ⟨d, hd, -⟩ := dif (K := K)
  obtain ⟨_, _, _, ⟨_, E⟩, -⟩ := b.2.2 _ (b.2.1.sat _ _ (has hf)).1
  have e1 : ‖e‖ = 1 := norm_eq_one_of_pow_eq_one e2 two_ne_zero
  have := n0 e1
  obtain rfl := lr_eq b.2.1 hf hG hR h fun z hz => ⟨(ray z hz).1, by
    have := s_WhittakerRays_St_half K v f z (ray z hz)
    rw [ht, div_lt_iff₀ (Real.log_pos (q1 v))] at this
    rw [← Real.log_lt_log_iff (pow_pos (norm_pos_iff.2 (ray z hz).1) 2) (one_pos.trans (q1 v)), Real.log_pow]
    push_cast; linarith⟩
  have C0 := norm_pos_iff.2 hC
  have C1 := ofReal_ne_zero.2 C0.ne'
  have ex : IsEps v f _ (epsilonExponentAndRootNumber v f).1 (epsilonExponentAndRootNumber v f).2 := Classical.epsilon_spec (p := fun x : ℤ × ℂ => IsEps v f (lr (FunctorialLifts₂.sat f) v) x.1 x.2)
    ⟨(-j - f.n * d v, ‖C‖ * e / C), isEps (E v).2 (by simp [e1, hC]) hd hG hR he C0 (by convert show Rel v P Q _ j C from h using 1; exacts [by ring, by field_simp])⟩
  have u : ∀ β a w, IsEps v f β a w → β = lr (FunctorialLifts₂.sat f) v ∧ (a, w) = (-j - f.n * d v, ‖C‖ * e / C) := fun β a w i => by
    obtain ⟨r, hr, φ, hφ, k⟩ := f4 μ i hf hd
    have w0 := n0 i.2.1
    have r0 := ofReal_ne_zero.2 hr.ne'
    rw [neg_iff hG hR hφ w0 he] at k
    obtain rfl := lr_eq b.2.1 hf hG hR k fun z hz => ⟨(i.1 z hz).1, (pow_le_one₀ (norm_nonneg _) (i.1 z hz).2).trans_lt (q1 v)⟩
    obtain ⟨rfl, rfl⟩ := k.uniq h (by simp [*]) hC hR.1
    refine ⟨rfl, Prod.ext (by ring) ?_⟩
    simp only [norm_mul, norm_div, e1, i.2.1, norm_real, Real.norm_of_nonneg hr.le, div_one, mul_one]
    field_simp
  exact fun β a w => ⟨fun i => ⟨(u _ _ _ i).1, (u _ _ _ i).2.trans (u _ _ _ ex).2.symm⟩, by rintro ⟨rfl, e⟩; rwa [← e] at ex⟩

end Loc
open Loc

theorem s_eps : St_eps := fun K _ _ _ b =>
  have ex := fun f v hf => (loc b f v hf _ _ _).2 ⟨rfl, rfl⟩
  { loc := loc b
    dif := dif
    sgn := fun _ => sgn
    one := fun f v β a w μ _ D φ r hβ hw hD hφ hr h => by
      have hf : Eigen f := hφ.2.1.mono fun _ ⟨a, h, _⟩ => ⟨a, h⟩
      obtain ⟨c, P, Q, -, -, -, hG, hR, -⟩ := s_SelbergMembership_St_loc K v μ f hf
      obtain ⟨e, -, he⟩ := sgn v hf
      obtain ⟨d, hd, -⟩ := dif (K := K)
      exact isEps hβ hw hd hG hR he hr ((neg_iff hG hR hφ (n0 hw) he).1 ((eventually_localEquation_iff (hd D hD v)).1 h))
    gam := fun f v e d hf he hd μ _ c P Q hG hR =>
      let ⟨r, hr, _, hφ, k⟩ := f4 μ (ex f v hf) hf hd
      ⟨r, hr, neg_add' (epsilonExponentAndRootNumber v f).1 _ ▸ (neg_iff hG hR hφ (n0 (ex f v hf).2.1) he).1 k⟩
    bar := fun f hf => ⟨⟨f.n, f.pos, _, Proofs₂.ConjugateCuspForms.cusp_conj _ f.cusp⟩, rfl, fun v => Proofs₂.ConjugateCuspForms.sat_conj v _, fun v d hd μ _ c P Q hG hR => by
      obtain ⟨r, hr, φ, hφ, k⟩ := f4 μ (ex f v hf) hf hd
      have w1 := (ex f v hf).2.1
      have := (localEquation_iff_rel hG hR (s_IwahoriForms_St_clB K _ _ _ _ _ _ φ (hf.mono fun v ⟨a, h⟩ => ⟨a, h, Proofs₂.ConjugateCuspForms.sat_conj v _ a h⟩) hφ) (by simpa using n0 w1)).1 k.bar
      rw [← inv_eq_conj w1, div_inv_eq_mul, conj_ofReal, neg_add'] at this
      exact ⟨r, hr, this⟩⟩ }

end GeneralLinearForms.EpsilonFactors₂
