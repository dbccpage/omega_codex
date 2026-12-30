import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.KSections
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.VanishingMoments
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.StandardModuleCoefficients
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Twisting
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.P
open SymplecticTransfer (rt URep)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors LocalHarmonicAnalysis.Lr.G
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ χ' : Fin n → 𝕜 → ℂ} {P P' : Submodule ℂ (G 𝕜 n → ℂ)}
theorem cf1 (q : ∀ a, IsQuasiCharacter₂ (χ a)) {f₀ f} (h0 : f₀ ∈ PrincipalSeriesSubmodule₂ χ) (h : f ∈ PrincipalSeriesSubmodule₂ χ) :
    Coef (fun a x => (χ a x)⁻¹) fun g => pr f₀ f g⁻¹ := by
  obtain ⟨v, a, b, c, -⟩ := (ext n).2.2 (fun a x => (χ a x)⁻¹) (fun g => conj (f₀ g)) (fun a => L.qc_inv (q a))
    fun t ht tt k hk => by
      rw [show f₀ (t * k) = cB χ t * f₀ k from h0.2.2 t k tt, map_mul, cB, map_prod]
      congr 1
      refine prod_congr rfl fun a _ => ?_
      rw [L.tri_K ht tt, Complex.inv_def, Complex.normSq_eq_norm_sq, (q a).un _ (L.tri_K ht tt a)]; simp
  have c := c (Complex.continuous_conj.comp (continuous_of_smoothG h0.1))
  have c' := continuous_of_smoothG h.1
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  refine ⟨MaximalCompactGL 𝕜 n, _, inferInstance, inferInstance, _, inferInstance, hm _, Subtype.val, fun y g => f y * v g,
    inferInstance, continuous_subtype_val, fun y => y.2, by unfold Function.uncurry; fun_prop,
    fun y p g hp => by simp only [a p g hp]; ring, fun g => ?_⟩
  have := inv n _ (by fun_prop) (L.inDualPrincipalSeries_of_eqv_inv q h.2.2 a g⁻¹ 1) g
  simp only [mul_inv_cancel_right, mul_one] at this
  simp only [this, pr]
  congr 1; funext k; rw [b k k.2, mul_comm]
theorem comm {σ : URep (G 𝕜 n)} {a : σ.E} (ha : a ≠ 0) (q : ∀ a, IsQuasiCharacter₂ (χ a)) (q' : ∀ a, IsQuasiCharacter₂ (χ' a)) (l : P ≤ PrincipalSeriesSubmodule₂ χ)
    (l' : P' ≤ PrincipalSeriesSubmodule₂ χ') (g : IsGK P) (g' : IsGK P') (h : Maps (MonoidHom.id _) P (MatrixCoefficientModule σ a))
    (h' : Maps (MonoidHom.id _) P' (MatrixCoefficientModule σ a)) :
    ∃ F, F ≠ 0 ∧ Coef (fun a x => (χ a x)⁻¹) F ∧ Coef (fun a x => (χ' a x)⁻¹) F := by
  obtain ⟨T, t, f, hf, f0⟩ := h
  obtain ⟨T', t', t0'⟩ := h'
  obtain ⟨u, hu⟩ := (t f hf).1
  have u0 : u.1 ≠ 0 := fun e => f0 (by rw [← hu, show u = 0 from Subtype.ext e, map_zero])
  obtain ⟨p, hp, e⟩ := standardModule_coefficients ext inv n σ a χ P T ha q l g t u
  obtain ⟨p', hp', e'⟩ := standardModule_coefficients ext inv n σ a χ' P' T' ha q' l' g' t' u
  obtain ⟨f', hf', r⟩ := onto g' (irrGK_range_coefficient σ ch1 ha) t' t0' _ ⟨u, rfl⟩
  refine ⟨_, fun z => u0 ?_, cf1 q (l hp) (l hf), ?_⟩
  · have := congrFun z 1
    rw [inv_one, ← e f hf u hu.symm, show σ.ρ 1 u.1 = u.1 from (ur σ).one _] at this
    simpa using this
  · simp only [← e f hf u hu.symm, e' f' hf' u r]
    exact cf1 q' (l' hp') (l' hf')
theorem isGK_map_mulFn (c : G 𝕜 n →* ℂ) (s : SmoothG c) (g : IsGK P) : IsGK (P.map (mulFn c)) := by
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨smoothG_mul s (g f hf).1, finiteUnder_mul_of_finiteUnder (BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (ℂ ∙ ⇑c) fun k _ => Submodule.mem_span_singleton.2
    ⟨c k, funext fun x => by simp [rt, mul_comm]⟩) (g f hf).2.1, fun k hk => ⟨c k • rt k f,
      P.smul_mem _ ((g f hf).2.2.1 k hk), funext fun x => by simp [rt, mulFn]; ring⟩, fun X =>
    ⟨lD X c 1 • f + lD X f, add_mem (P.smul_mem _ hf) ((g f hf).2.2.2 X), funext fun x => (lD_eq_of_hasDerivAt ?_).symm⟩⟩
  refine ((((hasDerivAt_lD_of_smoothG s X 1).const_mul (c x)).mul (hasDerivAt_lD_of_smoothG (g f hf).1 X x)).congr_of_eventuallyEq
    (.of_forall fun t => ?_)).congr_deriv ?_
  · simp [mulFn]
  · simp [mulFn, expG_zero]; ring
theorem qcR (e u) : IsQuasiCharacter₂ (chR e u) := ⟨by simp [chR], fun x y _ _ => by simpa only [realCharHom_apply] using (realCharHom e u).map_mul x y,
  (funext (realCharHom_apply e u) :) ▸ contDiffOn_realCharHom e u, fun x h => by
    rcases (abs_eq zero_le_one).1 h with h | h <;> simp [chR, h]⟩
theorem exists_submodule_maps_untwist {σ : URep (G ℝ n)} {a : σ.E} {s : ℂ} {e : Fin n → ℕ} {u : Fin n → ℂ} {P : Submodule ℂ (G ℝ n → ℂ)}
    (l : P ≤ PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i)) (g : IsGK P) (h : Maps (MonoidHom.id _) P
      (LinearMap.range (cf σ (fun g => Complex.exp (s * Real.log ‖g.val.det‖)) a))) :
    ∃ Q ≤ PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i - s), IsGK Q ∧ Maps (MonoidHom.id _) Q (MatrixCoefficientModule σ a) := by
  have E : ∀ (s : ℂ) (g : G ℝ n), charCompDet (realCharHom 0 s) g = Complex.exp (s * Real.log ‖g.val.det‖) := fun s g => by
    rw [cdet_apply_eq_det, realCharHom_apply, chR, ofReal_cpow_eq_exp_log (abs_pos.2 g.det_ne_zero)]; simp [mul_comm]
  have q : ∀ g : G ℝ n, charCompDet (realCharHom 0 (-s)) g * charCompDet (realCharHom 0 s) g = 1 := fun g => by
    rw [E, E, ← Complex.exp_add]; simp
  have k := isGK_map_mulFn (charCompDet (realCharHom 0 (-s))) (smoothG_cdet (contDiffOn_realCharHom _ _)) g
  refine ⟨_, ?_, k, maps_mul (charCompDet (realCharHom 0 (-s))) (charCompDet (realCharHom 0 s)) q (smoothG_cdet (contDiffOn_realCharHom _ _)) (smoothG_cdet (contDiffOn_realCharHom _ _))
    (charCompDet (realCharHom 0 (-s))) (fun _ => rfl) (tw_mem fun g => E s g ▸ q g) (fun f hf => (k f hf).1) ?_
    (fun f hf => ⟨f, hf, rfl⟩) h⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact mem_prin_congr (fun i x hx => by
      rw [realCharHom_apply, chR_mul _ _ _ _ hx, zero_add, neg_add_eq_sub]) (cdet_mul_mem_prin (contDiffOn_realCharHom 0 (-s)) (l hf))
  · rintro _ ⟨f, hf, rfl⟩
    rwa [show ⇑(charCompDet (realCharHom 0 s)) * mulFn (charCompDet (realCharHom 0 (-s))) f = f from funext fun x =>
      (mul_assoc _ _ _).symm.trans (by rw [mul_comm (charCompDet _ x), q, one_mul])]
theorem parity_count_eq_of_maps {M P P' : Submodule ℂ (G ℝ n → ℂ)} (hM : Tw M) {e e' : Fin n → ℕ} {u u' : Fin n → ℂ}
    (l : P ≤ PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i)) (l' : P' ≤ PrincipalSeriesSubmodule₂ fun i => chR (e' i) (u' i)) (g : IsGK P) (g' : IsGK P')
    (h : Maps (MonoidHom.id _) P M) (h' : Maps (MonoidHom.id _) P' M) (z : ℂ) :
    ∑ i, (if ∃ m : ℤ, u i + e i = z + 2 * m then 1 else 0) = ∑ i, if ∃ m : ℤ, u' i + e' i = z + 2 * m then 1 else 0 := by
  obtain ⟨σ, a, s, ha, rfl⟩ := hM
  obtain ⟨Q, q1, q2, q3⟩ := exists_submodule_maps_untwist l g h
  obtain ⟨Q', q1', q2', q3'⟩ := exists_submodule_maps_untwist l' g' h'
  obtain ⟨F, f0, c, c'⟩ := comm ha (fun _ => qcR _ _) (fun _ => qcR _ _) q1 q1' q2 q2' q3 q3'
  have iv : ∀ e u (x : ℝ), x ≠ 0 → (chR e u x)⁻¹ = chR e (-u) x := fun e u x hx => inv_eq_of_mul_eq_one_right (by
    rw [chR_mul _ _ _ _ hx, realChar_congr_mod_two (e' := 0) (by omega) (add_neg_cancel _) hx]; simp [chR])
  have := (zetaR iwasawaLebesgueMeasure_holds n _ _ _ _ F f0 (coef_congr (fun _ => iv _ _) c) (coef_congr (fun _ => iv _ _) c')).2 (s - z)
  have t (e : ℕ) (u : ℂ) : (∃ m : ℤ, -(u - s) + e = s - z + 2 * m) ↔ ∃ m : ℤ, u + e = z + 2 * m :=
    ⟨fun ⟨m, h⟩ => ⟨e - m, by push_cast; linear_combination -h⟩, fun ⟨m, h⟩ => ⟨e - m, by push_cast; linear_combination -h⟩⟩
  simp only [t] at this
  rw [← card_filter, ← card_filter]; convert this
theorem parity_count_EU_eq_PC {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (ε) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (z : ℂ) :
    ∑ i, (if ∃ m : ℤ, (InducingCharacterData β a ε i).2 + (InducingCharacterData β a ε i).1 = z + 2 * m then 1 else 0) = ArchimedeanBaseChange.InducingCharacterParityCount (univ.val.map a) z := by
  refine (sum_inducingCharacterData_eq_sum_blocks ε a0 fun _ p => if ∃ m : ℤ, p.2 + p.1 = z + 2 * m then 1 else 0).trans ?_
  rw [ArchimedeanBaseChange.InducingCharacterParityCount, Multiset.map_map]
  refine sum_congr rfl fun b _ => ?_
  rw [Function.comp_apply]
  generalize ε b = d
  rcases a b with ⟨c | ⟨k, t⟩, x⟩
  · rfl
  simp only [GG]
  generalize (k : ℕ) = k
  generalize x + t * Complex.I = w
  by_cases h : ∃ m : ℤ, w + (k : ℂ) / 2 = z + m
  · rw [if_pos h]
    obtain ⟨j, h⟩ := h
    have A (i : ℤ) (y : ℂ) (e : y = z + i) : (∃ m : ℤ, y = z + 2 * m) ↔ i % 2 = 0 :=
      ⟨fun ⟨m, q⟩ => by
        have : i = 2 * m := by exact_mod_cast add_left_cancel (e.symm.trans q)
        omega, fun q => ⟨i / 2, by
          have : (i : ℂ) = ((2 * (i / 2) : ℤ) : ℂ) := congrArg _ (by omega)
          rw [e, this]; push_cast; congr 3⟩⟩
    simp only [A (j + k + 1 + d) (w + k / 2 + (k + 1 + d : ℕ)) (by push_cast; linear_combination h),
      A (j - k + d) (w - k / 2 + d) (by push_cast; linear_combination h)]
    split_ifs <;> omega
  · rw [if_neg h, if_neg fun ⟨m, q⟩ => h ⟨2 * m - (k + 1 + d), by push_cast at q ⊢; linear_combination q⟩,
      if_neg fun ⟨m, q⟩ => h ⟨2 * m + k - d, by push_cast at q ⊢; linear_combination q⟩]
theorem std_le (β : SymplecticTransfer.Blocks n) (a ε) : realStandardModule β a ε ≤ PrincipalSeriesSubmodule₂ fun i => chR (InducingCharacterData β a ε i).1 (InducingCharacterData β a ε i).2 :=
  Submodule.span_le.2 fun _ h => (funext (realInducingCharacter_eq_realCharacter β a ε) :) ▸ h.1
theorem PC_finset_sum {ι : Type} (s : Finset ι) (φ : ι → Multiset (SymmetricPowerDeduction.RI × ℝ)) (z) :
    ArchimedeanBaseChange.InducingCharacterParityCount (∑ i ∈ s, φ i) z = ∑ i ∈ s, ArchimedeanBaseChange.InducingCharacterParityCount (φ i) z := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ h ih => rw [sum_insert h, sum_insert h, ← ih]; simp only [ArchimedeanBaseChange.InducingCharacterParityCount, Multiset.map_add, Multiset.sum_add]
end LocalHarmonicAnalysis.Lr.P
namespace LocalHarmonicAnalysis.Lr
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors G P
variable {n : ℕ}
theorem zetaInd {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
    {N : ∀ i, Submodule ℂ (G ℝ (m i) → ℂ)} {ψ : Fin β.r → _} {φ} {M M₀ : Submodule ℂ (G ℝ n → ℂ)} (hN : ∀ i, IsIrreducibleAdmissibleLieKModule (N i))
    (pN : ∀ i, HasRealParameter (MonoidHom.id _) (N i) (ψ i)) (hM : IsIrreducibleAdmissibleLieKModule M) (t : Tw M₀) (m0 : Maps (MonoidHom.id _) M M₀)
    (pM : HasRealParameter (MonoidHom.id _) M φ) (i : IsGKModuleIso M (ind β (fun i => ⟨m i, N i⟩) o)) (z) :
    ArchimedeanBaseChange.InducingCharacterParityCount φ z = ArchimedeanBaseChange.InducingCharacterParityCount (∑ i, ψ i) z := by
  obtain ⟨γ, a, ε, a0, -, rfl, p⟩ := pM
  choose γ' a' ε' a0' _ e p' using pN
  have gk {n} (β : SymplecticTransfer.Blocks n) a ε : IsGK (realStandardModule β a ε) := realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard
  obtain ⟨g, Φ, f1, f2⟩ := ind_onto o (fun i => gk _ _ _) hN p'
  let v (x : Fin n) := InducingCharacterData (γ' _) (a' _) (ε' _) ((SigmaBlockEquiv o).symm x).2
  have hv (i b) : v (o i b).1 = InducingCharacterData (γ' i) (a' i) (ε' i) b :=
    congrArg (fun y : Σ i, Fin (m i) => InducingCharacterData (γ' _) (a' _) (ε' _) y.2) ((SigmaBlockEquiv o).symm_apply_apply ⟨i, b⟩)
  have := parity_count_eq_of_maps t (std_le γ a ε) (ind_le o (χ := fun x => chR (v x).1 (v x).2) fun i => by
    simp only [hv]; exact std_le _ _ _) (gk _ _ _) g (maps_comp hM p m0) (maps_comp hM (maps_iso hM i f1 f2) m0) z
  rw [parity_count_EU_eq_PC ε a0, sum_o o] at this
  simp only [hv, parity_count_EU_eq_PC _ (a0' _), ← e] at this
  rw [this, PC_finset_sum]
theorem zInd (I : T.LocInf) : ArchimedeanBaseChange.InducedComponentParityCounts := by
  rintro K K' _ _ _ _ n π Q v w M _ - - hM ⟨N, hN, rfl⟩ i z
  obtain ⟨M₀, t, -, k⟩ := exists_irrGK_maps_iff_real_place π v
  exact zetaInd Q.o (fun i => (hN i).1) (fun i => (parR_comp I (hN i) _).2 rfl) hM.1 t ((k _ hM.1.1).1 hM.2)
    ((parR_comp I hM _).2 rfl) i z
end LocalHarmonicAnalysis.Lr
