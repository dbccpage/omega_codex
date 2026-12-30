import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.InducedExponents
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ArchimedeanExponentAgreement
open SymplecticTransfer (rt URep)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.G LocalHarmonicAnalysis.Lr.P
variable {n : ℕ}
theorem coef_conj {𝕜 : Type} [RCLike 𝕜] {χ : Fin n → 𝕜 → ℂ} {F : G 𝕜 n → ℂ} (h : Coef χ F) :
    Coef (fun a x => conj (χ a x)) fun g => conj (F g) := by
  obtain ⟨Y, t, c, s, m, b, μ, κ, w, fin, cκ, hκ, cw, ew, hF⟩ := h
  refine ⟨Y, t, c, s, m, b, μ, κ, fun y g => conj (w y g), fin, cκ, hκ, ?_, fun y p g hp => ?_, fun g => ?_⟩
  · exact Complex.continuous_conj.comp cw
  · show conj (w y (p * g)) = _ * conj (w y g)
    rw [ew y p g hp, map_mul]
    congr 1
    simp only [cB, map_prod, map_mul]
    refine prod_congr rfl fun a _ => ?_
    congr 1
    have hc : conj ((Module.finrank ℝ 𝕜 : ℂ) * rhoB n a) = (Module.finrank ℝ 𝕜 : ℂ) * rhoB n a := by simp [rhoB, map_ofNat]
    have := Complex.conj_cpow ((‖p.val a a‖ : ℝ) : ℂ) ((Module.finrank ℝ 𝕜 : ℂ) * rhoB n a)
      (by rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _)]; exact Real.pi_pos.ne)
    rw [Complex.conj_ofReal, hc] at this
    exact this.symm
  · show conj (F g) = ∫ y, conj (w y (κ y * g)) ∂μ
    rw [hF g]
    exact (integral_conj).symm
theorem complexCharHom_zero_det (s : ℂ) (g : G ℂ n) : charCompDet (complexCharHom 0 (s / 2)) g = Complex.exp (s * Real.log ‖g.val.det‖) := by
  have : ‖g.val.det‖ ≠ 0 := by simpa using g.det_ne_zero
  rw [cdet_apply_eq_det]
  show chC 0 (s / 2) _ = _
  rw [chC, zpow_zero, one_mul, ofReal_cpow_eq_exp_log (lt_of_le_of_ne (norm_nonneg _) this.symm)]
  congr 1
  ring
theorem exists_untwist_complex_principalSeries {σ : URep (G ℂ n)} {a : σ.E} {s : ℂ} {k : Fin n → ℤ} {u : Fin n → ℂ} {P : Submodule ℂ (G ℂ n → ℂ)}
    (l : P ≤ PrincipalSeriesSubmodule₂ fun i => chC (k i) (u i)) (g : IsGK P) (h : Maps (MonoidHom.id _) P
      (LinearMap.range (cf σ (fun g => Complex.exp (s * Real.log ‖g.val.det‖)) a))) :
    ∃ Q ≤ PrincipalSeriesSubmodule₂ fun i => chC (k i) (u i - s / 2), IsGK Q ∧ Maps (MonoidHom.id _) Q (MatrixCoefficientModule σ a) := by
  have E := fun (s : ℂ) (g : G ℂ n) => complexCharHom_zero_det s g
  have q : ∀ g : G ℂ n, charCompDet (complexCharHom 0 (-s / 2)) g * charCompDet (complexCharHom 0 (s / 2)) g = 1 := fun g => by
    rw [E, E, ← Complex.exp_add]; simp
  have k' := isGK_map_mulFn (charCompDet (complexCharHom 0 (-s / 2))) (smoothG_cdet (contDiffOn_complexCharHom _ _)) g
  refine ⟨_, ?_, k', maps_mul (charCompDet (complexCharHom 0 (-s / 2))) (charCompDet (complexCharHom 0 (s / 2))) q (smoothG_cdet (contDiffOn_complexCharHom _ _)) (smoothG_cdet (contDiffOn_complexCharHom _ _))
    (charCompDet (complexCharHom 0 (-s / 2))) (fun _ => rfl) (tw_mem fun g => E s g ▸ q g) (fun f hf => (k' f hf).1) ?_
    (fun f hf => ⟨f, hf, rfl⟩) h⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact mem_prin_congr (fun i x hx => by
      show chC 0 (-s / 2) x * chC (k i) (u i) x = _
      rw [chC_mul _ _ _ _ hx, zero_add]
      congr 1; ring) (cdet_mul_mem_prin (contDiffOn_complexCharHom 0 (-s / 2)) (l hf))
  · rintro _ ⟨f, hf, rfl⟩
    rwa [show ⇑(charCompDet (complexCharHom 0 (s / 2))) * mulFn (charCompDet (complexCharHom 0 (-s / 2))) f = f from funext fun x =>
      (mul_assoc _ _ _).symm.trans (by rw [mul_comm (charCompDet _ x), q, one_mul])]
theorem map_u {M P P' : Submodule ℂ (G ℝ n → ℂ)} (hM : Tw M) {e e' : Fin n → ℕ} {u u' : Fin n → ℂ}
    (l : P ≤ PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i)) (l' : P' ≤ PrincipalSeriesSubmodule₂ fun i => chR (e' i) (u' i)) (g : IsGK P) (g' : IsGK P')
    (h : Maps (MonoidHom.id _) P M) (h' : Maps (MonoidHom.id _) P' M) :
    univ.val.map u = univ.val.map u' := by
  obtain ⟨σ, a, s, ha, rfl⟩ := hM
  obtain ⟨Q, q1, q2, q3⟩ := exists_submodule_maps_untwist l g h
  obtain ⟨Q', q1', q2', q3'⟩ := exists_submodule_maps_untwist l' g' h'
  obtain ⟨F, f0, c, c'⟩ := LocalHarmonicAnalysis.Lr.P.comm ha (fun _ => qcR _ _) (fun _ => qcR _ _) q1 q1' q2 q2' q3 q3'
  have iv : ∀ e u (x : ℝ), x ≠ 0 → (chR e u x)⁻¹ = chR e (-u) x := fun e u x hx => inv_eq_of_mul_eq_one_right (by
    rw [chR_mul _ _ _ _ hx, realChar_congr_mod_two (e' := 0) (by omega) (add_neg_cancel _) hx]; simp [chR])
  have := congrArg (Multiset.map fun x => s - x)
    (zetaR iwasawaLebesgueMeasure_holds n _ _ _ _ F f0 (coef_congr (fun _ => iv _ _) c) (coef_congr (fun _ => iv _ _) c')).1
  simpa [Multiset.map_map, Function.comp_def] using this
theorem multiset_map_exponents_eq {M P P' : Submodule ℂ (G ℂ n → ℂ)} (hM : Tw M) {k k' : Fin n → ℤ} {u u' : Fin n → ℂ}
    (l : P ≤ PrincipalSeriesSubmodule₂ fun i => chC (k i) (u i)) (l' : P' ≤ PrincipalSeriesSubmodule₂ fun i => chC (k' i) (u' i)) (g : IsGK P) (g' : IsGK P')
    (h : Maps (MonoidHom.id _) P M) (h' : Maps (MonoidHom.id _) P' M) :
    univ.val.map (fun i => u i + (k i : ℂ) / 2) = univ.val.map (fun i => u' i + (k' i : ℂ) / 2) ∧
    univ.val.map (fun i => u i - (k i : ℂ) / 2) = univ.val.map (fun i => u' i - (k' i : ℂ) / 2) := by
  obtain ⟨σ, a, s, ha, rfl⟩ := hM
  obtain ⟨Q, q1, q2, q3⟩ := exists_untwist_complex_principalSeries l g h
  obtain ⟨Q', q1', q2', q3'⟩ := exists_untwist_complex_principalSeries l' g' h'
  obtain ⟨F, f0, c, c'⟩ := LocalHarmonicAnalysis.Lr.P.comm ha (fun _ => C.qcC _ _) (fun _ => C.qcC _ _) q1 q1' q2 q2' q3 q3'
  have iv : ∀ k u (x : ℂ), x ≠ 0 → (chC k u x)⁻¹ = chC (-k) (-u) x := fun k u x hx =>
    inv_eq_of_mul_eq_one_right ((chC_mul _ _ _ _ hx).trans (by simp [chC]))
  have cj : ∀ k u (x : ℂ), x ≠ 0 → conj ((chC k u x)⁻¹) = chC k (-conj u) x := fun k u x hx => by
    have := C.cjC k u hx
    have n : chC k u x ≠ 0 := left_ne_zero_of_mul_eq_one (mul_comm (chC k u x) _ ▸ this) |> fun _ => right_ne_zero_of_mul_eq_one this
    rw [← eq_inv_of_mul_eq_one_left this, Complex.conj_conj]
  constructor
  · have := congrArg (Multiset.map fun x => s / 2 - x)
      (complexExponents_of_iwasawaLebesgueMeasure iwasawaLebesgueMeasure_holds n _ _ _ _ F f0 (coef_congr (fun _ => iv _ _) c) (coef_congr (fun _ => iv _ _) c'))
    rw [Multiset.map_map, Multiset.map_map] at this
    refine (Multiset.map_congr rfl fun i _ => ?_).trans (this.trans (Multiset.map_congr rfl fun i _ => ?_)) <;>
      · simp only [Function.comp]; push_cast; ring
  · have F0 : (fun g => conj (F g)) ≠ 0 := fun e => f0 (funext fun g => by
      have := congrFun e g
      simpa using this)
    have d : Coef (fun i => chC (k i) (-conj (u i - s / 2))) (fun g => conj (F g)) :=
      coef_congr (fun i x hx => cj (k i) (u i - s / 2) x hx) (coef_conj c)
    have d' : Coef (fun i => chC (k' i) (-conj (u' i - s / 2))) (fun g => conj (F g)) :=
      coef_congr (fun i x hx => cj (k' i) (u' i - s / 2) x hx) (coef_conj c')
    have := congrArg (Multiset.map fun x => s / 2 - conj x) (complexExponents_of_iwasawaLebesgueMeasure iwasawaLebesgueMeasure_holds n _ _ _ _ _ F0 d d')
    rw [Multiset.map_map, Multiset.map_map] at this
    refine (Multiset.map_congr rfl fun i _ => ?_).trans (this.trans (Multiset.map_congr rfl fun i _ => ?_)) <;>
      · simp only [Function.comp, map_add, map_neg, map_sub, map_div₀, Complex.conj_conj, map_intCast, map_ofNat]
        ring
end UnitaryWhittaker.ArchimedeanExponentAgreement
