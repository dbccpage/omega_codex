import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Conjugation
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.G
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors
open SymmetricPowerDeduction (RI)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem tw_mem {σ : URep (G 𝕜 n)} {a : σ.E} {χ χ' c : G 𝕜 n → ℂ} (h : ∀ g, c g * χ g = χ' g) :
    ∀ f ∈ LinearMap.range (cf σ χ a), c * f ∈ LinearMap.range (cf σ χ' a) := by
  rintro _ ⟨u, rfl⟩
  exact ⟨u, funext fun g => by simp only [cf, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, ← h, mul_assoc]⟩
def tw (t x : ℝ) (a : RI × ℝ) : RI × ℝ := (Sum.map (fun c => (c.1, c.2 + t)) (fun c => (c.1, c.2 + t)) a.1, a.2 + x)
theorem tw_inj (t x : ℝ) : Function.Injective (tw t x) := by
  rintro ⟨c | c, y⟩ ⟨d | d, z⟩ <;> simp [tw, Prod.ext_iff]
theorem tensorParameter_eq (t x : ℝ) (φ : Multiset (RI × ℝ)) :
    SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) φ {(.inl (false, t), x)} = φ.map (tw t x) := by
  refine (Multiset.bind_congr fun i _ => ?_).trans (Multiset.bind_singleton _ _)
  refine (Multiset.singleton_bind _ _).trans ?_
  rcases i with ⟨⟨_ | _, c⟩ | c, y⟩ <;> rfl
theorem twR (hL : LanglandsUnitaryReal) {M : Submodule ℂ (G ℝ n → ℂ)} (h : Tw M) : ∃! φ, HasRealParameter (MonoidHom.id _) M φ := by
  obtain ⟨σ, a, s, ha, rfl⟩ := h
  obtain ⟨φ, h1, h2⟩ := hL n σ a ha
  have e : ∀ (s : ℂ) (g : G ℝ n), charCompDet (realCharHom 0 s) g = Complex.exp (s * Real.log ‖g.val.det‖) := fun s g => by
    rw [cdet_apply_eq_det, realCharHom_apply, chR, ofReal_cpow_eq_exp_log (abs_pos.2 g.det_ne_zero)]; simp [mul_comm]
  have m := fun (s : ℂ) V V' φ => parR_mul (n := n) (j := MonoidHom.id _) (V := V) (V' := V') (φ := φ) false s.im s.re
    (charCompDet (realCharHom 0 s)) fun g => by rw [Complex.re_add_im]; exact realCharHom_apply _ _ _
  refine existsUnique_of_exists_of_unique ⟨_, m s _ _ _ (tw_mem fun g => by simp [e]) h1⟩ fun x y hx hy => ?_
  have q : ∀ g : G ℝ n, charCompDet (realCharHom 0 (-s)) g * Complex.exp (s * Real.log ‖g.val.det‖) = (1 : G ℝ n → ℂ) g := fun g => by
    rw [e, ← Complex.exp_add]; simp
  have := (h2 _ (m (-s) _ _ _ (tw_mem q) hx)).trans (h2 _ (m (-s) _ _ _ (tw_mem q) hy)).symm
  rw [tensorParameter_eq, tensorParameter_eq] at this
  exact Multiset.map_injective (tw_inj _ _) this
theorem twC (hL : LanglandsUnitaryComplex) {M : Submodule ℂ (G ℂ n → ℂ)} (h : Tw M) : ∃! φ, HasComplexParameter (MonoidHom.id _) M φ := by
  obtain ⟨σ, a, s, ha, rfl⟩ := h
  obtain ⟨φ, h1, h2⟩ := hL n σ a ha
  have e : ∀ (s : ℂ) (g : G ℂ n), charCompDet (complexCharHom 0 (s / 2)) g = Complex.exp (s * Real.log ‖g.val.det‖) := fun s g => by
    rw [cdet_apply_eq_det]
    refine (complexChar_eq_zpow_mul_exp _ _ g.det_ne_zero).trans ?_
    rw [zpow_zero, one_mul]; congr 1; ring
  have m := fun (s : ℂ) V V' φ => complexParameter_twist₂ (n := n) (j := MonoidHom.id _) (V := V) (V' := V') (φ := φ) 0 (s / 2)
    (charCompDet (complexCharHom 0 (s / 2))) fun g => rfl
  refine existsUnique_of_exists_of_unique ⟨_, m s _ _ _ (tw_mem fun g => by simp [e]) h1⟩ fun x y hx hy => ?_
  have q : ∀ g : G ℂ n, charCompDet (complexCharHom 0 (-s / 2)) g * Complex.exp (s * Real.log ‖g.val.det‖) = (1 : G ℂ n → ℂ) g :=
    fun g => by rw [e, ← Complex.exp_add]; simp
  exact Multiset.map_injective (fun a b => by simp [Prod.ext_iff])
    ((h2 _ (m (-s) _ _ _ (tw_mem q) hx)).trans (h2 _ (m (-s) _ _ _ (tw_mem q) hy)).symm)
end LocalHarmonicAnalysis.Lr.G
namespace LocalHarmonicAnalysis.Lr
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc G LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem parR_iff (hF : FlathTheorem) (hL : LanglandsUnitaryReal) (hA : T.HeckeAbs) (hI : T.Inv) (π : Cusp K (Fin n)) (w) (φ) :
    HasRealParameter (jR w) π.1 φ ↔ φ = π.parR w := by
  classical
  obtain ⟨M, m0, m1, m2⟩ := flR π w
  have key : ∀ φ, HasRealParameter (jR w) π.1 φ ↔ HasRealParameter (MonoidHom.id _) M φ := fun φ =>
    exists₃_congr fun β a ε => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => by
    refine arch_core hA hI π (jR w) ?_ (StandardMaximalCompactAdelic K n ⊓ ((Pi.evalMonoidHom _ w).comp
      ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
      (isClosed_eq (show Continuous fun g : GA K (Fin n) => g.1.1 w by fun_prop) continuous_const)) inf_le_left
      (fun g k hk => ?_) (fun k hk => ?_) (hF K n π).ne m1 m2 (realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard)
    · refine ((continuous_pi fun w' => ?_).prodMk continuous_const).prodMk continuous_const
      by_cases e : w' = w
      · subst e; simpa using continuous_id'
      · simpa [e] using continuous_const
    · refine Prod.ext (Prod.ext (funext fun w' => ?_) (by simp [jR])) (by simp [jR])
      by_cases e : w' = w
      · subst e; simp [show k.1.1 w' = 1 from hk.2]
      · simp [jR, e]
    · refine ⟨_, (mem_adelicMaximalCompact.1 hk).1 w, (StandardMaximalCompactAdelic K n).mul_mem hk (inv_mem (mem_adelicMaximalCompact.2
        ⟨fun w' => ?_, fun _ => one_mem _, one_mem _⟩)), by simp [jR]⟩
      by_cases e : w' = w
      · subst e; simpa [jR] using (mem_adelicMaximalCompact.1 hk).1 w'
      · simp [jR, e]
  obtain ⟨φ0, a, b⟩ := twR hL m0
  have : π.parR w = φ0 :=
    b _ ((key _).1 (Classical.epsilon_spec ⟨φ0, (key _).2 a⟩ : HasRealParameter (jR w) π.1 (π.parR w)))
  rw [this, key]; exact ⟨b _, fun e => e ▸ a⟩
theorem complexParameter_iff_eq (hF : FlathTheorem) (hL : LanglandsUnitaryComplex) (hA : T.HeckeAbs) (hI : T.Inv) (π : Cusp K (Fin n)) (w) (φ) :
    HasComplexParameter (jC w) π.1 φ ↔ φ = π.parC w := by
  classical
  obtain ⟨M, m0, m1, m2⟩ := flC π w
  have key : ∀ φ, HasComplexParameter (jC w) π.1 φ ↔ HasComplexParameter (MonoidHom.id _) M φ := fun φ =>
    exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ => by
    refine arch_core hA hI π (jC w) ?_ (StandardMaximalCompactAdelic K n ⊓ ((Pi.evalMonoidHom _ w).comp
      ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
      (isClosed_eq (show Continuous fun g : GA K (Fin n) => g.1.2 w by fun_prop) continuous_const)) inf_le_left (fun g k hk => ?_) (fun k hk => ?_)
      (hF K n π).ne m1 m2 isGK_span_prin
    · refine (continuous_const.prodMk (continuous_pi fun w' => ?_)).prodMk continuous_const
      by_cases e : w' = w
      · subst e; simpa using continuous_id'
      · simpa [e] using continuous_const
    · refine Prod.ext (Prod.ext (by simp [jC]) (funext fun w' => ?_)) (by simp [jC])
      by_cases e : w' = w
      · subst e; simp [show k.1.2 w' = 1 from hk.2]
      · simp [jC, e]
    · refine ⟨_, (mem_adelicMaximalCompact.1 hk).2.1 w, (StandardMaximalCompactAdelic K n).mul_mem hk (inv_mem (mem_adelicMaximalCompact.2
        ⟨fun _ => one_mem _, fun w' => ?_, one_mem _⟩)), by simp [jC]⟩
      by_cases e : w' = w
      · subst e; simpa [jC] using (mem_adelicMaximalCompact.1 hk).2.1 w'
      · simp [jC, e]
  obtain ⟨φ0, a, b⟩ := twC hL m0
  have : π.parC w = φ0 := b _ ((key _).1 (Classical.epsilon_spec ⟨φ0, (key _).2 a⟩ : HasComplexParameter (jC w) π.1 (π.parC w)))
  rw [this, key]; exact ⟨b _, fun e => e ▸ a⟩
end LocalHarmonicAnalysis.Lr
end
end
section
open NumberField Matrix Filter Topology
noncomputable section
namespace LocalHarmonicAnalysis.Lr
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer
theorem locInf (hF : FlathTheorem) (hR : LanglandsUnitaryReal) (hL : LanglandsUnitaryComplex) (hI : T.Inv) (hC : T.Cusps) (hA : T.HeckeAbs) : T.LocInf := by
  intro K _ _ n π
  obtain ⟨c1, -, -, c4, -⟩ := hC K n π
  have su : Function.Surjective (adelicStarHom (K := K) (n := n)) := Function.RightInverse.surjective Loc.adelicStar_adelicStar
  have d1 : ∀ φ ∈ π.1, φ ∘ adelicStarHom ∈ π.dual.1 := fun φ h => (orElse_val π c1).ge ⟨φ, h, rfl⟩
  have d2 : ∀ χ : Hecke K, ∀ φ ∈ π.1, ⇑((Units.coeHom ℂ).comp (χ.χ.comp Loc.adelicDetHom₂)) * φ ∈ (π.tw χ).1 :=
    fun χ φ h => (orElse_val π (c4 χ)).ge ⟨φ, h, rfl⟩
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have R := fun π : Cusp K (Fin n) => Lr.parR_iff hF hR hA hI π w
    have h := (R π _).2 rfl
    refine ⟨R π, ((R _ _).1 (parR_star adelicStarHom su (adelicStar_realEmbedding w) d1 h)).symm, fun π' e =>
      ((R _ _).1 (parR_bar (fun φ h => e ▸ Loc.mem_conjSubmodule_iff.2 (by rwa [star_star])) h)).symm, fun χ e t x hχ =>
      ((R _ _).1 (parR_mul e t x _ (fun g => ?_) (d2 χ) h)).symm, fun ω hω => parR_cc _ (fun φ h g => ?_) h⟩
    · exact (congrArg (fun z => (χ.χ z : ℂ)) (adelicDet_realEmbedding w g)).trans (hχ _)
    · rw [jR_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω φ h]
  · have R := fun π : Cusp K (Fin n) => Lr.complexParameter_iff_eq hF hL hA hI π w
    have h := (R π _).2 rfl
    refine ⟨R π, ((R _ _).1 (complexParameter_starGL adelicStarHom su (adelicStar_complexEmbedding w) d1 h)).symm, fun χ k u hχ =>
      ((R _ _).1 (complexParameter_twist₂ k u _ (fun g => ?_) (d2 χ) h)).symm, fun ω hω => centralCharacter_eq_of_complexParameter ((Units.coeHom ℂ).comp
        (ω.χ.comp (Loc.adelicDetHom₂.comp ((jC w).comp (GeneralLinearGroup.scalar (Fin 1)))))) (fun φ h z g => ?_) h⟩
    · exact (congrArg (fun z => (χ.χ z : ℂ)) (adelicDet_complexEmbedding w g)).trans (hχ _)
    · rw [jC_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω φ h]; rfl
theorem complexConjLocalComponents_of_flath_langlands (hF : FlathTheorem) (hL : LanglandsUnitaryComplex) (hI : T.Inv) (hA : T.HeckeAbs) (hJ : T.Conj) : T.ComplexConjLocalComponents := by
  intro K _ _ _ n π w
  have ex := ((hJ K K (IsCMField.complexConj K).toRingEquiv n).2 π).exists
  obtain ⟨e, h1, h2⟩ : IsConj _ (π.cj (IsCMField.complexConj K).toRingEquiv) π := by
    rw [Cusp.cj, dif_pos ex]; exact ex.choose_spec
  refine ((Lr.complexParameter_iff_eq hF hL hA hI _ w _).1 (complexParameter_conj e.toMulEquiv.toMonoidHom e.surjective (fun g => ?_)
    (fun φ h => h2.ge ⟨φ, h, rfl⟩) ((Lr.complexParameter_iff_eq hF hL hA hI π w _).2 rfl))).symm
  refine (apply_eq_archimedeanConj_of_along hJ h1 _).trans (congrArg (·, 1) (Prod.ext rfl (funext fun w' => ?_)))
  by_cases e : w' = w
  · subst e; simp [cjA]
  · simp [cjA, e]
theorem locAll (hR : LanglandsUnitaryReal) (hL : LanglandsUnitaryComplex) : T.LocalComponentsAdmissible ∧ T.LocInf ∧ T.ComplexConjLocalComponents ∧ T.LocConj :=
  ⟨locF_of_flath LocalHarmonicAnalysis.flathAll inv cusps heckeAbs, Lr.locInf LocalHarmonicAnalysis.flathAll hR hL inv cusps heckeAbs,
    Lr.complexConjLocalComponents_of_flath_langlands LocalHarmonicAnalysis.flathAll hL inv heckeAbs AutomorphicRepresentationsGL.conj, locConj LocalHarmonicAnalysis.flathAll inv cusps heckeAbs⟩
end LocalHarmonicAnalysis.Lr
end
end
section
open NumberField Matrix Filter Topology
noncomputable section
namespace LocalHarmonicAnalysis.Lr
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc G LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem exists_irrGK_maps_iff_real_place (π : Cusp K (Fin n)) (w) : ∃ M, Tw M ∧ IsIrreducibleAdmissibleLieKModule M ∧ ∀ P : Submodule ℂ (GL (Fin n) ℝ → ℂ), IsGK P →
    (Maps (jR w) P π.1 ↔ Maps (MonoidHom.id _) P M) := by
  classical
  have hF := LocalHarmonicAnalysis.flathAll
  have hA := heckeAbs
  have hI := AutomorphicRepresentationsGL.inv
  obtain ⟨M, m0, m1, m2⟩ := flR π w
  refine ⟨M, m0, m1, fun P hP => ?_⟩
  refine arch_core hA hI π (jR w) ?_ (StandardMaximalCompactAdelic K n ⊓ ((Pi.evalMonoidHom _ w).comp
    ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
    (isClosed_eq (show Continuous fun g : GA K (Fin n) => g.1.1 w by fun_prop) continuous_const)) inf_le_left
    (fun g k hk => ?_) (fun k hk => ?_) (hF K n π).ne m1 m2 hP
  · refine ((continuous_pi fun w' => ?_).prodMk continuous_const).prodMk continuous_const
    by_cases e : w' = w
    · subst e; simpa using continuous_id'
    · simpa [e] using continuous_const
  · refine Prod.ext (Prod.ext (funext fun w' => ?_) (by simp [jR])) (by simp [jR])
    by_cases e : w' = w
    · subst e; simp [show k.1.1 w' = 1 from hk.2]
    · simp [jR, e]
  · refine ⟨_, (mem_adelicMaximalCompact.1 hk).1 w, (StandardMaximalCompactAdelic K n).mul_mem hk (inv_mem (mem_adelicMaximalCompact.2
      ⟨fun w' => ?_, fun _ => one_mem _, one_mem _⟩)), by simp [jR]⟩
    by_cases e : w' = w
    · subst e; simpa [jR] using (mem_adelicMaximalCompact.1 hk).1 w'
    · simp [jR, e]
theorem coreC (π : Cusp K (Fin n)) (w) : ∃ M, Tw M ∧ IsIrreducibleAdmissibleLieKModule M ∧ ∀ P : Submodule ℂ (GL (Fin n) ℂ → ℂ), IsGK P →
    (Maps (jC w) P π.1 ↔ Maps (MonoidHom.id _) P M) := by
  classical
  have hF := LocalHarmonicAnalysis.flathAll
  have hA := heckeAbs
  have hI := AutomorphicRepresentationsGL.inv
  obtain ⟨M, m0, m1, m2⟩ := flC π w
  refine ⟨M, m0, m1, fun P hP => ?_⟩
  refine arch_core hA hI π (jC w) ?_ (StandardMaximalCompactAdelic K n ⊓ ((Pi.evalMonoidHom _ w).comp
    ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
    (isClosed_eq (show Continuous fun g : GA K (Fin n) => g.1.2 w by fun_prop) continuous_const)) inf_le_left (fun g k hk => ?_) (fun k hk => ?_)
    (hF K n π).ne m1 m2 hP
  · refine (continuous_const.prodMk (continuous_pi fun w' => ?_)).prodMk continuous_const
    by_cases e : w' = w
    · subst e; simpa using continuous_id'
    · simpa [e] using continuous_const
  · refine Prod.ext (Prod.ext (by simp [jC]) (funext fun w' => ?_)) (by simp [jC])
    by_cases e : w' = w
    · subst e; simp [show k.1.2 w' = 1 from hk.2]
    · simp [jC, e]
  · refine ⟨_, (mem_adelicMaximalCompact.1 hk).2.1 w, (StandardMaximalCompactAdelic K n).mul_mem hk (inv_mem (mem_adelicMaximalCompact.2
      ⟨fun _ => one_mem _, fun w' => ?_, one_mem _⟩)), by simp [jC]⟩
    by_cases e : w' = w
    · subst e; simpa [jC] using (mem_adelicMaximalCompact.1 hk).2.1 w'
    · simp [jC, e]
theorem parR_comp (I : T.LocInf) {π : Cusp K (Fin n)} {w M} (h : IsIrreducibleAdmissibleLieKModule M ∧ Maps (jR w) M π.1) (φ) :
    HasRealParameter (MonoidHom.id _) M φ ↔ φ = π.parR w := by
  obtain ⟨M0, -, i, k⟩ := exists_irrGK_maps_iff_real_place π w
  rw [← ((I K n π).1 w).1 φ]
  refine exists₃_congr fun β a ε => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun m => maps_comp h.1 m h.2, fun m => maps_comp i ((k _ (realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard)).1 m)
      (BadulescuRenardClassification.maps_symm h.1 i ((k _ h.1.1).1 h.2))⟩
theorem parC_iff_eq_of_irrGK_maps (I : T.LocInf) {π : Cusp K (Fin n)} {w M} (h : IsIrreducibleAdmissibleLieKModule M ∧ Maps (jC w) M π.1) (φ) :
    HasComplexParameter (MonoidHom.id _) M φ ↔ φ = π.parC w := by
  obtain ⟨M0, -, i, k⟩ := coreC π w
  rw [← ((I K n π).2 w).1 φ]
  refine exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun m => maps_comp h.1 m h.2, fun m => maps_comp i ((k _ isGK_span_prin).1 m)
      (BadulescuRenardClassification.maps_symm h.1 i ((k _ h.1.1).1 h.2))⟩
end LocalHarmonicAnalysis.Lr
end
end
section
end
