import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_norm
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.EL
open LocalCorrespondence (lf WD)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem real_character_exp (e : ℕ) (u : ℂ) (s : ℝ) : ArchimedeanLanglandsParameter.realQuasiCharacter e u (Real.exp s) = Complex.exp (u * s) := by
  have p : 0 < Real.exp s := Real.exp_pos s
  rw [ArchimedeanLanglandsParameter.realQuasiCharacter, sign_pos p, abs_of_pos p, Complex.cpow_def_of_ne_zero (by simp),
    ← Complex.ofReal_log p.le, Real.log_exp]
  simp [mul_comm]

theorem real_unitary_character_inj {e e' : Bool} {t t' : ℝ}
    (h : ∀ x : ℝˣ, ArchimedeanLanglandsParameter.realQuasiCharacter e.toNat (t * I) x = ArchimedeanLanglandsParameter.realQuasiCharacter e'.toNat (t' * I) x) : e = e' ∧ t = t' := by
  refine ⟨?_, ?_⟩
  · have h1 := h (-1)
    simp only [Units.val_neg, Units.val_one, ArchimedeanLanglandsParameter.realQuasiCharacter, sign_neg (by norm_num : (-1 : ℝ) < 0), abs_neg, abs_one,
      Complex.ofReal_one, Complex.one_cpow, mul_one] at h1
    cases e <;> cases e' <;> simp_all <;> norm_num at h1
  · have h2 : t * I = t' * I := AutomorphicRepresentationsGL.exp_inj fun s => by
      rw [← real_character_exp e.toNat, ← real_character_exp e'.toNat]
      exact h (Units.mk0 _ (Real.exp_pos s).ne')
    exact_mod_cast mul_right_cancel₀ I_ne_zero h2

theorem complex_unitary_character_inj {k k' : ℤ} {t t' : ℝ} (h : ∀ z : ℂˣ, ArchimedeanLanglandsParameter.complexQuasiCharacter k (t * I) z = ArchimedeanLanglandsParameter.complexQuasiCharacter k' (t' * I) z) : k = k' ∧ t = t' := by
  obtain ⟨h1, h2⟩ := AutomorphicRepresentationsGL.complexCharacter_injective (k := k) (k' := k') (u := t * I) (u' := t' * I) h
  exact ⟨h1, by exact_mod_cast mul_right_cancel₀ I_ne_zero h2⟩

theorem complex_character_conj (k : ℤ) (u : ℂ) (z : ℂˣ) : ArchimedeanLanglandsParameter.complexQuasiCharacter k u (AutomorphicRepresentationsGL.uC z : ℂ) = ArchimedeanLanglandsParameter.complexQuasiCharacter (-k) u z :=
  AutomorphicRepresentationsGL.Loc.chC_conj k u z.ne_zero

theorem real_character_normSq (e : ℕ) (u : ℂ) (z : ℂˣ) :
    ArchimedeanLanglandsParameter.realQuasiCharacter e u (Units.map Complex.normSq.toMonoidHom z : ℝˣ) = ArchimedeanLanglandsParameter.complexQuasiCharacter 0 u z := by
  have p : 0 < Complex.normSq z := Complex.normSq_pos.2 z.ne_zero
  show ArchimedeanLanglandsParameter.realQuasiCharacter _ _ (Complex.normSq z) = _
  rw [ArchimedeanLanglandsParameter.realQuasiCharacter, ArchimedeanLanglandsParameter.complexQuasiCharacter, sign_pos p, abs_of_pos p, Complex.normSq_eq_norm_sq, Complex.cpow_def_of_ne_zero (by simp),
    Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (by positivity),
    ← Complex.ofReal_log (by positivity), Real.log_pow]
  simp; congr 1; ring

theorem ringEquivComplexOfIsComplex_spec {E : Type} [Field E] [NumberField E] (w : InfinitePlace E) (hw : w.IsComplex) :
    Continuous (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) ∧
      ∀ y : E, InfinitePlace.Completion.ringEquivComplexOfIsComplex hw (algebraMap E _ y) = w.embedding y :=
  ⟨(InfinitePlace.Completion.isometry_extensionEmbedding w).continuous, fun y => by simp⟩

theorem exists_real_place_component_eq (hOne : CompOne) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {E : Type} [Field E]
    [NumberField E] (χ : RamanujanSelberg.Form E) (hn : χ.n = 1) (c : Fam E) (hc : OfForm r χ c) (w : InfinitePlace E)
    (hw : w.IsReal) : ∃ (e : Bool) (t : ℝ), c.re w hw = {(.inl (e, t), 0)} ∧
      ∀ x, locR χ w hw x = ArchimedeanLanglandsParameter.realQuasiCharacter e.toNat (t * I) x := by
  obtain ⟨e, t, h1, h2⟩ := (hOne a ε r hL E χ c hn hc).2.1 w hw
  refine ⟨e, t, h1, fun x => ?_⟩
  have := h2 x 1
  rw [one_mul] at this
  unfold locR
  rw [this, mul_div_assoc, div_self (ArtinGaloisProofs.e_r1.rank_one_form_apply_one_ne_zero χ hn), mul_one]

theorem exists_complexPlaceComponent_eq (hOne : CompOne) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {E : Type} [Field E]
    [NumberField E] (χ : RamanujanSelberg.Form E) (hn : χ.n = 1) (c : Fam E) (hc : OfForm r χ c) (w : InfinitePlace E)
    (hw : w.IsComplex) : ∃ (k : ℤ) (t : ℝ), c.co w hw = {(k, t * I)} ∧
      ∀ z, complexPlaceComponent₂ χ w hw z = ArchimedeanLanglandsParameter.complexQuasiCharacter k (t * I) z := by
  obtain ⟨k, t, h1, h2⟩ := (hOne a ε r hL E χ c hn hc).2.2 w hw
  refine ⟨k, t, h1, fun z => ?_⟩
  have := h2 _ (ringEquivComplexOfIsComplex_spec w hw).1 (ringEquivComplexOfIsComplex_spec w hw).2 z 1
  rw [one_mul] at this
  unfold complexPlaceComponent₂
  rw [this, mul_div_assoc, div_self (ArtinGaloisProofs.e_r1.rank_one_form_apply_one_ne_zero χ hn), mul_one]

theorem resInf (hOne : CompOne) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {χ : RamanujanSelberg.Form F} {g : RamanujanSelberg.Form K} (hn : χ.n = 1) (hB : IsCharacterBaseChange χ g) {c : Fam F} (hc : OfForm r χ c) {cs : Fin 1 → Fam K}
    (hc' : OfForm r g (cs 0)) {θ : Fam K}
    (hre : ∀ w hw, θ.re w hw = ∑ i, ((cs i).re w hw).map fun c => (c.1, c.2 + (single g).x i))
    (hco : ∀ w hw, θ.co w hw = ∑ i, ((cs i).co w hw).map fun c => (c.1, c.2 + ((single g).x i : ℂ))) :
    (∀ w hw hv, θ.re w hw = c.re (w.comap (algebraMap F K)) hv) ∧
    (∀ w hw hv, θ.co w hw = AutomorphicRepresentationsGL.restrictRealParameterToComplex (c.re (w.comap (algebraMap F K)) hv)) ∧
    ∀ w hw hv, θ.co w hw = orient (w.comap (algebraMap F K)) w (c.co (w.comap (algebraMap F K)) hv) := by
  have sre : ∀ w hw, θ.re w hw = (cs 0).re w hw := fun w hw => by rw [hre]; simp [single]
  have sco : ∀ w hw, θ.co w hw = (cs 0).co w hw := fun w hw => by rw [hco]; simp [single]
  refine ⟨fun w hw hv => ?_, fun w hw hv => ?_, fun w hw hv => ?_⟩
  · obtain ⟨e, t, h1, h2⟩ := exists_real_place_component_eq hOne hL g hB.n (cs 0) hc' w hw
    obtain ⟨e', t', h1', h2'⟩ := exists_real_place_component_eq hOne hL χ hn c hc _ hv
    obtain ⟨rfl, rfl⟩ := real_unitary_character_inj fun x => (h2 x).symm.trans ((hB.re w hw hv x).trans (h2' x))
    rw [sre, h1, h1']
  · obtain ⟨k, t, h1, h2⟩ := exists_complexPlaceComponent_eq hOne hL g hB.n (cs 0) hc' w hw
    obtain ⟨e', t', h1', h2'⟩ := exists_real_place_component_eq hOne hL χ hn c hc _ hv
    obtain ⟨rfl, rfl⟩ := complex_unitary_character_inj (k' := 0) (t' := t') fun z =>
      (h2 z).symm.trans ((hB.co1 w hw hv z).trans ((h2' _).trans (real_character_normSq _ _ z)))
    rw [sco, h1, h1']
    simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex]
  · obtain ⟨k, t, h1, h2⟩ := exists_complexPlaceComponent_eq hOne hL g hB.n (cs 0) hc' w hw
    obtain ⟨k', t', h1', h2'⟩ := exists_complexPlaceComponent_eq hOne hL χ hn c hc _ hv
    rw [sco, h1, h1', orient]
    split_ifs with hh
    · obtain ⟨rfl, rfl⟩ := complex_unitary_character_inj fun z =>
        (h2 z).symm.trans ((hB.co2 w hw hv z).trans (by rw [if_pos hh]; exact h2' z))
      rfl
    · obtain ⟨rfl, rfl⟩ := complex_unitary_character_inj (k' := -k') fun z =>
        (h2 z).symm.trans ((hB.co2 w hw hv z).trans (by rw [if_neg hh, h2']; exact complex_character_conj _ _ z))
      simp

end ArtinGaloisProofs.e_norm
