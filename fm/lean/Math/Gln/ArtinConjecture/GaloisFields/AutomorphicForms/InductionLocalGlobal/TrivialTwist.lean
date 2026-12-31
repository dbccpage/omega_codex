import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e51
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

lemma eq_of_realCharacter_eq_one {e : Bool} {t : ℝ} (h : ∀ x : ℝˣ, ArchimedeanLanglandsParameter.realQuasiCharacter e.toNat (t * I) (x : ℝ) = 1) : e = false ∧ t = 0 := by
  constructor
  · have h1 := h (-1)
    cases e
    · rfl
    · exfalso
      simp [ArchimedeanLanglandsParameter.realQuasiCharacter] at h1
      norm_num at h1
  · by_contra ht
    have h1 := h (Units.mk0 (Real.exp (Real.pi / t)) (Real.exp_pos _).ne')
    simp only [ArchimedeanLanglandsParameter.realQuasiCharacter, Units.val_mk0, sign_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at h1
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'), ← Complex.ofReal_log (Real.exp_pos _).le,
      Real.log_exp] at h1
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have : ((Real.pi / t : ℝ) : ℂ) * (t * I) = Real.pi * I := by
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I] at h1
    norm_num at h1

lemma eq_of_complexCharacter_eq_one {k : ℤ} {t : ℝ} (h : ∀ z : ℂˣ, ArchimedeanLanglandsParameter.complexQuasiCharacter k (t * I) (z : ℂ) = 1) : k = 0 ∧ t = 0 := by
  constructor
  · by_contra hk
    have hz : Complex.exp ((Real.pi / k : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
    have h1 := h (Units.mk0 _ hz)
    simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, Units.val_mk0, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one,
      Complex.one_cpow, mul_one] at h1
    rw [← Complex.exp_int_mul] at h1
    have : (k : ℂ) * ((Real.pi / k : ℝ) * I) = Real.pi * I := by
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I] at h1
    norm_num at h1
  · by_contra ht
    have hx := Real.exp_pos (Real.pi / (2 * t))
    have h1 := h (Units.mk0 (Real.exp (Real.pi / (2 * t)) : ℂ) (by exact_mod_cast hx.ne'))
    simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, Units.val_mk0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] at h1
    rw [div_self (by exact_mod_cast hx.ne'), one_zpow, one_mul,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le, Real.log_exp] at h1
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have : ((Real.pi / (2 * t) : ℝ) : ℂ) * (2 * (t * I)) = Real.pi * I := by
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I] at h1
    norm_num at h1

lemma realTensor_one (P : RealParameter₄) : tensorReal P {(.inl (false, 0), 0)} = P := by
  conv_rhs => rw [← Multiset.map_id P, ← Multiset.bind_singleton]
  unfold ArtinGalois.Par.tensorReal SymmetricPowerDeduction.Loc.tenP
  refine Multiset.bind_congr fun c _ => ?_
  obtain ⟨b | b, x⟩ := c <;> simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition]

lemma complexTensor_one (P : ComplexParameter₅) : tensorComplex P {(0, ((0 : ℝ) : ℂ) * I)} = P := by
  conv_rhs => rw [← Multiset.map_id P, ← Multiset.bind_singleton]
  unfold ArtinGalois.Par.tensorComplex
  refine Multiset.bind_congr fun c _ => ?_
  simp

theorem isHeckeTwist_self (hM : Main) (hk : HeckeCharacterRankOneForm) (hO : OpsEx) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (F : Type) [Field F] [NumberField F] (ζ : Fam F) : IsHeckeCharacterTwist r ζ ζ := by
  have hHk : IsUnitaryHeckeCharacter₇ (1 : (RamanujanSelberg.Ad F)ˣ →* Circle) := ⟨continuous_const, fun _ => rfl⟩
  have h1 := (hk F).1 1 hHk
  have hfun : (fun g : RamanujanSelberg.G F 1 => (((1 : (RamanujanSelberg.Ad F)ˣ →* Circle) (Matrix.GeneralLinearGroup.det g) : Circle) : ℂ)) =
      fun _ => 1 := by funext g; simp
  rw [hfun] at h1
  let χ₀ : RamanujanSelberg.Form F := ⟨1, Nat.one_pos, fun _ => 1, h1.1⟩
  have hsph : Sph χ₀.φ := h1.2
  obtain ⟨c, hc⟩ := (hM.comp a ε r hL F (single χ₀) (fun _ => hsph)).1
  have hc' : OfForm r χ₀ c := ((hO a ε r hL F F).2.2.2.2.2 χ₀ c).1 hc
  have h1n : c.n = 1 := hc'.1.symm
  obtain ⟨hfin, hre, hco⟩ := hM.compOne a ε r hL F χ₀ c rfl hc'
  have hsub : Subsingleton (Fin c.n) := Fin.subsingleton_iff_le_one.2 (by omega)
  let k : Fin c.n := ⟨0, by omega⟩
  have hdet : ∀ v w, ((c.fin v).ρ w).det = 1 := by
    intro v w
    have := hfin v w 1
    simpa [χ₀] using this.symm
  have hρ : ∀ v w, (c.fin v).ρ w = 1 := by
    intro v w; ext i j
    rw [Subsingleton.elim i k, Subsingleton.elim j k, Matrix.one_apply_eq,
      ← Matrix.det_eq_elem_of_subsingleton ((c.fin v).ρ w) k, hdet]
  have hN : ∀ v, (c.fin v).N = 0 := by
    intro v
    obtain ⟨m, hm⟩ := (c.fin v).nil
    haveI : Nonempty (Fin c.n) := ⟨k⟩
    have h0 : (c.fin v).N.det ^ m = 0 := by rw [← Matrix.det_pow, hm, Matrix.det_zero]
    have h0' := pow_eq_zero_iff'.1 h0
    ext i j
    rw [Subsingleton.elim i k, Subsingleton.elim j k, ← Matrix.det_eq_elem_of_subsingleton ((c.fin v).N) k, h0'.1,
      Matrix.zero_apply]
  refine ⟨χ₀, c, rfl, hc', fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · refine ⟨by rw [h1n, mul_one], LinearMap.mk₂ ℂ (fun a b => b k • a) (fun _ _ _ => smul_add _ _ _)
      (fun _ _ _ => smul_comm _ _ _) (fun _ _ _ => by simp [add_smul]) (fun _ _ _ => by simp [mul_smul]),
      ?_, fun a b => ⟨?_, fun w => ?_⟩⟩
    · refine eq_top_iff.2 fun z _ => Submodule.subset_span ⟨z, fun _ => 1, by simp⟩
    · rw [hN v]
      simp [Matrix.mulVec_smul]
    · rw [hρ v w]
      simp [Matrix.mulVec_smul]
  · obtain ⟨e, t, hce, hch⟩ := hre w hw
    have : ∀ x : ℝˣ, ArchimedeanLanglandsParameter.realQuasiCharacter e.toNat (t * I) (x : ℝ) = 1 := fun x => by simpa [χ₀] using (hch x 1).symm
    obtain ⟨rfl, rfl⟩ := eq_of_realCharacter_eq_one this
    rw [hce, realTensor_one]
  · obtain ⟨k', t, hce, hch⟩ := hco w hw
    have hcont : Continuous (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) := by
      have he : ⇑(NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) =
          ⇑(NumberField.InfinitePlace.Completion.extensionEmbedding w) :=
        funext (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply hw)
      rw [he]
      exact (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w).continuous
    have hcomp : ∀ y : F, NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw (algebraMap F _ y) =
        w.embedding y := fun y => by
      rw [NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
      exact NumberField.InfinitePlace.Completion.extensionEmbedding_coe w ((WithAbs.equiv _).symm y)
    have : ∀ z : ℂˣ, ArchimedeanLanglandsParameter.complexQuasiCharacter k' (t * I) (z : ℂ) = 1 := fun z => by
      simpa [χ₀] using (hch _ hcont hcomp z 1).symm
    obtain ⟨rfl, rfl⟩ := eq_of_complexCharacter_eq_one this
    rw [hce, complexTensor_one]
end ArtinGaloisProofs.e_e51
