import Gln.ArtinConjecture.GaloisFields.LFunctions.KatzComparison.ValueComparison
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Twist
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.SchwartzTestFunction
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.AdelicAutomorphisms
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.EpsilonProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Complex ArtinGalois.AutZ
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CuspFormCharacterTwist
variable {K : Type} [Field K] [NumberField K]
open ArtinGaloisProofs.HeckeCharacterOfForm (uF toG isCuspForm_formOfCharacter spherical_formOfCharacter formOfCharacter_mul)

theorem split (ξ : HeckeCharacter₂ K) : ∃ (t : ℝ) (χ : (RamanujanSelberg.Ad K)ˣ →* Circle), ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ ∧
    ∀ (w : RamanujanSelberg.Pl K) (y : (w.adicCompletion K)ˣ),
      (ξ.χ (locId w y) : ℂ) = (χ (uF w y) : ℂ) * ((‖(y : w.adicCompletion K)‖ : ℝ) : ℂ) ^ (t : ℂ) := by
  obtain ⟨t, ht⟩ := ((AutomorphicRepresentationsGL.heckeAbs K).2 (ArtinGaloisProofs.CharacterNormComposite.toH ξ)).1
  have hc : Continuous fun z => (ξ.χ z : ℂ) := Units.continuous_val.comp ξ.cont
  have hn : ∀ z, ‖(ξ.χ z : ℂ)‖ ≠ 0 := fun z => norm_ne_zero_iff.2 (ξ.χ z).ne_zero
  let χ : (RamanujanSelberg.Ad K)ˣ →* Circle :=
    MonoidHom.mk' (fun z => ⟨(ξ.χ z : ℂ) / (‖(ξ.χ z : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hn z])⟩)
      fun a b => Circle.ext (by simp [mul_div_mul_comm])
  refine ⟨t, χ, ⟨(hc.div (Complex.continuous_ofReal.comp hc.norm)
    fun z => Complex.ofReal_ne_zero.2 (hn z)).subtype_mk _, fun γ => Circle.ext ?_⟩, fun w y => ?_⟩
  · show (ξ.χ _ : ℂ) / _ = 1
    erw [ξ.triv γ]
    simp
  · have h := ht (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y)
    rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, ← ArtinGaloisProofs.CharacterNormComposite.toIdeleModel_localIdele] at h
    change ‖(ξ.χ (ArtinGaloisProofs.CharacterNormComposite.ofI K (ArtinGaloisProofs.CharacterNormComposite.toI K (locId w y))) : ℂ)‖ = _ at h
    rw [ArtinGaloisProofs.CharacterNormComposite.ofIdeleModel_toIdeleModel] at h
    show (ξ.χ (locId w y) : ℂ) = (ξ.χ (locId w y) : ℂ) / (‖(ξ.χ (locId w y) : ℂ)‖ : ℂ) * _
    rw [← Complex.ofReal_cpow (norm_nonneg _) t, ← h, div_mul_cancel₀ _ (by exact_mod_cast hn _)]

variable {χ : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ)

def hcOf : HeckeCharacter₂ K where
  χ := Circle.toUnits.comp χ
  cont := by
    refine Units.continuous_iff.2 ⟨continuous_subtype_val.comp hk.1, ?_⟩
    show Continuous fun z => ((Circle.toUnits (χ z))⁻¹ : ℂˣ).val
    exact (continuous_subtype_val.comp hk.1.inv).congr fun z => rfl
  triv γ := by
    show Circle.toUnits (χ _) = 1
    erw [hk.2 γ]
    exact map_one _

def cw (w : RamanujanSelberg.Pl K) : (LocalCorrespondence.lf w).Kˣ →* ℂˣ := ArtinGaloisProofs.SplitTateLocalConstantDuality.heckeCharacterLocalComponent (hcOf hk) w

theorem coe_localCharacter_apply (w : RamanujanSelberg.Pl K) (y : (w.adicCompletion K)ˣ) : (cw hk w y : ℂ) = (χ (uF w y) : ℂ) := rfl

theorem continuous_localCharacter₂ (w : RamanujanSelberg.Pl K) : Continuous (cw hk w) := ArtinGaloisProofs.SplitTateLocalConstantDuality.continuous_heckeCharacterLocalComponent _ w

theorem eventually_cw_eq_one_on_units : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ y : (w.adicCompletion K)ˣ,
    ‖(y : w.adicCompletion K)‖ = 1 → cw hk w y = 1 := by
  filter_upwards [ArtinGaloisProofs.HeckeCharacterOfForm.ae_triv hk.1] with w hw y hy
  have hv : Valued.v (y : w.adicCompletion K) = 1 := by
    rw [FinitePlace.norm_def] at hy
    exact (WithZeroMulInt.toNNReal_eq_one_iff _ (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).ne'
      (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w))).1 (NNReal.eq hy)
  obtain ⟨u, hu⟩ := ArtinGaloisProofs.HeckeCharacterOfForm.sub_unit (w.adicCompletionIntegers K).toSubring y
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hv.le)
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]))
  refine Units.ext ?_
  rw [coe_localCharacter_apply, ← hu]
  erw [hw u]
  rfl

theorem chr_val (d : (RamanujanSelberg.Ad K)ˣ) : ArtinGaloisProofs.e_tw.chr (isCuspForm_formOfCharacter hk) d = (χ d : ℂ) := by
  rw [← ArtinGaloisProofs.e_tw.det_diagonal_embedding d, ArtinGaloisProofs.e_tw.chr_det]
  simp [toG]

def tw {n : ℕ} (φ : RamanujanSelberg.G K n → ℂ) : RamanujanSelberg.G K n → ℂ := ArtinGaloisProofs.e_tw.twist (isCuspForm_formOfCharacter hk) φ

theorem tw_cusp {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) : RamanujanSelberg.IsCuspForm (tw hk φ) :=
  ArtinGaloisProofs.e_tw.cusp_twist _ h

theorem sat_tw {n : ℕ} (φ : RamanujanSelberg.G K n → ℂ) : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ a,
    RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w (tw hk φ) (a.map ((cw hk w ϖ : ℂ) * ·)) := by
  filter_upwards [spherical_formOfCharacter hk] with w ⟨z, hz⟩ ϖ hϖ a ha
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 hz.1
  have h := hz.2.2 ϖ hϖ 1 le_rfl 1
  rw [ArtinGaloisProofs.e_tw.hecke_one hz.2.1, one_mul] at h
  have e : z = (cw hk w ϖ : ℂ) := by
    rw [coe_localCharacter_apply]
    refine Eq.trans ?_ (Eq.trans h.symm rfl)
    simp [toG, Multiset.esymm, Multiset.powersetCard_one]
  exact e ▸ ArtinGaloisProofs.e_tw.sat_twist _ ha hz

theorem tw_sph {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (h : ArtinGalois.Aut.Sph φ) : ArtinGalois.Aut.Sph (tw hk φ) := by
  filter_upwards [h, sat_tw hk φ] with w ⟨a, ha⟩ hw
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif w
  exact ⟨_, hw ϖ hϖ a ha⟩

theorem isOpen_setOf_cw_det_eq_one (w : RamanujanSelberg.Pl K) (n : ℕ) :
    IsOpen {g : (LocalCorrespondence.lf w).G n | cw hk w (Matrix.GeneralLinearGroup.det g) = 1} :=
  (ArtinGaloisProofs.ZetaGammaFactorProduct.ker_open _ (continuous_localCharacter₂ hk w)).preimage ArtinGaloisProofs.F8B_tw.det_cont

theorem tw_loc {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) {w : RamanujanSelberg.Pl K} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n}
    (h : ArtinGalois.Aut.Loc w φ σ) :
    ArtinGalois.Aut.Loc w (tw hk φ) (ArtinGaloisProofs.F8B_tw.twIrr σ (cw hk w) (isOpen_setOf_cw_det_eq_one hk w n)) := by
  obtain ⟨hs, T, hT, heq, him⟩ := h
  let m : (RamanujanSelberg.G K n → ℂ) →ₗ[ℂ] (RamanujanSelberg.G K n → ℂ) :=
    { toFun := tw hk
      map_add' := fun a b => funext fun g => add_mul _ _ _
      map_smul' := fun c a => funext fun g => mul_assoc _ _ _ }
  have h0 : ∀ d, ArtinGaloisProofs.e_tw.chr (isCuspForm_formOfCharacter hk) d ≠ 0 := fun d e => by
    simpa [e] using ArtinGaloisProofs.e_tw.chr_norm (isCuspForm_formOfCharacter hk) d
  have minj : ∀ f, m f = 0 → f = 0 := fun f e => funext fun g =>
    (mul_eq_zero.1 (congrFun e g)).resolve_right (h0 _)
  refine ⟨tw_sph hk hs, m ∘ₗ T, fun e => hT (LinearMap.ext fun y => minj _ (LinearMap.congr_fun e y)), fun g y x => ?_,
    fun y hy => ?_⟩
  · show tw hk (T ((cw hk w (Matrix.GeneralLinearGroup.det g) : ℂ) • σ.π g y)) x = tw hk (T y) (x * RamanujanSelberg.finitePlaceEmbedding w g)
    simp only [tw, ArtinGaloisProofs.e_tw.twist, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [heq, map_mul, map_mul (ArtinGaloisProofs.e_tw.chr (isCuspForm_formOfCharacter hk)), ArtinGaloisProofs.e_tw.det_jFin, chr_val hk _, chr_val hk _, coe_localCharacter_apply]
    show (χ (uF w _) : ℂ) * _ * _ = _ * ((χ _ : ℂ) * (χ (uF w _) : ℂ))
    ring
  · have hy' : T y ≠ 0 := fun e => hy (show m (T y) = 0 by rw [e, map_zero])
    obtain ⟨hc', hsat⟩ := him y hy'
    refine ⟨tw_cusp hk hc', ?_⟩
    filter_upwards [hsat, hs, sat_tw hk φ, sat_tw hk (T y)] with u hu ⟨b, hb⟩ h1 h2 a ha
    obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif u
    rw [ArtinGaloisProofs.e_tw.sat_unique (tw_cusp hk hc).ne ha (h1 ϖ hϖ b hb)]
    exact h2 ϖ hϖ b (hu b hb)

end ArtinGaloisProofs.CuspFormCharacterTwist
