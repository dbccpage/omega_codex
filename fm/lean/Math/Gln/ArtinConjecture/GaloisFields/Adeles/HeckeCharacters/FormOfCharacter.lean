import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.CharacterOfGL1Form
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCharacterOfForm

theorem nss {w : ℂ} (h : ∀ j : ℕ, ‖w ^ j - 1‖ < 1 / 2) : w = 1 := by
  have k : ∀ i : ℕ, (3 / 2 : ℝ) ^ i * ‖w - 1‖ ≤ ‖w ^ 2 ^ i - 1‖ := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : w ^ 2 ^ (i + 1) - 1 = (2 + (w ^ 2 ^ i - 1)) * (w ^ 2 ^ i - 1) := by ring
      have := norm_sub_norm_le (2 : ℂ) (-(w ^ 2 ^ i - 1))
      rw [sub_neg_eq_add, norm_neg, Complex.norm_ofNat] at this
      rw [e, norm_mul, pow_succ]
      have := h (2 ^ i)
      nlinarith [norm_nonneg (w ^ 2 ^ i - 1)]
  by_contra hne
  have p : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1 / 2 / ‖w - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ p] at hi
  linarith [k i, h (2 ^ i)]

theorem sub_unit {A : Type} [CommRing A] (O : Subring A) (u : Aˣ) (h : (u : A) ∈ O) (h' : ((u⁻¹ : Aˣ) : A) ∈ O) :
    ∃ y : Oˣ, Units.map (O.subtype : O →* A) y = u :=
  ⟨⟨⟨_, h⟩, ⟨_, h'⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, Units.ext rfl⟩

variable {F : Type} [Field F] [NumberField F]

abbrev R (F : Type) [Field F] [NumberField F] : Type := ∀ v : RamanujanSelberg.Pl F, v.adicCompletionIntegers F

def inR : R F →* RamanujanSelberg.Ad F where
  toFun x := (1, RestrictedProduct.structureMap (fun v : RamanujanSelberg.Pl F => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) cofinite x)
  map_one' := rfl
  map_mul' _ _ := Prod.ext (one_mul _).symm rfl

theorem inR_cont : Continuous (inR : R F →* RamanujanSelberg.Ad F) :=
  continuous_const.prodMk RestrictedProduct.isEmbedding_structureMap.continuous

def one_at (v : RamanujanSelberg.Pl F) : (v.adicCompletionIntegers F)ˣ →* (R F)ˣ :=
  Units.map (MonoidHom.mulSingle (fun w : RamanujanSelberg.Pl F => w.adicCompletionIntegers F) v)

theorem one_at_eq (v : RamanujanSelberg.Pl F) (k : (v.adicCompletionIntegers F)ˣ) :
    Units.map inR (one_at v k) = uF v (Units.map ((v.adicCompletionIntegers F).subtype : _ →* _) k) := by
  refine Units.ext (Prod.ext ?_ (RestrictedProduct.ext _ _ fun w => ?_))
  · rw [uF, RamanujanSelberg.finitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]
    exact (add_zero _).symm
  · rw [uF, RamanujanSelberg.finitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]
    show ((Pi.mulSingle v (k : v.adicCompletionIntegers F) : R F) w : w.adicCompletion F) =
      1 + RestrictedProduct.single (fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) v _ w
    by_cases h : w = v
    · subst h
      rw [Pi.mulSingle_eq_same, RestrictedProduct.single_eq_same]
      simp
    · rw [Pi.mulSingle_eq_of_ne h, RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm h), add_zero]
      rfl

theorem pi_small {N : Set (R F)} (hN : N ∈ 𝓝 1) :
    ∀ᶠ v in cofinite, ∀ k : v.adicCompletionIntegers F, (Pi.mulSingle v k : R F) ∈ N := by
  rw [nhds_pi, Filter.mem_pi] at hN
  obtain ⟨I, hI, t, ht, hs⟩ := hN
  filter_upwards [hI.eventually_cofinite_notMem] with v hv k
  refine hs fun i hi => ?_
  rw [Pi.mulSingle_eq_of_ne (by rintro rfl; exact hv hi)]
  exact mem_of_mem_nhds (ht i)

theorem units_small {N : Set (R F)ˣ} (hN : N ∈ 𝓝 1) :
    ∀ᶠ v in cofinite, ∀ k, one_at v k ∈ N := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap, mem_comap] at hN
  obtain ⟨t, ht, hs⟩ := hN
  rw [map_one, Prod.one_eq_mk, nhds_prod_eq, mem_prod_iff] at ht
  obtain ⟨A, hA, B, hB, hAB⟩ := ht
  have hB' : MulOpposite.op ⁻¹' B ∈ 𝓝 (1 : R F) := MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hB
  filter_upwards [pi_small hA, pi_small hB'] with v a b k
  exact hs (hAB ⟨a k.val, b k⁻¹.val⟩)

variable {χ : (RamanujanSelberg.Ad F)ˣ →* Circle}

theorem ae_triv (hχ : Continuous χ) : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ k : (v.adicCompletionIntegers F)ˣ,
    (χ (uF v (Units.map ((v.adicCompletionIntegers F).subtype : _ →* _) k)) : ℂ) = 1 := by
  have hc : Continuous fun x : (R F)ˣ => (χ (Units.map inR x) : ℂ) :=
    continuous_subtype_val.comp (hχ.comp (Continuous.units_map _ inR_cont))
  have hN : (fun x : (R F)ˣ => (χ (Units.map inR x) : ℂ)) ⁻¹' Metric.ball 1 (1 / 2) ∈ 𝓝 1 :=
    hc.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (1 : ℂ) (by norm_num))
  filter_upwards [units_small hN] with v hv k
  refine nss fun j => ?_
  have := hv (k ^ j)
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, map_pow, map_pow, map_pow] at this
  rw [← one_at_eq]
  simpa using this

def toG (χ : (RamanujanSelberg.Ad F)ˣ →* Circle) (g : RamanujanSelberg.G F 1) : ℂ := (χ (GeneralLinearGroup.det g) : ℂ)

theorem formOfCharacter_mul (g h : RamanujanSelberg.G F 1) : toG χ (g * h) = toG χ g * toG χ h := by simp [toG]

theorem isCuspForm_formOfCharacter (h : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ) : RamanujanSelberg.IsCuspForm (toG χ) where
  cont := continuous_subtype_val.comp (h.1.comp
    (Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val, Continuous.matrix_det Units.continuous_coe_inv⟩))
  inv γ g := by
    rw [formOfCharacter_mul, gl1 γ, map_diagonalUnit, toG, det_diagonalUnit_fin_one]
    have := h.2 (GeneralLinearGroup.det γ)
    erw [this]
    simp
  cen z := ⟨χ z, fun g => by rw [formOfCharacter_mul, toG, det_diagonalUnit_fin_one]⟩
  bdd := ⟨1, fun g => (Circle.norm_coe _).le⟩
  cusp i _ h1 := by omega
  ne := fun e => by simpa [toG] using congrFun e 1

theorem spherical_formOfCharacter (h : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ) : ArtinGalois.Aut.Sph (toG χ) := by
  filter_upwards [ae_triv h.1] with v hv
  have hK : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, toG χ (g * RamanujanSelberg.finitePlaceEmbedding v k) = toG χ g := by
    rintro _ ⟨k, rfl⟩ g
    rw [gl1 k, map_diagonalUnit, formOfCharacter_mul]
    conv_lhs => arg 2; rw [toG, ← uF]; erw [hv]
    rw [mul_one]
  by_cases hex : ∃ ϖ, RamanujanSelberg.Unif v ϖ
  · obtain ⟨ϖ₀, h₀⟩ := hex
    refine ⟨{(χ (uF v ϖ₀) : ℂ)}, rfl, hK, fun ϖ hϖ i hi g => ?_⟩
    interval_cases i
    · rw [hecke_cen v _ (fun k => by rw [diagonalUnit_zero]; simp) _ hK, diagonalUnit_zero]
      simp [Multiset.esymm, Multiset.powersetCard_zero_left]
    · rw [hecke_cen v _ (scalarMatrix_mul_comm₆ _) _ hK, formOfCharacter_mul]
      have e : (χ (uF v ϖ) : ℂ) = χ (uF v ϖ₀) := by
        have hu : Valued.v ((ϖ₀⁻¹ * ϖ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
          rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, h₀, hϖ]
          exact inv_mul_cancel₀ (by simp)
        have hu' : Valued.v ((ϖ₀⁻¹ * ϖ)⁻¹ : (v.adicCompletion F)ˣ).val = 1 := by
          rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
        obtain ⟨y, e1⟩ := sub_unit (v.adicCompletionIntegers F).toSubring (ϖ₀⁻¹ * ϖ)
          ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hu.le)
          ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hu'.le)
        have e2 : uF v ϖ = uF v ϖ₀ * uF v (ϖ₀⁻¹ * ϖ) := by
          rw [uF, uF, uF, ← map_mul, ← map_mul, ← diagonalUnit_mul₄, mul_inv_cancel_left]
        rw [e2, map_mul, Circle.coe_mul, ← e1]
        exact (congrArg (fun z : ℂ => (χ (uF v ϖ₀) : ℂ) * z) (hv y)).trans (mul_one _)
      have e' : toG χ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 ϖ)) = (χ (uF v ϖ₀) : ℂ) := e
      rw [e']
      simp [Multiset.esymm, Multiset.powersetCard_one, mul_comm]
  · exact ⟨{1}, rfl, hK, fun ϖ hϖ => absurd ⟨ϖ, hϖ⟩ hex⟩

theorem form_char {φ : RamanujanSelberg.G F 1 → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) :
    ∃ χ, ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ ∧ ∀ g, φ g = φ 1 * (χ (GeneralLinearGroup.det g) : ℂ) := by
  obtain ⟨c, hc, hn, hr, hg⟩ := char_of_form hφ
  let χ : (RamanujanSelberg.Ad F)ˣ →* Circle :=
    { toFun := fun z => ⟨c z, mem_sphere_zero_iff_norm.2 (hn z)⟩
      map_one' := Circle.ext (map_one c)
      map_mul' := fun x y => Circle.ext (map_mul c x y) }
  exact ⟨χ, ⟨hc.subtype_mk _, fun y => Circle.ext (hr y)⟩, hg⟩

end ArtinGaloisProofs.HeckeCharacterOfForm

theorem ArtinGalois.LocalGlobalCompatibilityInputs.hkForm_holds : ArtinGalois.LocalGlobalCompatibilityInputs.HeckeCharacterRankOneForm := by
  intro F _ _
  exact ⟨fun χ h => ⟨ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter h, ArtinGaloisProofs.HeckeCharacterOfForm.spherical_formOfCharacter h⟩, fun φ h => ArtinGaloisProofs.HeckeCharacterOfForm.form_char h⟩
