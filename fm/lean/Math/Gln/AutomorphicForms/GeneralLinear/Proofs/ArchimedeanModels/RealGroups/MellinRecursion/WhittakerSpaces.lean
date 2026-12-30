import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinRecursion.ShiftFormula
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main

open Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformRecursion
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜] {n l : ℕ}

theorem lie_conj (Y : Matrix (Fin n) (Fin n) 𝕜) (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) :
    lie (MonoidHom.id _) Y (fun x => conj (f x)) g = conj (lie (MonoidHom.id _) Y f g) := by
  unfold lie
  exact deriv.star (f := fun t : ℝ => f (g * (MonoidHom.id _) (Matrix.isUnit_exp ((t : 𝕜) • Y)).unit)) (x := 0)

theorem fld_conj (p : WordLetter n) (f : GL (Fin n) 𝕜 → ℂ) : fld p (fun x => conj (f x)) = fun x => conj (fld p f x) := by
  funext g; exact lie_conj _ f g

theorem wdk_comp_conj (w : List (WordLetter n)) (f : GL (Fin n) 𝕜 → ℂ) : wordDerivative w (fun x => conj (f x)) = fun x => conj (wordDerivative w f x) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    show fld p (wordDerivative w _) = fun x => conj (fld p (wordDerivative w f) x)
    rw [ih, fld_conj]

theorem conj_addChar_eq_neg (x : 𝕜) : conj (ek x) = ek (-x) := by
  unfold ek
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I, map_ofNat, map_natCast, map_neg, ofReal_neg]
  ring

theorem smoothAt_id_conj {f : GL (Fin n) 𝕜 → ℂ} (h : SmoothAt (MonoidHom.id _) f) : SmoothAt (MonoidHom.id _) fun x => conj (f x) := by
  intro g
  obtain ⟨Φ, h1, h2⟩ := h g
  exact ⟨fun Y => conj (Φ Y), Complex.conjCLE.contDiff.comp_contDiffOn h1, fun x => congrArg conj (h2 x)⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [MeasurableSpace 𝕜] {μ : Measure 𝕜}
variable {R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop} {ℓ : X →ₗ[ℂ] ℂ} {z : ℂ} {p p' : Multiset ℂ} {kL kR : 𝕜ˣ → ℂ}
  (hS : WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR)
  (hf : ∀ v ∈ 𝒱, SmoothAt (MonoidHom.id _) (TwistedWhittakerCoefficient R ℓ z v) ∧ ∀ p g, fld p (TwistedWhittakerCoefficient R ℓ z v) g = TwistedWhittakerCoefficient R ℓ z (vectorDerivative R p v) g + (if p.1 = p.2.1 ∧ p.2.2 = false then z * dd 𝕜 else 0) * TwistedWhittakerCoefficient R ℓ z v g)
  {σ₀ : ℝ} (hi : ∀ v ∈ 𝒱, ∀ (i : ℤ) (s : ℂ), σ₀ < s.re → IUc μ fun t => TwistedWhittakerCoefficient R ℓ z v (a1 t) * ch (i, s) t)

include hS in
theorem Wv_mul_left_of_Uni {v : X} (hv : v ∈ 𝒱) (y g : GL (Fin (1 + l)) 𝕜) (hy : Uni y) : TwistedWhittakerCoefficient R ℓ z v (y * g) = ek (sup 0 y) * TwistedWhittakerCoefficient R ℓ z v g := by
  have hm : ReductionTheory.MatApi 𝕜 (1 + l) := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main 𝕜 (1 + l)
  have hd : y.val.det = 1 := congrArg Units.val ((hm.z0 y).2.2.2.2.2.2 hy)
  simp only [TwistedWhittakerCoefficient, map_mul, ContinuousLinearMap.mul_apply, Units.val_mul, Matrix.det_mul, hd, one_mul]
  rw [hS.ty _ (hS.tr v hv g) y hy, mul_assoc]

include hS hf in
theorem exists_realField_whittakerFunction_eq {v : X} (hv : v ∈ 𝒱) (a : WordLetter (1 + l)) : ∃ v' ∈ 𝒱, fld a (TwistedWhittakerCoefficient R ℓ z v) = TwistedWhittakerCoefficient R ℓ z v' := by
  refine ⟨(if a.1 = a.2.1 ∧ a.2.2 = false then z * dd 𝕜 else 0) • v + vectorDerivative R a v, 𝒱.add_mem (𝒱.smul_mem _ hv) (hS.fl v hv a), ?_⟩
  funext g
  rw [(hf v hv).2 a g, whittakerFunction_smul_add_apply, add_comm]

include hS hf hi in
theorem gd1 : Gd μ l (1 : 𝕜) σ₀ {G | ∃ v ∈ 𝒱, G = TwistedWhittakerCoefficient R ℓ z v} where
  sm := by rintro _ ⟨v, hv, rfl⟩; exact (hf v hv).1
  fl := by rintro _ ⟨v, hv, rfl⟩ a; exact exists_realField_whittakerFunction_eq hS hf hv a
  zr := ⟨0, 𝒱.zero_mem, by funext g; exact (Wv_zero_vector ℓ z g).symm⟩
  ln := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ a
    exact ⟨a • v + v', 𝒱.add_mem (𝒱.smul_mem _ hv) hv', by funext g; exact (whittakerFunction_smul_add_apply ℓ z a v v' g).symm⟩
  ty := by rintro _ ⟨v, hv, rfl⟩ y g hy; rw [one_mul]; exact Wv_mul_left_of_Uni hS hv y g hy
  ic := by rintro _ ⟨v, hv, rfl⟩ ξ hξ; exact hi v hv ξ.1 ξ.2 hξ

include hS hf hi in
theorem gd2 : Gd μ l (-1 : 𝕜) σ₀ {G | ∃ v ∈ 𝒱, G = fun g => conj (TwistedWhittakerCoefficient R ℓ z v g)} where
  sm := by rintro _ ⟨v, hv, rfl⟩; exact smoothAt_id_conj (hf v hv).1
  fl := by
    rintro _ ⟨v, hv, rfl⟩ a
    obtain ⟨v', hv', e⟩ := exists_realField_whittakerFunction_eq hS hf hv a
    exact ⟨v', hv', by rw [fld_conj, e]⟩
  zr := ⟨0, 𝒱.zero_mem, by funext g; simp [Wv_zero_vector]⟩
  ln := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ a
    exact ⟨conj a • v + v', 𝒱.add_mem (𝒱.smul_mem _ hv) hv', by funext g; simp [whittakerFunction_smul_add_apply]⟩
  ty := by
    rintro _ ⟨v, hv, rfl⟩ y g hy
    simp only
    rw [Wv_mul_left_of_Uni hS hv y g hy, map_mul, conj_addChar_eq_neg, neg_one_mul]
  ic := by
    rintro _ ⟨v, hv, rfl⟩ ξ hξ
    have h := (unitsIntegral_conj μ _).2 (hi v hv (cj ξ).1 (cj ξ).2 (by simpa [cj] using hξ))
    simp only [map_mul, Prod.mk.eta, conj_character_eq, conjParameter_conjParameter₆] at h
    exact h

end GeneralLinearForms.Proofs₂.MellinTransformRecursion
