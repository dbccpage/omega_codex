import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.WhittakerNonvanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SelfDualReal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerUniquenessConsequence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

variable {n : ℕ}

theorem ddR : dd ℝ = 1 := Module.finrank_self ℝ

theorem mdR (t : ℝ) : md t = |t| := by simp [md, ddR]

theorem chi1_eq_character_of_params_eq (c : ℕ × ℂ) (x : CharacterEntry) (h1 : (c.1 : ℤ) = x.1) (h2 : c.2 = x.2) (t : ℝˣ) : GodementJacquet.realQuasiCharacter₂ c t = ch x t := by
  have ht : |t.val| ≠ 0 := abs_ne_zero.2 t.ne_zero
  have hs : ((SignType.sign t.val : ℝ) : ℂ) = cc t.val / ‖t.val‖ := by
    have : (SignType.sign t.val : ℝ) = t.val / |t.val| := by rw [eq_div_iff ht]; exact sign_mul_abs _
    rw [this]; simp [cc]
  unfold GodementJacquet.realQuasiCharacter₂ ArchimedeanWhittaker.ch
  rw [← h1, ← h2, zpow_natCast, hs, mdR]

theorem mpEq (t : ℝˣ) (s : ℝ) : ((‖(t : ℝ)‖ ^ s : ℝ) : ℂ) = mp t.val (s : ℂ) := by
  have ht : 0 < ‖(t : ℝ)‖ := norm_pos_iff.2 t.ne_zero
  unfold mp
  rw [mdR, Real.rpow_def_of_pos ht, Real.norm_eq_abs, mul_comm]
  push_cast; rfl

theorem whittaker_vector_eq (L : List CharacterEntry) (c : ℕ → ℕ × ℂ) (h : ∀ i < n, ((c i).1 : ℤ) = (L.getD i 0).1 ∧ (c i).2 = (L.getD i 0).2) :
    GodementJacquet.SmoothRealPrincipalSeries n c = NormalisedPrincipalSeries L := by
  ext f
  have key : ∀ t : Fin n → ℝˣ, (∏ i : Fin n, GodementJacquet.realQuasiCharacter₂ (c i) (t i) * ((‖(t i : ℝ)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ))
      = ∏ i : Fin n, ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val) := fun t =>
    Finset.prod_congr rfl fun i _ => by
      rw [chi1_eq_character_of_params_eq _ _ (h i i.2).1 (h i i.2).2, mpEq]; push_cast; rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun y t g hy => by rw [h1 y t g hy, key]⟩
  · rintro ⟨h2, h1⟩
    exact ⟨fun y t g hy => by rw [h1 y t g hy, key], h2⟩

theorem lieDeriv_zero_matrix (φ : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) : lie (MonoidHom.id _) (0 : Matrix (Fin n) (Fin n) ℝ) φ g = 0 := by
  unfold lie
  simp only [smul_zero]
  simp

theorem dEq (a b : Fin n) (φ : GL (Fin n) ℝ → ℂ) : elementaryLieDerivative (MonoidHom.id _) a b φ = fld (a, b, false) φ := by
  funext g
  unfold elementaryLieDerivative fld
  have : (RCLike.I : ℝ) = 0 := RCLike.I_to_real
  rw [this, Matrix.single_zero, lieDeriv_zero_matrix]
  simp

theorem wdEq (w : List (Fin n × Fin n)) (f : GL (Fin n) ℝ → ℂ) :
    w.foldr (fun p h => elementaryLieDerivative (MonoidHom.id _) p.1 p.2 h) f = wordDerivative (w.map fun p => (p.1, p.2, false)) f := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [List.foldr_cons, List.map_cons, wordDerivative] at ih ⊢
    rw [ih, dEq]

theorem unitary_of_transposeInv_eq {x : GL (Fin n) ℝ} (h : transposeInverse₃ x = x) : IsUnitaryGL x := by
  have h1 : x.invᵀ = x.val := congrArg Units.val h
  have h2 : x.valᵀ = x.inv := by rw [← h1, transpose_transpose]
  unfold IsUnitaryGL
  rw [conjTranspose_eq_transpose_of_trivial, h2]; exact x.val_inv

theorem ctk {V : Set (GL (Fin n) ℝ → ℂ)} {l : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] ℂ} (h : IsBoundedByDerivativesOnOrthogonal V l) : Ctk V l := by
  obtain ⟨N, C, hC⟩ := h
  refine ⟨N, C, fun f hf B hB => hC f hf B fun w hw x hx => ?_⟩
  rw [wdEq]
  exact hB _ (by simpa using hw) x (unitary_of_transposeInv_eq hx)

theorem main : ArchimedeanWhittaker.WhittakerFunctionalUniqueness₄ → WhittakerFunctionalComparison := by
  intro hu n L c l _ hc hl ht
  have hV := whittaker_vector_eq L c hc
  refine ⟨hV, ?_⟩
  rw [hV] at hl ht
  obtain ⟨a, ha⟩ := hu ℝ volume n 1 GeneralLinearForms.Proofs₂.SelfDualMeasureReal.sdR one_ne_zero L l (ctk hl) fun f hf y hy => by
    rw [ht f hf y hy]; simp [ek, ddR]
  exact ⟨a, fun f hf g => ha _ (GeneralLinearForms.Proofs₂.ZetaWhittakerNonvanishing.mul_right_mem_inducedSpace hf g)⟩

end GeneralLinearForms.Proofs₂.WhittakerUniquenessConsequence
