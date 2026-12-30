import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EisensteinSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Characters.TrivialOnPositiveReals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.PlaceSplitting
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.LocalEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterTwist₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.CuspFormsOnGL1 GeneralLinearForms.Proofs₂.FactorizationKernelMean

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {n : ℕ}

theorem req {A : Type} [Semiring A] (e e' : A ≃+* ℝ) : e = e' := by
  ext x
  have h : ((e'.symm.trans e : ℝ ≃+* ℝ) : ℝ →+* ℝ) = RingHom.id ℝ := Subsingleton.elim _ _
  have := RingHom.congr_fun h (e' x)
  rw [RingEquiv.coe_toRingHom, RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingHom.id_apply] at this
  exact this

theorem gr_jInf (glR : RealPlaceAdelicEmbedding) (σ₀ σ : k →+* ℂ) (e : (InfinitePlace.mk σ₀).Completion ≃+* ℝ)
    (x : GL (Fin n) ℝ) : gr σ (infinitePlaceEmbedding (InfinitePlace.mk σ₀) e x : G k n) = if σ = σ₀ then x else 1 := by
  obtain ⟨e₀, ι, h1, h2⟩ := glR k σ₀
  rw [req e e₀, ← (h1 n).1]
  split_ifs with hs
  · subst hs
    exact (h2.pr.2 n x).1
  · exact (h1 n).2 σ hs x

theorem gv_jInf_eq_one (glR : RealPlaceAdelicEmbedding) (σ₀ : k →+* ℂ) (e : (InfinitePlace.mk σ₀).Completion ≃+* ℝ)
    (x : GL (Fin n) ℝ) (v : Pl k) : gv v (infinitePlaceEmbedding (InfinitePlace.mk σ₀) e x : G k n) = 1 := by
  obtain ⟨e₀, ι, h1, h2⟩ := glR k σ₀
  rw [req e e₀, ← (h1 n).1]
  exact (h2.pr.2 n x).2.1 v (by simp)

theorem placeEmbed_eq_jInf (hc : St_cmp) (glR : RealPlaceAdelicEmbedding) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (hA : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) (τ : k →+* ℂ)
    (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) : (jA A τ : GL (Fin n) ℝ →* G k n) = infinitePlaceEmbedding _ e := by
  refine MonoidHom.ext fun x => (hc k n).ext _ _ (ext_realComponent A fun i => ?_) fun v => ?_
  · show gA A i (jA A τ x : G k n) = gA A i (infinitePlaceEmbedding _ e x : G k n)
    rw [placeComponent_placeEmbed hc, hA, gr_jInf glR]
  · rw [localComponent_placeEmbed hc, gv_jInf_eq_one glR]

theorem character_at_infinity_eq (X : ℝˣ) : ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) X = if 0 < X.val then 1 else -1 := by
  have hX : X.val ≠ 0 := X.ne_zero
  unfold ArchimedeanWhittaker.ch cc
  simp only [zpow_one, zero_mul, Complex.exp_zero, mul_one, RCLike.re_to_real, RCLike.im_to_real, Complex.ofReal_zero, add_zero, Real.norm_eq_abs]
  split_ifs with h
  · rw [abs_of_pos h, div_self (by exact_mod_cast hX)]
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hX), Complex.ofReal_neg, div_neg, div_self (by exact_mod_cast hX)]

theorem neg1 : (-1 : GL (Fin 1) ℝ) = blockScalarDiagonal 1 (-1 : ℝˣ) := by
  rw [← scalar_det_eq_self_GL1 (-1 : GL (Fin 1) ℝ)]
  congr 1
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply]
  simp

theorem chi_inf (hc : St_cmp) (glR : RealPlaceAdelicEmbedding) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (hA : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ)
    {φ : G k 1 → ℂ} {χ : (Ad k)ˣ →* ℂ} (hχ : ∀ y g, φ (g * y) = χ (GeneralLinearGroup.det y) * φ g) {g₀ : G k 1} (hg₀ : φ g₀ ≠ 0)
    (hInf : ∀ τ, HasInfinitesimalCharacter τ φ {0}) (hodd : ∀ (w : InfinitePlace k) (e : w.Completion ≃+* ℝ) g, φ (g * infinitePlaceEmbedding w e (-1)) = -φ g)
    (τ : k →+* ℂ) (x : GL (Fin n) ℝ) : χ (GeneralLinearGroup.det (jA A τ x : G k n)) = ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) (ArchimedeanWhittaker.dt x) := by
  obtain ⟨e, ι, h1, -⟩ := glR k τ
  have e1 : GeneralLinearGroup.det (jA A τ x : G k n) = GeneralLinearGroup.det (infinitePlaceEmbedding _ e (blockScalarDiagonal 1 (GeneralLinearGroup.det x)) : G k 1) := by
    rw [placeEmbed_eq_jInf hc glR A hA τ e, ← (h1 n).1, ← (h1 1).1]
    refine Units.ext ?_
    rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb, GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb,
      ← GeneralLinearGroup.val_det_apply (blockScalarDiagonal 1 _), det_scalar_eq_self_GL1, GeneralLinearGroup.val_det_apply]
  have hp := fun X hX => pos_one (infinitePlaceEmbedding _ e) ((hInf τ).1 e) (c := fun y => χ (GeneralLinearGroup.det y)) hχ hg₀ X hX
  have hn : χ (GeneralLinearGroup.det (infinitePlaceEmbedding _ e (blockScalarDiagonal 1 (-1 : ℝˣ)) : G k 1)) = -1 := by
    have := hodd _ e g₀
    rw [hχ, neg1] at this
    exact mul_right_cancel₀ hg₀ (by rw [this]; ring)
  rw [e1, character_at_infinity_eq]
  show _ = if 0 < (GeneralLinearGroup.det x).val then _ else _
  generalize GeneralLinearGroup.det x = X
  split_ifs with h
  · exact hp X h
  · have h' : 0 < (-X).val := by
      rw [Units.val_neg]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) X.ne_zero)
    rw [show X = (-1) * (-X) by simp, GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co.blockScalar_mul, map_mul, map_mul, map_mul, hn, hp _ h', mul_one]

end GeneralLinearForms.Proofs₂.CharacterTwist₂
