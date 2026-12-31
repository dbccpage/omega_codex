import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiIntegral.Units
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.EmbeddingDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem det_jFin (v : Pl k) (κ : GL (Fin n) (v.adicCompletion k)) :
    GeneralLinearGroup.det (finitePlaceEmbedding v κ : G k n) = GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 (GeneralLinearGroup.det κ)) : G k 1) := by
  apply Units.ext
  simp only [GeneralLinearGroup.val_det_apply, finitePlaceEmbedding]
  rw [GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb, GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb]
  congr 3
  have := congrArg Units.val (GeneralLinearForms.Proofs₂.TwistCentralCharacter.det_dia_one₃ (GeneralLinearGroup.det κ))
  simpa only [GeneralLinearGroup.val_det_apply] using this.symm

theorem character_det_finiteEmbedding_integralGL (hb : AdeleComponentProperties k) (h1 : AdelicGLComponentProperties k 1) {χ : (Ad k)ˣ →* ℂ} {v : Pl k} {e : ℂ} (h : IsUnramifiedWithValueAt χ v e)
    {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) : χ (GeneralLinearGroup.det (finitePlaceEmbedding v κ : G k n)) = 1 := by
  rw [det_jFin]
  have hk := (h1.ko v _).1 (GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.dia_det_mem_KO v 1 1 κ hκ) 0 0
  set z := GeneralLinearGroup.det κ with hz
  have e1 : (blockScalarDiagonal 1 z : GL (Fin 1) (v.adicCompletion k)).val 0 0 = z.val := by simp [blockScalarDiagonal]
  have e2 : (blockScalarDiagonal 1 z : GL (Fin 1) (v.adicCompletion k)).inv 0 0 = (z⁻¹).val := by simp [blockScalarDiagonal]
  rw [e1, e2] at hk
  have h3 : ‖z.val‖ * ‖(z⁻¹).val‖ = 1 := by rw [← norm_mul, z.mul_inv, norm_one]
  have h4 : ‖z.val‖ = 1 := le_antisymm hk.1 (by nlinarith [norm_nonneg z.val, norm_nonneg (z⁻¹).val])
  have := h z 0 (((hb.nrm v z.val).2.1 0).2 (by simpa using h4))
  simpa using this

theorem cont_det : Continuous (GeneralLinearGroup.det : G k n → (Ad k)ˣ) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val, Continuous.matrix_det Units.continuous_coe_inv⟩

theorem lev_char (hb : AdeleComponentProperties k) (h1 : AdelicGLComponentProperties k 1) (hc : AdelicGLComponentProperties k n) {χ : (Ad k)ˣ →* ℂ} (hχ : Continuous χ) (S : Set (Pl k))
    (h : ∀ v ∈ S, ∃ e, IsUnramifiedWithValueAt χ v e) : Lev S 1 (fun g : G k n => χ (GeneralLinearGroup.det g)) := by
  refine hc.lev S 1 _ (hχ.comp cont_det) fun v hv y g hy => ?_
  obtain ⟨e, he⟩ := h v hv
  have hy1 : glInfiniteComponent y = 1 := by
    apply Units.ext
    have := norm_le_zero_iff.1 hy.1
    exact sub_eq_zero.1 this
  have : y = finitePlaceEmbedding v (gv v y) := by
    refine hc.ext _ _ (by rw [hy1, (hc.jF v _).1]) fun w => ?_
    by_cases hw : w = v
    · subst hw; rw [(hc.jF w _).2.1]
    · rw [(hc.jF v _).2.2 w hw]; exact hy.2.1 w hw
  show χ (GeneralLinearGroup.det (g * y)) = χ (GeneralLinearGroup.det g)
  rw [map_mul, map_mul, this, character_det_finiteEmbedding_integralGL hb h1 he (hy.2.2 v).1, mul_one]

theorem isChar_mul {χ χ' : (Ad k)ˣ →* ℂ} (h : IsChar χ) (h' : IsChar χ') : IsChar (χ * χ') :=
  ⟨h.cont.mul h'.cont, fun z => by simp [h.abs, h'.abs], fun x => by rw [MonoidHom.mul_apply, h.triv, h'.triv, mul_one]⟩

theorem ChAt_mul_of_ChAt {χ χ' : (Ad k)ˣ →* ℂ} {v : Pl k} {e e' : ℂ} (h : IsUnramifiedWithValueAt χ v e) (h' : IsUnramifiedWithValueAt χ' v e') : IsUnramifiedWithValueAt (χ * χ') v (e * e') :=
  fun t j ht => by rw [MonoidHom.mul_apply, h t j ht, h' t j ht, mul_zpow]

theorem close (hb : AdeleComponentProperties k) (h1 : AdelicGLComponentProperties k 1) (hc : AdelicGLComponentProperties k n) {χ : (Ad k)ˣ →* ℂ} (hχ : Continuous χ) (S₁ : Finset (Pl k))
    (h : ∀ v ∉ S₁, ∃ e, IsUnramifiedWithValueAt χ v e) : ∃ ε M₂, 0 < ε ∧ IsModulus₂ S₁ M₂ ∧ ∀ (S : Set (Pl k)) (M : (Ad k)ˣ) (σ : G k n),
      (∀ v, ‖pv v M.val‖ ≤ ‖pv v M₂.val‖) → Near S ε M σ → ‖χ (GeneralLinearGroup.det σ) - 1‖ ≤ 1 / 4 := by
  have hU : {g : G k n | ‖χ (GeneralLinearGroup.det g) - 1‖ < 1 / 4} ∈ 𝓝 (1 : G k n) := by
    refine (isOpen_lt (((hχ.comp cont_det).sub continuous_const).norm) continuous_const).mem_nhds ?_
    simp
  obtain ⟨ε, M₂, hε, hM, hn⟩ := hc.nhd _ hU S₁
  refine ⟨ε, M₂, hε, hM, fun S M σ hle hσ => ?_⟩
  obtain ⟨σ₁, hi, hf⟩ := hc.ex (glInfiniteComponent σ) (fun v => if v ∈ S₁ then gv v σ else 1) (by
    filter_upwards [hc.ae σ] with v hv
    split_ifs
    · exact hv
    · exact one_mem _)
  have n1 : Near S₁ ε M₂ σ₁ := by
    refine ⟨by rw [hi]; exact hσ.1, fun v hv => by rw [hf, if_neg (by simpa using hv)], fun v => ?_⟩
    rw [hf]
    split_ifs
    · exact ⟨(hσ.2.2 v).1, fun a b => ((hσ.2.2 v).2 a b).trans (hle v)⟩
    · exact ⟨one_mem _, fun a b => by simp⟩
  have n2 : Near ((S₁ : Set (Pl k))ᶜ) 0 1 (σ₁⁻¹ * σ) := by
    refine ⟨by rw [map_mul, map_inv, hi, inv_mul_cancel]; simp, fun v hv => ?_, fun v => ?_⟩
    · have hv' : v ∈ S₁ := by simpa using hv
      rw [map_mul, map_inv, hf, if_pos hv', inv_mul_cancel]
    · rw [map_mul, map_inv, hf]
      split_ifs
      · rw [inv_mul_cancel]; exact ⟨one_mem _, fun a b => by simp⟩
      · rw [inv_one, one_mul]
        refine ⟨(hσ.2.2 v).1, fun a b => ?_⟩
        have h2 := ((hc.ko v _).1 (hσ.2.2 v).1 a b).1
        rw [Matrix.sub_apply, sub_eq_add_neg, Units.val_one, map_one, norm_one]
        refine (((hb.nrm v _).2.2 _).2).trans (max_le h2 ?_)
        rw [norm_neg, Matrix.one_apply]
        split_ifs <;> simp
  have := lev_char hb h1 hc hχ ((S₁ : Set (Pl k))ᶜ) (fun v hv => h v (by simpa using hv)) _ σ₁ n2
  simp only [mul_inv_cancel_left] at this
  rw [this]
  exact (hn σ₁ n1).le

end GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation
