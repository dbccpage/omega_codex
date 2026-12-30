import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.AnnihilatingPolynomial

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Matrix.Norms.Operator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.Proofs₂.TorusLaurentExpansion

namespace GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem Kl_inv (hb : St_bas) (hc : St_cmp) (v : Pl k) {t : v.adicCompletion k} {κ : GL (Fin n) (v.adicCompletion k)} (h : κ ∈ PrincipalCongruenceSubgroup₉ v n t) : κ⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t := by
  refine ⟨inv_mem h.1, fun a b => ?_⟩
  have e : (κ⁻¹).val - 1 = (κ⁻¹).val * (-(κ.val - 1)) := by
    rw [mul_neg, mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
  rw [e]
  have := norm_mul_entry_le₃ (hb k) v (κ⁻¹).val (-(κ.val - 1)) zero_le_one (norm_nonneg t) (fun a b => (((hc k n).ko v κ).1 h.1 a b).2)
    (fun a b => by rw [Matrix.neg_apply, norm_neg]; exact h.2 a b) a b
  simpa using this

theorem Kl_conj (hb : St_bas) (hc : St_cmp) (v : Pl k) {t t' : v.adicCompletion k} {κ : GL (Fin n) (v.adicCompletion k)} (h : κ ∈ PrincipalCongruenceSubgroup₉ v n t')
    (g : GL (Fin n) (v.adicCompletion k)) {B : ℝ} (hB : 0 ≤ B) (h1 : ∀ a b, ‖g.val a b‖ ≤ B) (h2 : ∀ a b, ‖g.inv a b‖ ≤ B) (hBt : B * ‖t'‖ * B ≤ ‖t‖) (ht : ‖t‖ ≤ 1) :
    g⁻¹ * κ * g ∈ PrincipalCongruenceSubgroup₉ v n t := by
  have key : ∀ z ∈ PrincipalCongruenceSubgroup₉ v n t', ∀ a b, ‖((g⁻¹ * z * g).val - 1) a b‖ ≤ ‖t‖ := by
    intro z hz a b
    have e : (g⁻¹ * z * g).val - 1 = (g⁻¹).val * (z.val - 1) * g.val := by
      rw [mul_sub, sub_mul, mul_one, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [e]
    exact (norm_mul_entry_le₃ (hb k) v _ _ (mul_nonneg hB (norm_nonneg t')) hB (norm_mul_entry_le₃ (hb k) v _ _ hB (norm_nonneg t') h2 hz.2) h1 a b).trans hBt
  have e : (g⁻¹ * κ * g).inv = (g⁻¹ * κ⁻¹ * g).val := by
    have : (g⁻¹ * κ * g)⁻¹ = g⁻¹ * κ⁻¹ * g := by group
    rw [← this]; rfl
  refine ⟨((hc k n).ko v _).2 fun a b => ⟨le1 hb v _ (fun a b => (key κ h a b).trans ht) a b, ?_⟩, key κ h⟩
  rw [e]
  exact le1 hb v _ (fun a b => (key _ (Kl_inv hb hc v h) a b).trans ht) a b

theorem lev_tr (hb : St_bas) (hc : St_cmp) (v : Pl k) {Γ : Type} [Group Γ] (j : GL (Fin n) (v.adicCompletion k) →* Γ) {t t' : v.adicCompletion k} {ψ : Γ → ℂ} (h : HasLevelAlong v j t ψ)
    (g : GL (Fin n) (v.adicCompletion k)) {B : ℝ} (hB : 0 ≤ B) (h1 : ∀ a b, ‖g.val a b‖ ≤ B) (h2 : ∀ a b, ‖g.inv a b‖ ≤ B) (hBt : B * ‖t'‖ * B ≤ ‖t‖) (ht : ‖t‖ ≤ 1) :
    HasLevelAlong v j t' (RightTranslationMap₂ (j g) ψ) := by
  intro κ hκ x
  have := h _ (Kl_conj hb hc v hκ g hB h1 h2 hBt ht) (x * j g)
  simp only [rightTranslationMap_apply₂]
  rw [← this, map_mul, map_mul, map_inv]; congr 1; group

theorem exists_idele_component_eq (hc : St_cmp) (hm : St_mat) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) : ∃ Z : (Ad k)ˣ, pv v Z.val = ϖ.val := by
  refine ⟨GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ) : G k 1), ?_⟩
  have h1 : GeneralLinearGroup.det (gv v (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ) : G k 1)) = Units.map (pv v : Ad k →* v.adicCompletion k) (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ) : G k 1)) :=
    GeneralLinearGroup.map_det (pv v) _
  rw [((hc k 1).jF v _).2.1, det_partialScalar₃ hm le_rfl, pow_one] at h1
  exact (congrArg Units.val h1).symm

theorem on_mul {S : Finset (Pl k)} {y z : G k n} (hy : IsTrivialOffPlaces S y) (hz : IsTrivialOffPlaces S z) : IsTrivialOffPlaces S (y * z) :=
  ⟨by rw [map_mul, hy.1, hz.1, one_mul], fun w hw => by rw [map_mul, hy.2 w hw, hz.2 w hw, one_mul]⟩

theorem rightTranslation_mem_span_translates {S : Finset (Pl k)} {φ ψ : G k n → ℂ} (hψ : ψ ∈ spn S φ) {z : G k n} (hz : IsTrivialOffPlaces S z) : RightTranslationMap₂ z ψ ∈ spn S φ := by
  have h : (spn S φ).map (RightTranslationMap₂ z) ≤ spn S φ := by
    rw [spn, Submodule.map_span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.subset_span ⟨z * y, on_mul hz hy, by funext g; simp [mul_assoc]⟩
  exact h (Submodule.mem_map_of_mem hψ)

theorem localEmbedding_supported_singleton (hc : St_cmp) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : IsTrivialOffPlaces ({v} : Finset (Pl k)) (finitePlaceEmbedding v x) :=
  ⟨((hc k n).jF v x).1, fun w hw => ((hc k n).jF v x).2.2 w (by simpa using hw)⟩

theorem eq_localEmbedding_of_near (hc : St_cmp) (v : Pl k) {M : (Ad k)ˣ} {y : G k n} (h : Near (({v} : Finset (Pl k)) : Set (Pl k)) 0 M y) :
    y = finitePlaceEmbedding v (gv v y) ∧ gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) := by
  refine ⟨(hc k n).ext _ _ ?_ fun w => ?_, (h.2.2 v).1, (h.2.2 v).2⟩
  · rw [((hc k n).jF v _).1]
    exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))
  · by_cases hw : w = v
    · subst hw; rw [((hc k n).jF w _).2.1]
    · rw [((hc k n).jF v _).2.2 w hw]; exact h.2.1 w (by simpa using hw)

theorem mem_span_and_level_of_mem_span {S : Finset (Pl k)} {M : (Ad k)ˣ} {φ ψ : G k n → ℂ} (h : ψ ∈ Submodule.span ℂ {ψ | ψ ∈ spn S φ ∧ Lev S M ψ}) : ψ ∈ spn S φ ∧ Lev S M ψ := by
  refine Submodule.span_induction (p := fun ψ _ => ψ ∈ spn S φ ∧ Lev S M ψ) (fun x hx => hx) ⟨Submodule.zero_mem _, fun _ _ _ => rfl⟩ ?_ ?_ h
  · intro a b _ _ ha hb
    exact ⟨Submodule.add_mem _ ha.1 hb.1, fun y g hy => by simp only [Pi.add_apply, ha.2 y g hy, hb.2 y g hy]⟩
  · intro r a _ ha
    exact ⟨Submodule.smul_mem _ _ ha.1, fun y g hy => by simp only [Pi.smul_apply, ha.2 y g hy]⟩

end GeneralLinearForms.Proofs₂.GammaRecurrenceRelation
