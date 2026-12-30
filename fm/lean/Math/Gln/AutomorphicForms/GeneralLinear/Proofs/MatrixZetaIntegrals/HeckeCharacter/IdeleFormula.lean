import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.HeckeCharacter.EvenProductFormula
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.Weak

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.AdelicWeakApproximation GeneralLinearForms.Proofs₂.TwistCentralCharacter

variable {k : Type} [Field k] [NumberField k]

theorem unramified_character_local_value (χ : (Ad k)ˣ →* ℂ) (v : Pl k) (e : ℂ) (h : IsUnramifiedWithValueAt χ v e) (y : GL (Fin 1) (v.adicCompletion k)) :
    ph χ (finitePlaceEmbedding v y) = e ^ (-(WithZero.log (Valued.v (y.val 0 0)))) := by
  have hd : (GeneralLinearGroup.det y).val = y.val 0 0 := by
    rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
  have h0 : Valued.v (GeneralLinearGroup.det y).val ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (GeneralLinearGroup.det y).ne_zero
  have := h (GeneralLinearGroup.det y) (-(WithZero.log (Valued.v (GeneralLinearGroup.det y).val))) (by
    rw [neg_neg, WithZero.exp_log h0])
  rw [dia_one_det_eq_self, hd] at this
  exact this

theorem form (hc : AdelicGLComponentProperties k 1) (χ : (Ad k)ˣ →* ℂ) (e : Pl k → ℂ) (ε : ℝ) (M : (Ad k)ˣ)
    (hN : ∀ y : G k 1, Near Set.univ ε M y → ph χ y = 1) (T : Finset (Pl k)) :
    (∀ v ∈ T, IsUnramifiedWithValueAt χ v (e v)) → ∀ b : G k 1, ‖(glInfiniteComponent b).val - 1‖ ≤ ε →
      (∀ v ∉ T, gv v b ∈ KO v 1 ∧ ‖(gv v b).val 0 0 - 1‖ ≤ ‖pv v M.val‖) →
      ph χ b = ∏ v ∈ T, e v ^ (-(WithZero.log (Valued.v ((gv v b).val 0 0)))) := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ b h1 h2
    rw [Finset.prod_empty]
    refine hN b ⟨h1, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨(h2 v (by simp)).1, fun i j => ?_⟩⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.sub_apply, Matrix.one_apply_eq]
    exact (h2 v (by simp)).2
  | insert v T hv ih =>
    intro hT b h1 h2
    have hb : b = finitePlaceEmbedding v (gv v b) * ((finitePlaceEmbedding v (gv v b))⁻¹ * b) := by group
    have hw : ∀ w, w ≠ v → gv w ((finitePlaceEmbedding v (gv v b))⁻¹ * b) = gv w b := fun w e => by
      rw [map_mul, map_inv, (hc.jF v _).2.2 w e]; simp
    rw [Finset.prod_insert hv]
    conv_lhs => rw [hb, map_mul, unramified_character_local_value χ v (e v) (hT v (by simp))]
    congr 1
    rw [ih (fun w hw => hT w (by simp [hw])) _ ?_ fun w hw' => ?_]
    · refine Finset.prod_congr rfl fun w hwT => ?_
      rw [hw w (fun e => hv (e ▸ hwT))]
    · rw [map_mul, map_inv, (hc.jF v _).1]; simpa using h1
    · by_cases e : w = v
      · subst e
        have : gv w ((finitePlaceEmbedding w (gv w b))⁻¹ * b) = 1 := by rw [map_mul, map_inv, (hc.jF w _).2.1]; simp
        rw [this]; exact ⟨one_mem _, by simp⟩
      · rw [hw w e]; exact h2 w (by simp [e, hw'])

theorem val_one (hb : AdeleComponentProperties k) (v : Pl k) (x : v.adicCompletion k) (h : ‖x‖ = 1) : Valued.v x = 1 := by
  have := ((hb.nrm v x).2.1 0).mpr (by simpa using h)
  simpa using this

theorem character_idele_eq_finprod (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k 1) (χ : (Ad k)ˣ →* ℂ) (e : Pl k → ℂ) (ε : ℝ) (M : (Ad k)ˣ)
    (hN : ∀ y : G k 1, Near Set.univ ε M y → ph χ y = 1) (S : Finset (Pl k)) (hS : ∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v))
    (a : (Ad k)ˣ) (h1 : ‖pinf a.val - 1‖ ≤ ε) (h2 : ∀ v, ‖pv v a.val‖ = 1 → ‖pv v a.val - 1‖ ≤ ‖pv v M.val‖)
    (h3 : ∀ v ∈ S, ‖pv v a.val‖ = 1) :
    χ a = ∏ᶠ v, e v ^ (-(WithZero.log (Valued.v (pv v a.val)))) := by
  have hfin : {v | ¬ ‖pv v a.val‖ = 1}.Finite := unit_ae hb a
  have hTm : ∀ v, v ∉ hfin.toFinset → ‖pv v a.val‖ = 1 := fun v hv => by
    by_contra hn; exact hv (by rw [Set.Finite.mem_toFinset]; exact hn)
  have hχa : χ a = ph χ (blockScalarDiagonal 1 a) := by
    show _ = χ (GeneralLinearGroup.det (blockScalarDiagonal 1 a : G k 1))
    rw [det_dia_one₃]
  rw [hχa, form hc χ e ε M hN hfin.toFinset (fun v hv => hS v fun hvS => by
      rw [Set.Finite.mem_toFinset] at hv; exact hv (h3 v hvS)) (blockScalarDiagonal 1 a) ?_ fun v hv => ?_]
  · rw [finprod_eq_prod_of_mulSupport_subset]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [localPart_diagOne_apply]
    · intro v hv
      by_contra hn
      apply hv
      show e v ^ _ = 1
      rw [val_one hb v _ (hTm v hn)]; simp
  · rw [norm_matrix_fin_one, Matrix.sub_apply, infinitePart_diagOne_apply, Matrix.one_apply_eq]; exact h1
  · refine ⟨ko1 hc v _ (by rw [localPart_diagOne_apply]; exact hTm v hv), ?_⟩
    rw [localPart_diagOne_apply]; exact h2 v (hTm v hv)

end GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
