import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Weights.UnipotentParts
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Transvections.Weight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseWeightClass
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (cS_spec)
open GeneralLinearForms.Proofs₂.FiniteWhittakerFunction (cS_mul cS_on)
open GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates (near_of fb lastRow_mul₃)
open GeneralLinearForms.Proofs₂.TransvectionSumFactor (ideleCondition_mul)
open GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance (exists_adelicGL_truncation)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (uni_jFin sup_jFin dif_iff)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem integ (hB : St_bas) (hC : St_cmp) (hm : St_mat) (hd : AdelicAnalysis.St_dif) {S : Finset (Pl k)} {v : Pl k} (hv : v ∉ S) (hUn : IsUnramifiedCharacterOff (1 : k) (S : Set (Pl k))) {a : Sys k}
    {sh : G k (m + 1) → ℂ} (H : IsSphericalWhittakerOff 1 S a sh) (X : G k (m + 1)) (gl : GL (Fin m) (v.adicCompletion k)) (hX : gv v X = up m.le_succ gl) (h0 : sh X ≠ 0) (i : Fin m) :
    ‖lastRow₄ gl i‖ ≤ 1 := by
  have hc := hC k (m + 1)
  have hU : IsUnramifiedCharacterOff (1 : k) ({v}ᶜ : Set (Pl k)) := ⟨hUn.1, fun D hD w hw => by
    have : w = v := by simpa using hw
    subst this; exact hUn.2 D hD w (by simpa using hv)⟩
  refine (dif_iff hB hd hU (lastRow₄ gl i)).1 fun x hx => ?_
  set ξ : Fin m → v.adicCompletion k := Pi.single i x with hξ
  have M := hm (v.adicCompletion k) (m + 1)
  have e1 : X * finitePlaceEmbedding v (RankinSelbergDefinitions.col m ξ) = finitePlaceEmbedding v (RankinSelbergDefinitions.col m (gl.val *ᵥ ξ)) * X := by
    refine hc.ext _ _ ?_ fun w => ?_
    · rw [map_mul, map_mul, (hc.jF _ _).1, (hc.jF _ _).1, one_mul, mul_one]
    · rw [map_mul, map_mul]
      by_cases hw : w = v
      · subst hw; rw [(hc.jF _ _).2.1, (hc.jF _ _).2.1, hX, (M.cj m m.le_succ gl ξ).1]
      · rw [(hc.jF _ _).2.2 w hw, (hc.jF _ _).2.2 w hw, one_mul, mul_one]
  have e2 : sh (X * finitePlaceEmbedding v (RankinSelbergDefinitions.col m ξ)) = sh X := (H.sat v hv).1.2.1 _ (GeneralLinearForms.Proofs₂.WhittakerLevelInvariance.col_mem_maximalCompact hB hm fun j => by
    rw [hξ, Pi.single_apply]; split_ifs
    · exact hx
    · rw [norm_zero]; exact zero_le_one) X
  have e3 := H.typ (finitePlaceEmbedding v (RankinSelbergDefinitions.col m (gl.val *ᵥ ξ))) X (uni_jFin hB hC v (M.col m _ 0).1.1) (hc.jF _ _).1
    (fun w hw => (hc.jF _ _).2.2 w fun e => hv (e ▸ hw))
  rw [← e1, e2, sup_jFin hB hC hm, (M.col m _ 0).2.2 0, if_pos ⟨i.pos, m.lt_succ_self⟩, (M.cj m m.le_succ gl ξ).2, hξ, dotProduct_single, Int.cast_one] at e3
  have := mul_right_cancel₀ h0 ((one_mul _).trans e3)
  exact this.symm

theorem cong_cj' (hc : AdelicGLComponentProperties k n) (T : Finset (Pl k)) (M : (Ad k)ˣ) (x : G k n) :
    ∃ M' : (Ad k)ˣ, IsModulus₂ (↑T) M' ∧ ∀ y, Cong T M' y → Cong T M (x⁻¹ * y * x) := by
  obtain ⟨x', hx1, hx2⟩ := exists_adelicGL_truncation hc T x
  obtain ⟨M', hM', h⟩ := GeneralLinearForms.Proofs₂.DualWhittakerFunction.lev_tr hc (T := T) (M := M) (fun y => x'⁻¹ * y * x')
    ((continuous_const.mul continuous_id).mul continuous_const).continuousAt (by simp)
    (fun y h1 h2 => ⟨by simp [h1], fun v hv => by simp [h2 v hv]⟩)
  refine ⟨M', hM', fun y hy v hv => ?_⟩
  obtain ⟨y', hy1, hy2⟩ := exists_adelicGL_truncation hc T y
  have hn := h y' (near_of T M' y' hy1 (fun v hv => by rw [hy2]; exact if_neg fun h => hv h) fun v hv => by rw [hy2, if_pos hv]; exact hy v hv)
  have := hn.2.2 v
  simp only [map_mul, map_inv, hx2, hy2, if_pos hv] at this
  simpa only [map_mul, map_inv] using this

theorem cong_fam (hc : AdelicGLComponentProperties k n) (T : Finset (Pl k)) (M : (Ad k)ˣ) (s : Finset (G k n)) :
    ∃ M' : (Ad k)ˣ, IsModulus₂ (↑T) M' ∧ ∀ x ∈ s, ∀ y, Cong T M' y → Cong T M (x⁻¹ * y * x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, ⟨by simp, fun v => by simp, fun v _ => by simp⟩, fun x hx => absurd hx (by simp)⟩
  | insert x s _ ih =>
    obtain ⟨M₁, h1, h1'⟩ := ih
    obtain ⟨M₂, h2, h2'⟩ := cong_cj' hc T M x
    have n' : ∀ v, ‖pv v (M₁ * M₂).val‖ = ‖pv v M₁.val‖ * ‖pv v M₂.val‖ := fun v => by rw [Units.val_mul, map_mul, norm_mul]
    refine ⟨M₁ * M₂, ideleCondition_mul h1 h2, fun x' hx' y hy => ?_⟩
    rcases Finset.mem_insert.1 hx' with e | e
    · subst e
      exact h2' y fun v hv => ⟨(hy v hv).1, fun a b => ((hy v hv).2 a b).trans ((n' v).le.trans (mul_le_of_le_one_left (norm_nonneg _) (h1.2.1 v)))⟩
    · exact h1' x' e y fun v hv => ⟨(hy v hv).1, fun a b => ((hy v hv).2 a b).trans ((n' v).le.trans (mul_le_of_le_one_right (norm_nonneg _) (h2.2.1 v)))⟩

theorem scale (B : AdeleComponentProperties k) (T : Finset (Pl k)) (s : Finset (G k m)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ s, ∀ (h : G k m), ∀ v ∈ T, ∀ C : ℝ, 0 ≤ C →
    (∀ j, ‖lastRow₄ (gv v (h * x)) j‖ ≤ C) → ∀ i, ‖lastRow₄ (gv v h) i‖ ≤ C * D := by
  obtain ⟨D, hD0, hD⟩ := fb T (fun v (p : s × Fin m × Fin m) => ‖(gv v p.1.1⁻¹).val p.2.1 p.2.2‖) fun _ _ => norm_nonneg _
  refine ⟨D, hD0, fun x hx h v hv C hC hh i => ?_⟩
  have e : gv v h = gv v (h * x) * gv v x⁻¹ := by rw [← map_mul, mul_inv_cancel_right]
  rw [e, lastRow_mul₃]
  refine GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.sum_le B v _ _ (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hh j) (hD v hv (⟨x, hx⟩, j, i)) (norm_nonneg _) hC

theorem lastRow_eq_of_unipotent {R : Type} [CommRing R] {y : GL (Fin m) R} (hy : Uni y) : lastRow₄ y = lastRow₄ (1 : GL (Fin m) R) := by
  unfold lastRow₄ lastEntry
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · funext j
    show y.val a j = (1 : GL (Fin m) R).val a j
    rw [hy a j (Fin.le_def.2 (by omega)), Units.val_one, one_apply]
  · rfl

theorem continuous_lastRow₂ {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] : Continuous fun g : GL (Fin m) R => lastRow₄ g := by
  unfold lastRow₄ lastEntry
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact continuous_pi fun j => (Units.continuous_val (M := Matrix (Fin m) (Fin m) R)).matrix_elem a j
  · exact continuous_const

theorem exists_bound_lastRow_on_support (hc : AdelicGLComponentProperties k m) (hm : St_mat) {S : Finset (Pl k)} {a₁ : G k m → ℂ} (H : IsWhittakerTypeWeight S 1 a₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, a₁ g ≠ 0 → ∀ v ∈ S, ∀ j, ‖lastRow₄ (gv v g) j‖ ≤ C := by
  obtain ⟨K, hK, h⟩ := H.cpt
  choose c hcb using fun v : Pl k => hK.exists_bound_of_continuousOn (f := fun x : G k m => lastRow₄ (gv v x)) (continuous_lastRow₂.comp (hc.cont.2.2 v)).continuousOn
  refine ⟨∑ v ∈ S, |c v|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun g hg v hv j => ?_⟩
  obtain ⟨y, x, hx, hy, e⟩ := h g hg
  have M := hm (v.adicCompletion k) m
  have uy : lastRow₄ (gv v y) = lastRow₄ (1 : GL (Fin m) (v.adicCompletion k)) := by
    have h1 := (((hm (Ad k) m).map _ (pv v)).2.2.2 y).1
    have h2 := (((hm (Ad k) m).map _ (pv v)).2.2.2 (1 : G k m)).1
    rw [lastRow_eq_of_unipotent hy, ← h2, map_one] at h1
    exact h1
  have e2 : lastRow₄ (gv v g) = lastRow₄ (gv v x) := by
    rw [e v hv, map_mul, M.lrow, uy, ← M.lrow, one_mul]
  rw [e2]
  exact (norm_le_pi_norm _ j).trans (((hcb v x hx).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun v => |c v|) (fun _ _ => abs_nonneg _) hv))

end GeneralLinearForms.Proofs₂.ConverseWeightClass
