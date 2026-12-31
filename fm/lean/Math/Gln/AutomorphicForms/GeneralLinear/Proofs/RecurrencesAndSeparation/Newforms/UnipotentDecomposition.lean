import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Newforms.Construction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.NewformTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem blockEmbedding_localEmbedding (hmat : ReductionTheory.St_mat) (Cn : AdelicGLComponentProperties k n) (C : AdelicGLComponentProperties k (n + 1)) (x : GL (Fin n) (v.adicCompletion k)) : up n.le_succ (finitePlaceEmbedding v x : G k n) = finitePlaceEmbedding v (up n.le_succ x) := by
  have MA := hmat (Ad k) (n + 1)
  refine C.ext _ _ ?_ fun w => ?_
  · show GeneralLinearGroup.map pinf (up n.le_succ (finitePlaceEmbedding v x : G k n)) = _
    rw [(MA.map _ pinf).2.1, (C.jF v _).1]
    show up n.le_succ (glInfiniteComponent (finitePlaceEmbedding v x : G k n)) = 1
    rw [(Cn.jF v x).1, map_one]
  · show GeneralLinearGroup.map (pv w) (up n.le_succ (finitePlaceEmbedding v x : G k n)) = _
    rw [(MA.map _ (pv w)).2.1]
    show up n.le_succ (gv w (finitePlaceEmbedding v x : G k n)) = _
    by_cases e : w = v
    · subst e; rw [(Cn.jF w x).2.1, (C.jF w _).2.1]
    · rw [(Cn.jF v x).2.2 w e, (C.jF v _).2.2 w e, map_one]

theorem blockEmbedding_succ_diagonal_eq_diagonal {R : Type} [CommRing R] (M : MatApi R (n + 1)) (t : Fin n → Rˣ) : up n.le_succ (dg t) = dg fun i : Fin (n + 1) => if h : i.val < n then t ⟨i, h⟩ else 1 := by
  refine Units.ext ?_
  ext a c
  rw [(M.up n n.le_succ (dg t)).2.2.2.2 a c]
  show _ = (Matrix.diagonal fun i : Fin (n + 1) => (((if h : i.val < n then t ⟨i, h⟩ else 1 : Rˣ)) : R)) a c
  by_cases e : a = c
  · subst e
    rw [Matrix.diagonal_apply_eq]
    by_cases h : a.val < n
    · rw [dif_pos ⟨h, h⟩, dif_pos h]
      exact Matrix.diagonal_apply_eq _ _
    · rw [dif_neg (fun e => h e.1), if_pos rfl, dif_neg h]; rfl
  · rw [Matrix.diagonal_apply_ne _ e]
    by_cases h : a.val < n ∧ c.val < n
    · rw [dif_pos h]
      exact Matrix.diagonal_apply_ne _ (fun e' => e (Fin.ext (by simpa using congrArg Fin.val e')))
    · rw [dif_neg h, if_neg e]

theorem blockEmbedding_integral_subgroup_lemma (MK : MatApi (v.adicCompletion k) (n + 1)) (Cn : AdelicGLComponentProperties k n) (C : AdelicGLComponentProperties k (n + 1)) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) : up n.le_succ κ ∈ KO v (n + 1) := by
  have key : ∀ κ : GL (Fin n) (v.adicCompletion k), κ ∈ KO v n → ∀ a c, ‖(up n.le_succ κ).val a c‖ ≤ 1 := fun κ hκ a c => by
    rw [(MK.up n n.le_succ κ).2.2.2.2 a c]
    split_ifs
    · exact ((Cn.ko v κ).1 hκ _ _).1
    · simp
    · simp
  refine (C.ko v _).2 fun a c => ⟨key κ hκ a c, ?_⟩
  have : (up n.le_succ κ).inv = (up n.le_succ κ⁻¹).val := by rw [map_inv]; rfl
  rw [this]; exact key _ (inv_mem hκ) a c

theorem q1_dec {K : Type} [Field K] {m : ℕ} (hm : 0 < m) {B : GL (Fin m) K} (hB : IsUnipotentFromRow 1 B) : ∃ (T : Kˣ) (u : GL (Fin m) K), T.val = B.val ⟨0, hm⟩ ⟨0, hm⟩ ∧ Uni u ∧ B = u * blockScalarDiagonal 1 T ∧
    ∀ a c : Fin m, 1 ≤ c.val → u.val a c = B.val a c := by
  have b0 : ∀ a : Fin m, 1 ≤ a.val → B.val a ⟨0, hm⟩ = 0 := fun a ha => by
    rw [hB a _ ha (Fin.le_def.2 (Nat.zero_le _)), if_neg (fun e => by rw [e] at ha; simp at ha)]
  have τ0 : B.val ⟨0, hm⟩ ⟨0, hm⟩ ≠ 0 := fun e => by
    have h1 : (B⁻¹.val * B.val) ⟨0, hm⟩ ⟨0, hm⟩ = 1 := by rw [Units.inv_mul, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_zero] at h1
    · exact zero_ne_one h1
    · intro a _
      by_cases ha : 1 ≤ a.val
      · rw [b0 a ha, mul_zero]
      · have : a = ⟨0, hm⟩ := Fin.ext (by show a.val = 0; omega)
        rw [this, e, mul_zero]
  have en : ∀ a c, (B * (blockScalarDiagonal 1 (Units.mk0 _ τ0))⁻¹).val a c = B.val a c * (if c.val < 1 then (B.val ⟨0, hm⟩ ⟨0, hm⟩)⁻¹ else 1) := fun a c => by
    show (B.val * (Matrix.diagonal _ : Matrix (Fin m) (Fin m) K)) a c = _
    rw [Matrix.mul_diagonal]
    congr 1
  refine ⟨Units.mk0 _ τ0, B * (blockScalarDiagonal 1 (Units.mk0 _ τ0))⁻¹, rfl, fun a c hac => ?_, by rw [inv_mul_cancel_right], fun a c hc => by rw [en, if_neg (by omega), mul_one]⟩
  rw [en]
  by_cases hc : c.val < 1
  · have ec : c = ⟨0, hm⟩ := Fin.ext (by show c.val = 0; omega)
    rw [if_pos hc, ec]
    by_cases ha : 1 ≤ a.val
    · rw [b0 a ha, zero_mul, if_neg (fun e => by rw [e] at ha; simp at ha)]
    · have ea : a = ⟨0, hm⟩ := Fin.ext (by show a.val = 0; omega)
      rw [ea, if_pos rfl, mul_inv_cancel₀ τ0]
  · rw [if_neg hc, mul_one]
    exact hB a c (by have := Fin.le_def.1 hac; omega) hac

end GeneralLinearForms.Proofs₂.NewformTheorem
