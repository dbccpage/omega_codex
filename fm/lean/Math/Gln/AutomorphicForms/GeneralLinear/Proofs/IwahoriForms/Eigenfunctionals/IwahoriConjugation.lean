import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Eigenfunctionals.DominantDiagonal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenfunctionalExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def IwahoriSet₃ (v : Pl k) (n : ℕ) : Set (GL (Fin n) (v.adicCompletion k)) := {κ | κ ∈ KO v n ∧ ∀ a b, b < a → Valued.v (κ.val a b) < 1}

theorem diagonal_conj_lowerUnipotent_entries (t : Fin n → (v.adicCompletion k)ˣ) (m : GL (Fin n) (v.adicCompletion k)) (h : ∀ a b, a ≤ b → m.val a b = if a = b then 1 else 0) :
    (∀ a b, a ≤ b → ((dg t)⁻¹ * m * dg t).val a b = if a = b then 1 else 0) ∧ ∀ a b, ‖((dg t)⁻¹ * m * dg t).val a b‖ = rtH a b t * ‖m.val a b‖ := by
  refine ⟨fun a b hab => ?_, fun a b => ?_⟩
  · rw [diagonal_conj_apply₆, h a b hab]
    by_cases e : a = b
    · subst e; simp
    · simp [e]
  · rw [diagonal_conj_apply₆, rootNormHom_apply, norm_mul, norm_mul, norm_mul]; ring

theorem conj_lower_unipotent_contracts (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) (t : Fin n → (v.adicCompletion k)ˣ) {r : ℝ} (hr : r ≤ 1) (ht : ∀ a b : Fin n, b < a → rtH a b t ≤ r)
    {l : GL (Fin n) (v.adicCompletion k)} (h1 : l ∈ KO v n) (h2 : Uni (transposeInverse₃ l)) :
    (dg t)⁻¹ * l * dg t ∈ KO v n ∧ Uni (transposeInverse₃ ((dg t)⁻¹ * l * dg t)) ∧ (∀ a b, b < a → ‖((dg t)⁻¹ * l * dg t).val a b‖ ≤ r * ‖l.val a b‖) ∧
      ∀ a b, a ≤ b → ((dg t)⁻¹ * l * dg t).val a b = if a = b then 1 else 0 := by
  obtain ⟨p1, p2⟩ := diagonal_conj_lowerUnipotent_entries t l (low_val hm h2)
  obtain ⟨q1, q2⟩ := diagonal_conj_lowerUnipotent_entries t l⁻¹ (low_inv h2)
  have ei : ((dg t)⁻¹ * l * dg t)⁻¹ = (dg t)⁻¹ * l⁻¹ * dg t := by group
  have kl := (C.ko v l).1 h1
  have bd : ∀ (m : GL (Fin n) (v.adicCompletion k)), (∀ a b, ‖m.val a b‖ ≤ 1) → (∀ a b, a ≤ b → ((dg t)⁻¹ * m * dg t).val a b = if a = b then 1 else 0) →
      (∀ a b, ‖((dg t)⁻¹ * m * dg t).val a b‖ = rtH a b t * ‖m.val a b‖) → ∀ a b, ‖((dg t)⁻¹ * m * dg t).val a b‖ ≤ 1 := by
    intro m m1 m2 m3 a b
    rcases le_or_gt a b with hab | hab
    · rw [m2 a b hab]; split_ifs <;> simp
    · rw [m3]
      exact mul_le_one₀ ((ht a b hab).trans hr) (norm_nonneg _) (m1 a b)
  refine ⟨(C.ko v _).2 fun a b => ⟨bd l (fun a b => (kl a b).1) p1 p2 a b, ?_⟩, fun a b hab => ?_, fun a b hab => ?_, p1⟩
  · show ‖(((dg t)⁻¹ * l * dg t)⁻¹).val a b‖ ≤ 1
    rw [ei]; exact bd l⁻¹ (fun a b => (kl a b).2) q1 q2 a b
  · show (((dg t)⁻¹ * l * dg t)⁻¹).val b a = _
    rw [ei, q1 b a hab]; simp [eq_comm]
  · rw [p2]; exact mul_le_mul_of_nonneg_right (ht a b hab) (norm_nonneg _)

theorem diagonal_conj_lowerUnipotent_mem_congruenceSubgroup (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) (t : Fin n → (v.adicCompletion k)ˣ) {r : ℝ} (hr : r ≤ 1) (ht : ∀ a b : Fin n, b < a → rtH a b t ≤ r)
    {l : GL (Fin n) (v.adicCompletion k)} (h1 : l ∈ KO v n) (h2 : Uni (transposeInverse₃ l)) {t0 : v.adicCompletion k} (h0 : r ≤ ‖t0‖) (r0 : 0 ≤ r) : (dg t)⁻¹ * l * dg t ∈ PrincipalCongruenceSubgroup₉ v n t0 := by
  obtain ⟨c1, _, c3, c4⟩ := conj_lower_unipotent_contracts C hm t hr ht h1 h2
  refine ⟨c1, fun a b => ?_⟩
  rw [Matrix.sub_apply, Matrix.one_apply]
  rcases le_or_gt a b with hab | hab
  · rw [c4 a b hab, sub_self, norm_zero]; exact norm_nonneg _
  · rw [if_neg hab.ne', sub_zero]
    refine ((c3 a b hab).trans ?_).trans h0
    exact mul_le_of_le_one_right r0 ((C.ko v l).1 h1 a b).1

theorem up1 (t : Fin n → (v.adicCompletion k)ˣ) {r : ℝ} (r0 : 0 ≤ r) (hr : r < 1) (ht : ∀ a b : Fin n, b < a → rtH a b t ≤ r) {y : GL (Fin n) (v.adicCompletion k)} (hy : Uni y) :
    ∀ᶠ j : ℕ in atTop, ∀ a b, ‖(dg (t ^ j) * y * (dg (t ^ j))⁻¹).val a b‖ ≤ 1 := by
  rw [eventually_all]; intro a
  rw [eventually_all]; intro b
  rcases le_or_gt b a with hab | hab
  · refine Eventually.of_forall fun j => ?_
    rw [diagonal_conj_entry_eq, hy a b hab]
    by_cases e : a = b
    · subst e; simp
    · simp [e]
  · have T : Tendsto (fun j : ℕ => r ^ j * ‖y.val a b‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0 hr).mul_const ‖y.val a b‖
    filter_upwards [T.eventually (Iic_mem_nhds zero_lt_one)] with j hj
    have e : ‖(dg (t ^ j) * y * (dg (t ^ j))⁻¹).val a b‖ = rtH b a (t ^ j) * ‖y.val a b‖ := by
      rw [diagonal_conj_entry_eq, rootNormHom_apply, norm_mul, norm_mul, norm_mul]; ring
    rw [e, map_pow]
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ (ht b a hab) j) (norm_nonneg _)) hj
    rw [rootNormHom_apply]; exact norm_nonneg _

theorem up_ev (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) (t : Fin n → (v.adicCompletion k)ˣ) {r : ℝ} (r0 : 0 ≤ r) (hr : r < 1) (ht : ∀ a b : Fin n, b < a → rtH a b t ≤ r)
    {y : GL (Fin n) (v.adicCompletion k)} (hy : Uni y) : ∀ᶠ j : ℕ in atTop, dgH t ^ j * y * (dgH t ^ j)⁻¹ ∈ IwahoriSet₃ v n := by
  filter_upwards [up1 t r0 hr ht hy, up1 t r0 hr ht (uni_inv hm hy)] with j h1 h2
  rw [← map_pow, diagonalHom_apply₂]
  have ei : (dg (t ^ j) * y * (dg (t ^ j))⁻¹)⁻¹ = dg (t ^ j) * y⁻¹ * (dg (t ^ j))⁻¹ := by group
  refine ⟨(C.ko v _).2 fun a b => ⟨h1 a b, ?_⟩, fun a b hab => ?_⟩
  · show ‖((dg (t ^ j) * y * (dg (t ^ j))⁻¹)⁻¹).val a b‖ ≤ 1
    rw [ei]; exact h2 a b
  · rw [diagonal_conj_entry_eq, hy a b hab.le, if_neg hab.ne']; simp

theorem diagonal_mem_iwahoriSet_of_norm_eq_one (C : AdelicGLComponentProperties k n) (d : Fin n → (v.adicCompletion k)ˣ) (hd : ∀ i, ‖(d i : v.adicCompletion k)‖ = 1) : dg d ∈ IwahoriSet₃ v n := by
  refine ⟨(C.ko v _).2 fun a b => ⟨?_, ?_⟩, fun a b hab => ?_⟩
  · show ‖(diagonal fun i => (d i : v.adicCompletion k)) a b‖ ≤ 1
    by_cases e : a = b
    · subst e; rw [diagonal_apply_eq, hd]
    · rw [diagonal_apply_ne _ e]; simp
  · show ‖(diagonal fun i => (((d i)⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k)) a b‖ ≤ 1
    by_cases e : a = b
    · subst e; rw [diagonal_apply_eq, Units.val_inv_eq_inv_val, norm_inv, hd, inv_one]
    · rw [diagonal_apply_ne _ e]; simp
  · show Valued.v ((diagonal fun i => (d i : v.adicCompletion k)) a b) < 1
    rw [diagonal_apply_ne _ hab.ne']; simp

end GeneralLinearForms.Proofs₂.EigenfunctionalExtension
