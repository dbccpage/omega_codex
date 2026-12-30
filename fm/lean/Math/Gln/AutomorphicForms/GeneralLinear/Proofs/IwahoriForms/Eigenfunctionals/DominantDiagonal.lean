import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenfunctionalExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section gen
variable {R : Type} [CommRing R] {n : ℕ}

def dgH : (Fin n → Rˣ) →* GL (Fin n) R where
  toFun := dg
  map_one' := Units.ext (by simp [dg])
  map_mul' s t := Units.ext (by simp [dg, diagonal_mul_diagonal])

theorem diagonalHom_apply₂ (t : Fin n → Rˣ) : dgH t = dg t := rfl

theorem diagonal_conj_apply₆ (t : Fin n → Rˣ) (l : GL (Fin n) R) (a b : Fin n) : ((dg t)⁻¹ * l * dg t).val a b = ((t a)⁻¹ : Rˣ).val * l.val a b * (t b).val := by
  have : ((dg t)⁻¹ : GL (Fin n) R).val = diagonal fun i => ((t i)⁻¹ : Rˣ).val := rfl
  rw [Units.val_mul, Units.val_mul, this]
  simp [dg, diagonal_mul, mul_diagonal]

theorem diagonal_conj_entry_eq (t : Fin n → Rˣ) (l : GL (Fin n) R) (a b : Fin n) : (dg t * l * (dg t)⁻¹).val a b = (t a).val * l.val a b * ((t b)⁻¹ : Rˣ).val := by
  have : ((dg t)⁻¹ : GL (Fin n) R).val = diagonal fun i => ((t i)⁻¹ : Rˣ).val := rfl
  rw [Units.val_mul, Units.val_mul, this]
  simp [dg, diagonal_mul, mul_diagonal]

theorem uni_inv (hm : MatApi R n) {y : GL (Fin n) R} (hy : Uni y) : Uni y⁻¹ :=
  ((hm.z0 _).1).2 ((hm.qs 0).2.2 y ((hm.z0 y).1.1 hy))

theorem low_inv {l : GL (Fin n) R} (h : Uni (transposeInverse₃ l)) (a b : Fin n) (hab : a ≤ b) : l⁻¹.val a b = if a = b then 1 else 0 := by
  have := h b a hab
  rw [show (transposeInverse₃ l).val b a = l⁻¹.val a b from rfl] at this
  rw [this]; simp [eq_comm]

theorem low_val (hm : MatApi R n) {l : GL (Fin n) R} (h : Uni (transposeInverse₃ l)) (a b : Fin n) (hab : a ≤ b) : l.val a b = if a = b then 1 else 0 := by
  have := uni_inv hm h b a hab
  rw [show (transposeInverse₃ l)⁻¹.val b a = l.val a b from rfl] at this
  rw [this]; simp [eq_comm]

def ta (ϖ : Rˣ) (i : ℕ) : Fin n → Rˣ := fun a => if a.val < i then ϖ else 1

theorem partialScalar_eq_diagonal₂ (ϖ : Rˣ) (i : ℕ) : (blockScalarDiagonal i ϖ : GL (Fin n) R) = dg (ta ϖ i) := by
  refine Units.ext ?_
  show (diagonal fun a : Fin n => if a.val < i then (ϖ : R) else 1) = diagonal fun a => ((ta ϖ i a : Rˣ) : R)
  congr 1; funext a; simp only [ta]; split_ifs <;> rfl

end gen

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem lt_one_iff (Bs : AdeleComponentProperties k) (x : v.adicCompletion k) : ‖x‖ < 1 ↔ Valued.v x < 1 := by
  have := ((Bs.nrm v (1 : v.adicCompletion k)).2.2 x).1
  rw [norm_one, map_one] at this
  rw [← not_le, ← not_le, this]

def rtH (a b : Fin n) : (Fin n → (v.adicCompletion k)ˣ) →* ℝ where
  toFun t := ‖((t a)⁻¹ : (v.adicCompletion k)ˣ).val * (t b).val‖
  map_one' := by simp
  map_mul' s t := by simp only [Pi.mul_apply, mul_inv, Units.val_mul, norm_mul]; ring

theorem rootNormHom_apply (a b : Fin n) (t : Fin n → (v.adicCompletion k)ˣ) : rtH a b t = ‖((t a)⁻¹ : (v.adicCompletion k)ˣ).val * (t b).val‖ := rfl

theorem rtH_ta_le_one_and_eq_norm {ϖ : (v.adicCompletion k)ˣ} (h1 : ‖ϖ.val‖ ≤ 1) (i : ℕ) {a b : Fin n} (hab : b < a) : rtH a b (ta ϖ i) ≤ 1 ∧ (i = a.val → rtH a b (ta ϖ i) = ‖ϖ.val‖) := by
  have hab' : b.val < a.val := hab
  rw [rootNormHom_apply]
  simp only [ta]
  refine ⟨?_, fun e => ?_⟩
  · by_cases h : a.val < i
    · rw [if_pos h, if_pos (hab'.trans h)]; simp
    · rw [if_neg h]; split_ifs <;> simp [h1]
  · subst e; rw [if_neg (lt_irrefl _), if_pos hab']; simp

def be (n : ℕ) (ϖ : (v.adicCompletion k)ˣ) : Fin n → (v.adicCompletion k)ˣ := ∏ i ∈ Finset.Ioo 0 n, ta ϖ i

theorem rootNormHom_dominant_le_norm {ϖ : (v.adicCompletion k)ˣ} (h1 : ‖ϖ.val‖ ≤ 1) {a b : Fin n} (hab : b < a) : rtH a b (be n ϖ) ≤ ‖ϖ.val‖ := by
  have hab' : b.val < a.val := hab
  have hm : a.val ∈ Finset.Ioo 0 n := Finset.mem_Ioo.2 ⟨by omega, a.2⟩
  rw [be, map_prod, ← Finset.mul_prod_erase _ _ hm, (rtH_ta_le_one_and_eq_norm h1 a.val hab).2 rfl]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun i _ => ?_) fun i _ => (rtH_ta_le_one_and_eq_norm h1 i hab).1)
  rw [rootNormHom_apply]; exact norm_nonneg _

end GeneralLinearForms.Proofs₂.EigenfunctionalExtension
