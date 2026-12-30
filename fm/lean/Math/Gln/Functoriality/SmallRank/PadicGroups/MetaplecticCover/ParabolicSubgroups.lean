import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G1
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem doubledWeight_swap {A : Type} [InvolutiveNeg A] (lam : Fin n → A) (a) : wtL lam a.swap = -wtL lam a := by
  cases a <;> simp [wtL]
def sg (A : Type) [CommRing A] : Fin n ⊕ Fin n → A := Sum.elim (fun _ => 1) fun _ => -1
theorem symplectic_inv_apply {A : Type} [CommRing A] (g : Sp n A) (a b) :
    (g⁻¹).val a b = sg A a * sg A b * g.val b.swap a.swap := by
  rw [SymplecticGroup.coe_inv]
  rcases a with a | a <;> rcases b with b | b <;>
    simp [Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]
theorem mem_parabolicSp {lam : Fin n → ℤ} {g : Sp n (Fv F v)} :
    g ∈ parabolicSp v lam ↔ ∀ a b, wtL lam a < wtL lam b → g.val a b = 0 := by
  let S : Subgroup (Sp n (Fv F v)) :=
    { carrier := {g | ∀ a b, wtL lam a < wtL lam b → g.val a b = 0}
      one_mem' := fun a b h => Matrix.one_apply_ne fun e => by simp [e] at h
      mul_mem' := fun {x y} ha hb a b h => by
        show (x.val * y.val) a b = 0
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun c _ => ?_
        rcases lt_or_ge (wtL lam a) (wtL lam c) with e | e
        · simp [ha a c e]
        · simp [hb c b (e.trans_lt h)]
      inv_mem' := fun {x} ha a b h => by
        rw [symplectic_inv_apply, ha _ _ (by simpa [doubledWeight_swap] using h), mul_zero] }
  exact (SetLike.ext_iff.1 S.closure_eq g)
theorem mem_leviSp {lam : Fin n → ℤ} {g : Sp n (Fv F v)} :
    g ∈ leviSp v lam ↔ ∀ a b, wtL lam a ≠ wtL lam b → g.val a b = 0 := by
  let S : Subgroup (Sp n (Fv F v)) :=
    { carrier := {g | ∀ a b, wtL lam a ≠ wtL lam b → g.val a b = 0}
      one_mem' := fun a b h => Matrix.one_apply_ne fun e => by simp [e] at h
      mul_mem' := fun {x y} ha hb a b h => by
        show (x.val * y.val) a b = 0
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases e : wtL lam a = wtL lam c
        · simp [hb c b (e ▸ h)]
        · simp [ha a c e]
      inv_mem' := fun {x} ha a b h => by
        rw [symplectic_inv_apply, ha _ _ (by simpa [doubledWeight_swap] using h.symm), mul_zero] }
  exact (SetLike.ext_iff.1 S.closure_eq g)
theorem mem_uSp {lam : Fin n → ℤ} {g : Sp n (Fv F v)} :
    g ∈ localUnipotentRadicalSp v lam ↔ ∀ a b, wtL lam a ≤ wtL lam b → g.val a b = (1 : Matrix _ _ (Fv F v)) a b := mem_unipotentRadicalSp
theorem parabolicSp_closed (lam : Fin n → ℤ) : IsClosed (parabolicSp v lam : Set (Sp n (Fv F v))) := by
  have : (parabolicSp v lam : Set (Sp n (Fv F v))) =
      ⋂ a, ⋂ b, ⋂ _ : wtL lam a < wtL lam b, {g | g.val a b = 0} := by
    ext g; simp [mem_parabolicSp]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (continuous_symplectic_entry a b) continuous_const
theorem leviSp_closed (lam : Fin n → ℤ) : IsClosed (leviSp v lam : Set (Sp n (Fv F v))) := by
  have : (leviSp v lam : Set (Sp n (Fv F v))) =
      ⋂ a, ⋂ b, ⋂ _ : wtL lam a ≠ wtL lam b, {g | g.val a b = 0} := by
    ext g; simp [mem_leviSp]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (continuous_symplectic_entry a b) continuous_const
theorem uSp_closed (lam : Fin n → ℤ) : IsClosed (localUnipotentRadicalSp v lam : Set (Sp n (Fv F v))) := unipotentRadicalSp_closed _
theorem leviSp_le (lam : Fin n → ℤ) : leviSp v lam ≤ parabolicSp v lam := fun _ h =>
  mem_parabolicSp.2 fun a b e => mem_leviSp.1 h a b e.ne
theorem uSp_le (lam : Fin n → ℤ) : localUnipotentRadicalSp v lam ≤ parabolicSp v lam := fun _ h =>
  mem_parabolicSp.2 fun a b e => (mem_uSp.1 h a b e.le).trans (Matrix.one_apply_ne fun e' => by simp [e'] at e)
theorem torusElement_val_eq_diagonal_unif_zpow (μ : Fin n → ℤ) :
    (mS (tμ n v μ)).val = diagonal fun a => (unif v ^ wtL μ a).val := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [siegelLevi_val, tμ, ← diagonalGL_inv₃, diagonalGL_val, wtL, diagonal_apply, eq_comm]
end SymplecticTransfer.G1
