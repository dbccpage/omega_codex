import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.NeighbourhoodVolume.LowerBound

open NumberField IsDedekindDomain Filter Matrix Module RamanujanSelberg MeasureTheory
open scoped Classical Matrix.Norms.Operator Topology ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] (n : ℕ)

theorem entry_le {α : Type} [SeminormedAddCommGroup α] (A : Matrix (Fin n) (Fin n) α) (a b : Fin n) : ‖A a b‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A a b‖₊ ≤ ∑ j, ‖A a j‖₊ := Finset.single_le_sum (f := fun j => ‖A a j‖₊) (fun _ _ => zero_le) (Finset.mem_univ b)
  have h2 : ∑ j, ‖A a j‖₊ ≤ (Finset.univ : Finset (Fin n)).sup fun i => ∑ j, ‖A i j‖₊ :=
    Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ a)
  exact_mod_cast h1.trans h2

theorem rat_eq_one (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) {δ : ℝ} (hδ : ∀ ξ : k, algebraMap k (Ad k) ξ ∈ box δ → ξ = 0)
    (γ : GL (Fin n) k) (hinf : ‖(glInfiniteComponent (rat γ : G k n)).val - 1‖ ≤ δ) (hfin : ∀ v, gv v (rat γ : G k n) ∈ KO v n) : γ = 1 := by
  ext a b
  set ξ : k := γ.val a b - (1 : Matrix (Fin n) (Fin n) k) a b
  have e0 : algebraMap k (Ad k) ξ = (rat γ : G k n).val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b := by
    simp only [ξ, map_sub, Matrix.one_apply]
    split_ifs <;> simp [rat]
  have hinf' : ‖pinf (algebraMap k (Ad k) ξ)‖ ≤ δ := by
    refine le_trans (le_of_eq ?_) ((entry_le n _ a b).trans hinf)
    rw [e0, map_sub, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    congr 2
    split_ifs <;> simp
  have hv : IsIntegralAdele₂ (algebraMap k (Ad k) ξ) := fun v => by
    have hk := ((hC.ko v _).1 (hfin v) a b).1
    rw [e0, map_sub, Matrix.one_apply]
    have e1 : pv v ((rat γ : G k n).val a b) = (gv v (rat γ : G k n)).val a b := rfl
    rw [e1]
    split_ifs
    · rw [map_one, sub_eq_add_neg]
      exact ((hB.nrm v _).2.2 (-1)).2.trans (max_le hk (by simp))
    · simpa using hk
  have := hδ ξ ⟨hinf', hv⟩
  simpa [ξ, sub_eq_zero] using this

theorem near_disj (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) {δ : ℝ} (hδ : ∀ ξ : k, algebraMap k (Ad k) ξ ∈ box δ → ξ = 0)
    (e : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1 / 2) (heδ : 4 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ * e ≤ δ) (M : (Ad k)ˣ)
    (y y' : G k n) (hy : Near Set.univ e M y) (hy' : Near Set.univ e M y') (γ : GL (Fin n) k)
    (hγ : (rat γ : G k n) = y * y'⁻¹) : γ = 1 := by
  refine rat_eq_one n hB hC hδ γ ?_ fun v => ?_
  · rw [hγ, map_mul, map_inv]
    set h := glInfiniteComponent y
    set h' := glInfiniteComponent y'
    have ee : (h * h'⁻¹).val - 1 = (h.val - h'.val) * (h'⁻¹).val := by
      rw [Matrix.sub_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hpi := inv_bd n h' (hy'.1.trans he)
    rw [ee]
    calc ‖(h.val - h'.val) * (h'⁻¹).val‖ ≤ ‖h.val - h'.val‖ * ‖(h'⁻¹).val‖ := norm_mul_le _ _
      _ ≤ (e + e) * (2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖) := by
        refine mul_le_mul ?_ hpi (norm_nonneg _) (by linarith)
        calc ‖h.val - h'.val‖ = ‖(h.val - 1) - (h'.val - 1)‖ := by congr 1; abel
          _ ≤ ‖h.val - 1‖ + ‖h'.val - 1‖ := norm_sub_le _ _
          _ ≤ e + e := add_le_add hy.1 hy'.1
      _ ≤ δ := by linarith
  · rw [hγ, map_mul, map_inv]
    exact mul_mem (hy.2.2 v).1 (inv_mem (hy'.2.2 v).1)

theorem near_closed (hC : AdelicGLComponentProperties k n) (ε : ℝ) (M : (Ad k)ˣ) : IsClosed {y : G k n | Near Set.univ ε M y} := by
  have e : {y : G k n | Near Set.univ ε M y} = {y | ‖(glInfiniteComponent y).val - 1‖ ≤ ε} ∩ ⋂ v, ({y | gv v y ∈ KO v n} ∩
      ⋂ a, ⋂ b, {y | ‖((gv v y).val - 1) a b‖ ≤ ‖pv v M.val‖}) := by
    ext y; simp [Near, IsTrivialOff]
  rw [e]
  have hinf : Continuous fun y : G k n => (glInfiniteComponent y).val := Units.continuous_val.comp hC.cont.1
  refine (isClosed_le (continuous_norm.comp (hinf.sub continuous_const)) continuous_const).inter
    (isClosed_iInter fun v => ?_)
  have hv : Continuous fun y : G k n => (gv v y).val := Units.continuous_val.comp (hC.cont.2.2 v)
  have hvi : Continuous fun y : G k n => ((gv v y)⁻¹).val := Units.continuous_coe_inv.comp (hC.cont.2.2 v)
  refine IsClosed.inter ?_ (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le ?_ continuous_const)
  · have e2 : {y : G k n | gv v y ∈ KO v n} = ⋂ a, ⋂ b, ({y | ‖(gv v y).val a b‖ ≤ 1} ∩ {y | ‖((gv v y)⁻¹).val a b‖ ≤ 1}) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, hC.ko v]; rfl
    rw [e2]
    refine isClosed_iInter fun a => isClosed_iInter fun b => IsClosed.inter ?_ ?_
    · exact isClosed_le (continuous_norm.comp ((continuous_apply b).comp ((continuous_apply a).comp hv))) continuous_const
    · exact isClosed_le (continuous_norm.comp ((continuous_apply b).comp ((continuous_apply a).comp hvi))) continuous_const
  · exact continuous_norm.comp ((continuous_apply b).comp ((continuous_apply a).comp (hv.sub continuous_const)))

end GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound
