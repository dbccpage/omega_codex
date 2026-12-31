import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Classes.SmoothingKernel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixOfVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def mt {R : Type} (u : Fin (n * n) → R) : Matrix (Fin n) (Fin n) R := Matrix.of fun a c => u (finProdFinEquiv (a, c))

theorem mt_vec_cancel {R : Type} (x : Matrix (Fin n) (Fin n) R) : mt (MatrixZetaIntegrals.vec x) = x := by
  ext a c
  have h := finProdFinEquiv.symm_apply_apply (a, c)
  have h1 : (finProdFinEquiv (a, c)).divNat = a := congrArg Prod.fst h
  have h2 : (finProdFinEquiv (a, c)).modNat = c := congrArg Prod.snd h
  simp only [mt, MatrixZetaIntegrals.vec, Matrix.of_apply, h1, h2]

theorem continuous_matrixOfVector : Continuous (mt : (Fin (n * n) → EE k) → Matrix (Fin n) (Fin n) (EE k)) :=
  continuous_matrix fun _ _ => continuous_apply _

theorem bd (C : Set (Fin (n * n) → EE k)) (hC : IsCompact C) (hu : C ⊆ {x | IsUnit (coordinateDet x)}) :
    ∃ R : ℝ, ∀ x ∈ C, ∀ a b, ‖mt x a b‖ ≤ R ∧ ‖(mt x)⁻¹ a b‖ ≤ R := by
  have c1 : ∀ a b, ContinuousOn (fun x : Fin (n * n) → EE k => mt x a b) C := fun a b =>
    (continuous_matrixOfVector.matrix_elem a b).continuousOn
  have c2 : ∀ a b, ContinuousOn (fun x : Fin (n * n) → EE k => (mt x)⁻¹ a b) C := by
    intro a b x hx
    have hd : ContinuousAt (fun x : Fin (n * n) → EE k => Ring.inverse (mt x).det) x := by
      obtain ⟨w, hw⟩ := hu hx
      have : ContinuousAt Ring.inverse ((mt x).det) := by
        have := NormedRing.inverse_continuousAt w
        rwa [hw] at this
      exact ContinuousAt.comp (f := fun x : Fin (n * n) → EE k => (mt x).det) this continuous_matrixOfVector.matrix_det.continuousAt
    have ha : ContinuousAt (fun x : Fin (n * n) → EE k => (mt x).adjugate a b) x :=
      (continuous_matrixOfVector.matrix_adjugate.matrix_elem a b).continuousAt
    have := (hd.mul ha).continuousWithinAt (s := C)
    have e : (fun x : Fin (n * n) → EE k => (mt x)⁻¹ a b) = ((fun x => Ring.inverse (mt x).det) * fun x => (mt x).adjugate a b) := by
      funext x; simp [Matrix.inv_def, Matrix.smul_apply]
    rw [e]; exact this
  choose R1 h1 using fun a b => hC.exists_bound_of_continuousOn (c1 a b)
  choose R2 h2 using fun a b => hC.exists_bound_of_continuousOn (c2 a b)
  refine ⟨∑ a, ∑ b, (|R1 a b| + |R2 a b|), fun x hx a b => ?_⟩
  have key : |R1 a b| + |R2 a b| ≤ ∑ a, ∑ b, (|R1 a b| + |R2 a b|) :=
    (Finset.single_le_sum (f := fun b => |R1 a b| + |R2 a b|) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (|R1 a b| + |R2 a b|)) (fun _ _ => by positivity) (Finset.mem_univ a))
  have p1 := (h1 a b x hx).trans (le_abs_self _)
  have p2 := (h2 a b x hx).trans (le_abs_self _)
  have q1 := abs_nonneg (R1 a b)
  have q2 := abs_nonneg (R2 a b)
  constructor <;> linarith

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.ReductionTheoryDef3 → FinitePartSetClopenCompact := by
  intro hb hc hom k _ _ _ n M C
  have Bs := hb k
  have Cm := hc k n
  have e : LocalZetaFunction.AdelicPrincipalCongruenceSet n M = (LocalZetaClassNonvanishing.TT Bs Cm M : Set (G k n)) := by
    ext y; exact (LocalZetaClassNonvanishing.mem_TT Bs Cm M y).symm
  have clo : IsClopen (LocalZetaFunction.AdelicPrincipalCongruenceSet n M) := e ▸ LocalZetaClassNonvanishing.TT_clopen Bs Cm M
  refine ⟨clo, fun hC hu => ?_⟩
  obtain ⟨R, hR⟩ := bd C hC hu
  have cv : Continuous fun y : G k n => MatrixZetaIntegrals.vec (glInfiniteComponent y).val :=
    continuous_pi fun i => (Units.continuous_val.comp Cm.cont.1).matrix_elem _ _
  refine ((hom k n).cpt R).of_isClosed_subset (clo.isClosed.inter (hC.isClosed.preimage cv)) ?_
  rintro y ⟨hy, hyC⟩ a b
  have r := hR _ hyC a b
  rw [mt_vec_cancel] at r
  have ko := fun v => (Cm.ko v (gv v y)).1 (hy v).1 a b
  have i1 : (glInfiniteComponent y).val a b = pinf (y.val a b) := rfl
  have i2 : ((glInfiniteComponent y).val)⁻¹ a b = pinf (y.inv a b) := by
    rw [← Matrix.coe_units_inv, ← map_inv]; rfl
  rw [i1, i2] at r
  exact ⟨⟨r.1, fun v => (ko v).1⟩, ⟨r.2, fun v => (ko v).2⟩⟩

end GeneralLinearForms.Proofs₂.MatrixOfVector
