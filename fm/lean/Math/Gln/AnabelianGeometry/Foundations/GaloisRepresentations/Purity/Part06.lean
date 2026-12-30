import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Purity.SymmetricPowerTraces
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ExteriorPowerEigenvalues.Main
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardRoots SymmetricPowerTraces
theorem purity_lemma_two_holds : ExistsPowerRepresentations := by
  intro ka K _ _ _ _ l _ sq r _ _ _ σ k
  obtain ⟨E, fE, hE⟩ := σ.fin
  have c := fun i j => σ.cont.matrix_elem i j
  constructor
  · obtain ⟨m, Λ, P, h⟩ := exteriorPower_statement_holds (LadicAlgebraicClosure₂ l) (Fin r) k
    have q : ∀ p : MvPolynomial (Fin r × Fin r) ℤ, (Continuous fun g => MvPolynomial.aeval (fun x : Fin r × Fin r => (σ.ρ g).val x.1 x.2) p) ∧
        ∀ g, MvPolynomial.aeval (fun x : Fin r × Fin r => (σ.ρ g).val x.1 x.2) p ∈ E := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => simp only [MvPolynomial.aeval_C]; exact ⟨continuous_const, fun _ => by simp⟩
      | add p q a b => simp only [map_add]; exact ⟨a.1.add b.1, fun g => add_mem (a.2 g) (b.2 g)⟩
      | mul_X p x a => simp only [map_mul, MvPolynomial.aeval_X]; exact ⟨a.1.mul (c _ _), fun g => mul_mem (a.2 g) (hE _ _ _)⟩
    refine ⟨m, ⟨(Units.map Λ).comp σ.ρ, continuous_matrix fun i j => (q (P i j)).1.congr fun g => ((h _).1 i j).symm,
      E, fE, fun g i j => (congrArg (· ∈ E) ((h (σ.ρ g).val).1 i j)).mpr ((q (P i j)).2 g)⟩, fun g => ⟨fun e => ?_, (h _).2⟩⟩
    simp [e]
  · let e := Fintype.equivFin (Sym (Fin r) k)
    let L := (Matrix.reindexAlgEquiv (LadicAlgebraicClosure₂ l) (LadicAlgebraicClosure₂ l) e).toRingEquiv.toMonoidHom.comp (MatrixSymmetricPowerHom k)
    have hL : ∀ M i j, L M i j = MatrixSymmetricPowerHom k M (e.symm i) (e.symm j) := fun _ _ _ => rfl
    refine ⟨_, ⟨(Units.map L).comp σ.ρ, continuous_matrix fun i j => ?_, E, fE, fun g i j => ?_⟩, fun g => ⟨fun e => by simp [e], ?_⟩⟩
    · change Continuous fun g => L (σ.ρ g).val i j
      simp only [hL, sy_apply]
      refine continuous_finsetSum _ fun f _ => ?_
      split_ifs
      · exact continuous_finsetProd _ fun a _ => c _ _
      · exact continuous_const
    · change L (σ.ρ g).val i j ∈ E
      rw [hL, sy_apply]
      refine sum_mem fun f _ => ?_
      split_ifs
      · exact prod_mem fun a _ => hE _ _ _
      · exact zero_mem _
    · refine roots_of _ _ ((trace_sy_pow_eq_sum_sym_roots _).1 (nz _)) fun n _ => ?_
      rw [← (trace_sy_pow_eq_sum_sym_roots _).2, ← map_pow]
      change (L (σ.ρ (g ^ n)).val).trace = _
      rw [map_pow σ.ρ, Units.val_pow_eq_pow_val]
      exact e.symm.sum_comp fun a => MatrixSymmetricPowerHom k _ a a
end PadicSections.G.PurityGeneralLinear
