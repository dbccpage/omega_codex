import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.Statement
noncomputable section
open Polynomial
namespace PadicSections.G.LocalCurveModels

theorem monicRootsInFiniteFreeAlgebra_holds : MonicRootsInFiniteFreeAlgebra := by
  intro R S _ _ r
  induction r with
  | zero =>
    intro P _
    refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, Fin.elim0, fun j => j.elim0, ?_⟩
    intro φ ξ _
    exact ⟨φ, by rw [Algebra.algebraMap_self, RingHom.comp_id], fun j => j.elim0⟩
  | succ r ih =>
    intro P hP
    obtain ⟨B', _, _, hfr, hfi, y', hy', hl'⟩ := ih (fun j => P j.castSucc) (fun j => hP _)
    set g : B'[X] := (P (Fin.last r)).map (algebraMap R B') with hg
    have hgm : g.Monic := (hP _).map _
    let pb := AdjoinRoot.powerBasis' hgm
    haveI : Module.Free B' (AdjoinRoot g) := Module.Free.of_basis pb.basis
    haveI : Module.Finite B' (AdjoinRoot g) := pb.finite
    refine ⟨AdjoinRoot g, inferInstance, inferInstance, Module.Free.trans (R := R) (S := B'),
      Module.Finite.trans B' (AdjoinRoot g),
      Fin.snoc (α := fun _ => AdjoinRoot g) (fun j => algebraMap B' (AdjoinRoot g) (y' j)) (AdjoinRoot.root g),
      ?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, IsScalarTower.algebraMap_eq R B' (AdjoinRoot g), ← eval₂_map]
        exact AdjoinRoot.eval₂_root g
      | cast j =>
        rw [Fin.snoc_castSucc, IsScalarTower.algebraMap_eq R B' (AdjoinRoot g), ← hom_eval₂, hy' j, map_zero]
    · intro φ ξ hξ
      obtain ⟨ψ', hψ', hψy⟩ := hl' φ (fun j => ξ j.castSucc) (fun j => hξ _)
      have hroot : g.eval₂ ψ' (ξ (Fin.last r)) = 0 := by
        rw [hg, eval₂_map, hψ', ← eval_map]; exact hξ _
      refine ⟨AdjoinRoot.lift ψ' (ξ (Fin.last r)) hroot, ?_, ?_⟩
      · rw [IsScalarTower.algebraMap_eq R B' (AdjoinRoot g), ← RingHom.comp_assoc]
        ext a
        simp only [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
        rw [← hψ']; rfl
      · intro j
        induction j using Fin.lastCases with
        | last => rw [Fin.snoc_last, AdjoinRoot.lift_root]
        | cast j =>
          rw [Fin.snoc_castSucc, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
          exact hψy j

end PadicSections.G.LocalCurveModels
