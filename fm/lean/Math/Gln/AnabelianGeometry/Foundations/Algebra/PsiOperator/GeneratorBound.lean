import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusContraction.Main
import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.MultiplicationBound
import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.BaseCompatibility

noncomputable section

namespace PadicSections
namespace G
namespace PsiFd

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) {q : ℕ} [NeZero q]
  {Fs : Finset k} {Fb : Polynomial (Polynomial k)}

theorem psi_sum (hf : Facts om q Fs Fb) (κ : ℕ) (g : Fin q → LevelAdjoinRootRing om q κ Fs Fb) :
    PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ) (∑ i, g i) = ∑ i, PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ) (g i) := by
  have hT : ∀ x, PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ) x = PsiMultiplicationOperator om hf κ 1 x := fun x => by
    show _ = PsiSemilinearData.psi _ (1 * x); rw [one_mul]
  simp only [hT, map_sum]

theorem gen (hf : Facts om q Fs Fb) (κ : ℕ) (D0 : PsiSemilinearData.Dat (A0k om q κ Fs) q)
    (hpo : ∀ x, PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ) (AdjoinRoot.of _ x) = AdjoinRoot.of _ (PsiSemilinearData.psi D0 x))
    (C0 : ℕ) (hC0 : ∀ N, ∀ x ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N,
      PsiSemilinearData.psi D0 x ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) (N / q + C0))
    (l : ℕ) (u : Fin q → LevelAdjoinRootRing om q κ Fs Fb)
    (hu : ∑ i, (LevelFrobeniusLiftData om hf κ).si (u i) * (LevelFrobeniusLiftData om hf κ).y ^ (i : ℕ) = levelAdjoinedRoot om q κ Fs Fb ^ l)
    (cu : Fin q → ℕ) (hcu : ∀ i M, ∀ g ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) M,
      AdjoinRoot.of _ g * u i ∈ LevelAlgebraFiltration om q κ Fs Fb (M + cu i))
    (m : ℕ) (c : A0k om q κ Fs) (hc : c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) m) :
    PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ) (AdjoinRoot.of _ c * levelAdjoinedRoot om q κ Fs Fb ^ l) ∈
      LevelAlgebraFiltration om q κ Fs Fb (m / q + C0 + 1 + ∑ i, cu i) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [← hu, Finset.mul_sum, psi_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_left_comm, (PadicSections.G.SemilinearSection.semi_holds _ _ (LevelFrobeniusLiftData om hf κ) _ 0 (u i)).2]
  have hy : (LevelFrobeniusLiftData om hf κ).y ^ (i : ℕ) = AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (yA _ _ ^ (i : ℕ)) := by
    rw [map_pow]; rfl
  rw [hy, ← map_mul, hpo, mul_comm (u i)]
  have hm1 := hC0 _ _ (PsiFa.mul_mem hc (PsiFa.y_pow_mem (i : ℕ)))
  refine PsiFb.adjoinRoot_filtration_mono om q κ Fs Fb ?_ (hcu i _ _ hm1)
  have h1 : (m + (i : ℕ)) / q ≤ m / q + 1 := by
    calc (m + (i : ℕ)) / q ≤ (m + q) / q := Nat.div_le_div_right (by omega)
      _ = m / q + 1 := Nat.add_div_right m hqpos
  have h2 : cu i ≤ ∑ i, cu i :=
    Finset.single_le_sum (f := fun i => cu i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

end PsiFd
end G
end PadicSections
