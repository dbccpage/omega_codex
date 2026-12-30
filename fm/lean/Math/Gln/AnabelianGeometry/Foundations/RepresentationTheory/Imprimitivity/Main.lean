import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Imprimitivity.FixedSummands
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Imprimitivity.StabilizerRepresentation
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Imprimitivity.InductionFormula
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.ClassFunction
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.ImprimitivityStatement

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Module

theorem weightedEigenvalueCount_cosetSubspaceImage_eq_conj {k : Type} [Field k] {G : Type} [Group G] {m : ℕ}
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (K : Subgroup G) (W : Submodule k (Fin m → k))
    (N : ℕ) (t : k → ℂ) (g : G) (q : G ⧸ K) :
    WeightedEigenvalueCount N t (CosetSubspaceImage U W K q) (RepElementLinearEnd U g) =
      WeightedEigenvalueCount N t W (RepElementLinearEnd U ((Quotient.out q)⁻¹ * g * Quotient.out q)) := by
  set r := Quotient.out q with hr
  let e : (Fin m → k) ≃ₗ[k] (Fin m → k) :=
    LinearEquiv.ofLinear (RepElementLinearEnd U r) (RepElementLinearEnd U r⁻¹)
      (by rw [← Module.End.mul_eq_comp, ← repElementLinearEnd_mul, mul_inv_cancel, repElementLinearEnd_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← repElementLinearEnd_mul, inv_mul_cancel, repElementLinearEnd_one]; rfl)
  have hW : CosetSubspaceImage U W K q = W.map (e : (Fin m → k) →ₗ[k] (Fin m → k)) := rfl
  rw [hW]
  apply weightedEigenvalueCount_map_equiv
  intro v
  show RepElementLinearEnd U g (RepElementLinearEnd U r v) = RepElementLinearEnd U r (RepElementLinearEnd U (r⁻¹ * g * r) v)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← repElementLinearEnd_mul, ← repElementLinearEnd_mul]
  congr 2
  group

theorem imprimitiveEigenvalueSumInducedCoprime_holds : ImprimitiveEigenvalueSumInducedCoprime := by
  intro p _ k _ _ _ G _ _ m t U hp ht K W hS
  classical
  letI : Fintype G := Fintype.ofFinite G
  set N := Nat.card G with hNdef
  have hN : (N : k) ≠ 0 := fun h => hp ((CharP.cast_eq_zero_iff k p N).mp h)
  have hGN : ∀ g : G, g ^ N = 1 := fun g => pow_card_eq_one'
  have hK : ∀ κ : K, ∀ v ∈ W, RepElementLinearEnd U (κ : G) v ∈ W := by
    intro κ v hv
    have h1 : RepSubspaceImage U W (κ : G) = W := (hS.2.1 κ).mp κ.2
    rw [← h1]
    exact Submodule.mem_map_of_mem hv
  refine ⟨finrank k W, StabilizerMatrixRep U K W hK, fun g => ?_⟩
  have hAN : RepElementLinearEnd U g ^ N = 1 := by rw [← repElementLinearEnd_pow, hGN, repElementLinearEnd_one]
  have hL : tf t U g = WeightedEigenvalueCount N t ⊤ (RepElementLinearEnd U g) := by
    unfold tf
    rw [← Matrix.charpoly_toLin']
    exact sum_map_roots_charpoly_eq_weightedEigenvalueCount N hN _ hAN t
  rw [hL, weightedEigenvalueCount_top_eq_sum_fixed N hN t ht.1 ht.2 g (hGN g) (CosetSubspaceImage U W K) hS.2.2.2
    (iSup_cosetSubspaceImage_eq_top U K W hS) (RepElementLinearEnd U g) (repLinearMap_mem_cosetSubspaceImage_smul U K W hS g)]
  have hcl : ∀ a b : K, tf t (StabilizerMatrixRep U K W hK) (b⁻¹ * a * b) =
      tf t (StabilizerMatrixRep U K W hK) a := by
    intro a b
    have := LClass_holds k K (finrank k W) t (StabilizerMatrixRep U K W hK) b⁻¹ a
    rwa [inv_inv] at this
  rw [inducedClassFunction_eq_sum_cosets K _ hcl g, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  by_cases hq : g • q = q
  · have hm := (smul_quotient_eq_iff_conj_out_mem₂ K g q).mp hq
    rw [if_pos hq, dif_pos hm, tf_stabilizerMatrixRep_eq_weightedEigenvalueCount U K W N hN hGN t hK]
    exact weightedEigenvalueCount_cosetSubspaceImage_eq_conj U K W N t g q
  · have hm : ¬ ((Quotient.out q)⁻¹ * g * Quotient.out q ∈ K) :=
      fun h => hq ((smul_quotient_eq_iff_conj_out_mem₂ K g q).mpr h)
    rw [if_neg hq, dif_neg hm]

end GreenBrauerCharacters
end G
end PadicSections
