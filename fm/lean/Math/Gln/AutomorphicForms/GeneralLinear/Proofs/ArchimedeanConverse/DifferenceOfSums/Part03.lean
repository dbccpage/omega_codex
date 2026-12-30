import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GluingIndependence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DifferenceOfSumsThirdPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

theorem main : AdelicAnalysis.St_cmp → ContentFunctionRules → St_hk1 → GluingContentIndependence → HeckeEigenfunctionContentDifference → ContentDifferenceUnipotentInvariance := by
  intro hcmp hph hhk hslg hDx k _ _ m T M A u ϖ l hm hT hM fx g1 hu hϖ hl c c' y hN x t
  have C := hcmp k (m + 1)
  have h1 : 1 ≤ m := by omega
  have hKinv : ∀ κ ∈ KO u (m + 1), ∀ y, ContentDifference T M A c c' (y * finitePlaceEmbedding u κ) = ContentDifference T M A c c' y := by
    intro κ hκ y
    have a1 : glInfiniteComponent (finitePlaceEmbedding u κ : G k (m + 1)) = 1 := (C.jF u κ).1
    have a2 : ∀ v ∉ T, gv v (finitePlaceEmbedding u κ : G k (m + 1)) ∈ KO v (m + 1) := fun v _ => by
      by_cases hv : v = u
      · subst hv; rw [(C.jF _ κ).2.1]; exact hκ
      · rw [(C.jF u κ).2.2 v hv]; exact one_mem _
    unfold ContentDifference
    rw [(hph k m T M A h1 hT hM fx g1 c' y).2 _ a1 a2, (hph k m T M A h1 hT hM fx g1 c y).2 _ a1 a2]
  let S : Subgroup (GL (Fin (m + 1)) (u.adicCompletion k)) :=
    { carrier := {s | ∀ y, ContentDifference T M A c c' (y * finitePlaceEmbedding u s) = ContentDifference T M A c c' y}
      one_mem' := fun y => by rw [map_one, mul_one]
      mul_mem' := fun {a b} ha hb y => by rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha y => by
        have := ha (y * finitePlaceEmbedding u a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  have hKS : KO u (m + 1) ≤ S := fun κ hκ => hKinv κ hκ
  have hout : ∀ g : GL (Fin (m + 1)) (u.adicCompletion k), ∀ y, ContentDifference T M A c c' (y * finitePlaceEmbedding u ((g : _ ⧸ KO u (m + 1))).out) = ContentDifference T M A c c' (y * finitePlaceEmbedding u g) := by
    intro g y
    obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO u (m + 1)) g
    rw [hκ, map_mul, ← mul_assoc]
    exact hKinv κ.1 κ.2 _
  have hk := hhk k u (m + 1) ϖ hϖ (by omega)
  have hconj : ∀ κ ∈ KO u (m + 1), (blockScalarDiagonal 1 ϖ)⁻¹ * κ * blockScalarDiagonal 1 ϖ ∈ S := by
    intro κ hκ y
    have m1 := hk.2.2.1 κ hκ
    have m2 := hk.2.2.1 1 (one_mem _)
    have e := hDx k m T M A u ϖ l h1 hT hM fx g1 hu hϖ hl c c' (y * finitePlaceEmbedding u (blockScalarDiagonal 1 ϖ)⁻¹) hN _ m1 _ m2
    rw [hout, hout, one_mul] at e
    have e1 : y * finitePlaceEmbedding u ((blockScalarDiagonal 1 ϖ)⁻¹ * κ * blockScalarDiagonal 1 ϖ) = y * finitePlaceEmbedding u (blockScalarDiagonal 1 ϖ)⁻¹ * finitePlaceEmbedding u (κ * blockScalarDiagonal 1 ϖ) := by
      rw [mul_assoc y, ← map_mul, mul_assoc]
    have e2 : y * finitePlaceEmbedding u (blockScalarDiagonal 1 ϖ)⁻¹ * finitePlaceEmbedding u (blockScalarDiagonal 1 ϖ) = y := by
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    rw [e1, e, e2]
  exact hslg k u (m + 1) ϖ S (by omega) hϖ hKS hconj x t y

end GeneralLinearForms.Proofs₂.DifferenceOfSumsThirdPart
