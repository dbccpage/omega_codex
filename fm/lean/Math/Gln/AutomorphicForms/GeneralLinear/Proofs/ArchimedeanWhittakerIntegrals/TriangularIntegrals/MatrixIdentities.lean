import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.BlockEntryIdentity

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularMatrixIdentities
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

theorem main : St_v1 := by
  intro 𝕜 _ n r h t z b' y Y' ht hb
  have j0 : ∀ z : Fin r → 𝕜, jt t z b' (dgT 0) = t := fun z => by simp [jt, dgT]
  have js : ∀ (z : Fin r → 𝕜) (i : Fin r), jt t z b' (dgT i.succ) = b' (dgT i) := fun z i => by simp [jt, dgT]
  have jd : ∀ (z : Fin r → 𝕜) (i : Fin (r + 1)), jt t z b' (dgT i) ≠ 0 := by
    intro z i
    induction i using Fin.cases with
    | zero => rw [j0]; exact ht
    | succ i => rw [js]; exact hb i
  set z0 : Fin n := ⟨0, by omega⟩ with hz0
  have hz : ∀ a : Fin n, a = z0 ↔ a.val = 0 := fun a => by rw [hz0, Fin.ext_iff]
  set S : GL (Fin n) 𝕜 := sg n with hS
  set B : GL (Fin n) 𝕜 := up (by omega) (ArchimedeanWhittakerIntegrals.lw b') with hB
  set D : GL (Fin n) 𝕜 := S⁻¹ * B * S with hD
  set U : GL (Fin n) 𝕜 := uj r t y with hU
  clear_value S B D U
  have hBv : ∀ a b : Fin n, B.val a b = upF r (fun a c => bN b' c a) a.val b.val := fun a b => by
    rw [hB]; exact up_val _ _ (fun a c => bN b' c a) (lowerTriangular_val_apply b' hb) a b
  have hDv : ∀ a b : Fin n, D.val a b = upF r (fun a c => bN b' c a) (pr n a.val) (pr n b.val) := fun a b => by
    rw [hD, hS, conj, hBv, rot_symm, rot_symm]
  have hUv : ∀ a b : Fin n, U.val a b = ujF r t (zN y) a.val b.val := fun a b => by rw [hU]; exact uj_val_eq_ujF t ht y a b
  have hU1 : ∀ k b : Fin n, k ≠ z0 → U.val k b = if k = b then 1 else 0 := fun k b hk => by
    rw [hUv, ujF, if_neg (fun hh => hk ((hz k).mpr hh))]; simp only [Fin.ext_iff]
  refine ⟨?_, ?_, ?_, j0 z, js z⟩
  · refine Units.ext ?_
    ext a b
    rw [up_val _ _ (fun a c => bN (jt t z b') c a) (lowerTriangular_val_apply _ (jd z)) a b, Units.val_mul, mul_col _ _ z0 (fun a k hk => by
      rw [cj_val_apply t ht, cjF, if_neg (fun hh => hk ((hz k).mpr hh))]; simp only [Fin.ext_iff]), cj_val_apply t ht, hDv, hDv]
    simp only [hz]
    exact n1 h t z b' a.val b.val a.isLt b.isLt
  · have hc : U * D = D * U := by
      refine Units.ext ?_
      ext a b
      rw [Units.val_mul, Units.val_mul, mul_row _ _ z0 hU1, hDv, hDv, hUv]
      simp only [hz]
      rw [← n2b h _ _ a.val b.val a.isLt b.isLt]
      by_cases a0 : a = z0
      · rw [if_pos ((hz a).mp a0), Matrix.mul_apply, a0]
        have : ∀ k : Fin n, U.val z0 k * D.val k b = if k = b then U.val z0 b else 0 := by
          intro k
          rw [hUv, hDv, n2a h _ _ _ k.val b.val k.isLt b.isLt]
          by_cases hk : k = b
          · subst hk; simp [hUv]; rfl
          · rw [if_neg hk, if_neg (fun hh => hk (Fin.ext hh)), mul_zero]
        simp only [this]
        rw [Finset.sum_ite_eq' Finset.univ b, if_pos (Finset.mem_univ b), hUv]
      · rw [if_neg (fun hh => a0 ((hz a).mpr hh)), Matrix.mul_apply]
        simp only [hU1 a _ a0]
        simp [hDv]
    have hSD : B * S = S * D := by rw [hD]; group
    calc S * U * D = S * (U * D) := mul_assoc _ _ _
      _ = S * D * U := by rw [hc, mul_assoc]
      _ = B * (S * U) := by rw [← hSD, mul_assoc]
  · have key : S⁻¹ * hY (ArchimedeanWhittakerIntegrals.lw b') Y' * S * U = hY (ArchimedeanWhittakerIntegrals.lw (jt t (zc h t Y') b')) (yy h y Y') := by
      refine Units.ext ?_
      ext a b
      rw [Units.val_mul, mul_row _ _ z0 hU1, hS, conj, conj, hY_val_eq_hYF (by omega) _ (fun a c => bN b' c a) (lowerTriangular_val_apply b' hb), hY_val_eq_hYF (by omega) _ (fun a c => bN b' c a) (lowerTriangular_val_apply b' hb),
        hY_val_eq_hYF (by omega) _ (fun a c => bN (jt t (zc h t Y') b') c a) (lowerTriangular_val_apply _ (jd _)), hUv, rot_symm, rot_symm, rot_symm]
      simp only [hz]
      exact n3 h t b' y Y' a.val b.val a.isLt b.isLt
    rw [← key, pow_succ]
    group

end GeneralLinearForms.Proofs₂.TriangularMatrixIdentities
