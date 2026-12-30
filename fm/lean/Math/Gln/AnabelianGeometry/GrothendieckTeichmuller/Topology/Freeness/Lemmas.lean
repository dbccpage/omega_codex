import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part04

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem galoisActionStatement6_holds : galoisActionStatement6 := by
  intro hCov _hNO X Γ _ _ _ _ _ ρ hN
  let k : PathGroupoidUniversalGroup X →* Equiv.Perm Γ := (MulAction.toPermHom Γ Γ).comp (ρ.toMonoidHom.comp Hat.of)
  obtain ⟨Y, tY, p, c, hcov, hbij, hk⟩ := hCov X Γ k ((_hNO X hN).1)
  let f : Y ≃ X × Γ := Equiv.ofBijective _ hbij
  refine ⟨Y, tY, p, f.symm, ⟨hcov, fun x => ?_⟩, fun w => ?_, ?_⟩
  · refine Set.Finite.of_finite_image (f := c) (Set.toFinite _) ?_
    intro y hy y' hy' h
    apply hbij.1
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy hy'
    exact Prod.ext (hy.trans hy'.symm) h
  · exact congrArg Prod.fst (f.apply_symm_apply w)
  · rintro x y a b g ⟨h, hh, rfl⟩
    have hr : c (f.symm (x, a)) = a := congrArg Prod.snd (f.apply_symm_apply (x, a))
    have hs : c (f.symm (y, b)) = b := congrArg Prod.snd (f.apply_symm_apply (y, b))
    rw [← hr, ← hs]
    have hS : IsClosed {h : G Y | c (f.symm (y, b)) = ρ (profinitePathMap p h) * c (f.symm (x, a))} :=
      isClosed_eq continuous_const
        ((ρ.continuous.comp (profinitePathMap p).continuous).mul continuous_const)
    exact P.ind hS (fun q => (by
      have h1 := hk _ _ (discretePathClass q) ⟨q, rfl⟩
      have h2 : profinitePathMap p (cls q) = Hat.of (umap p (discretePathClass q)) := by
        rw [profinitePathMap, cls, Hat.lift_of]; rfl
      show _ = _
      rw [h2, ← h1]; rfl)) hh

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
