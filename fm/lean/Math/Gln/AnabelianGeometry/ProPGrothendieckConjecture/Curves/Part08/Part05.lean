import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.N
open Module Function IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
theorem lc_pi {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {L : Subfield F} (h : ∀ c : ℚ_[p], algebraMap (Qb p) F (algebraMap _ _ c) ∈ L) (π : (F ≃ₐ[L] F) → Qb p → Qb p)
    (o : ∀ (γ : F ≃ₐ[L] F) c, γ (algebraMap _ F c) = algebraMap _ F (π γ c)) : ∃ π' : (F ≃ₐ[L] F) →* padicAbsGaloisGroup p, π = fun γ => ⇑(π' γ) := by
  have i := (algebraMap (Qb p) F).injective
  let f : (F ≃ₐ[L] F) → Qb p ≃ₐ[ℚ_[p]] Qb p := fun γ => ⟨⟨π γ, π γ.symm, fun c => i (by rw [← o, ← o, γ.symm_apply_apply]), fun c => i (by rw [← o, ← o, γ.apply_symm_apply])⟩,
    fun a b => i (by simp only [← o, map_mul]), fun a b => i (by simp only [← o, map_add]), fun c => i ((o γ _).symm.trans (γ.commutes ⟨_, h c⟩))⟩
  exact ⟨.mk' f fun γ δ => AlgEquiv.ext fun c => i ((o _ c).symm.trans ((congrArg γ (o δ c)).trans (o γ _))), rfl⟩
set_option maxHeartbeats 800000 in
theorem lc_of (v0 : V0) (wa : WeilElementsDense) (j0 : J0) (j1 : J1) (lg : RepresentationAuxiliaryStatement) : M.LC := by
  intro p _ F _ _ _ L B₀ Y y ζ d m n θ π τ η p2 hL hY cv y0 yl z hθ pd dy sy n0 fr tc
  have o : ∀ (γ : F ≃ₐ[L] F) c, γ (algebraMap _ F c) = algebraMap _ F (π γ c) := fun γ => ((sy γ).1 0).1
  have hq : ∀ c : ℚ_[p], algebraMap (Qb p) F (algebraMap _ _ c) ∈ L := fun c => hL.ge (Subfield.subset_closure (Set.mem_union_right _ (Set.mem_range_self c)))
  refine (lc_pi hq π o).elim fun π' e => ?_
  subst e
  have cc : IsCyclicCovering (Y 0) π' d m := ⟨p2, ⟨B₀, hL⟩, cv, o, AlgEquiv.ext (congrFun pd), y, y0, hY, yl, ζ, z, dy⟩
  refine (v0 p F L _ π' d m cc).1.elim fun V h => h.elim fun _ h => h.elim fun _ h => h.elim fun ι h => h.elim fun g nw => ?_
  have r := j0 p F L _ π' d m cc V ι g nw Y θ τ η rfl hθ sy
  have a := lg p F L _ π' d m cc V ι g nw n n0 (r.1.trans_le (Nat.mul_le_mul_right _ fr)) (wa p F L _ π' d m cc n tc)
  exact ⟨r.2 a.1, j1 p F L _ π' d m cc V ι g nw Y θ τ η rfl hθ sy a.1 a.2⟩
end ProPGrothendieck.CurveTowers.N
