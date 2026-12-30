import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.ConstantAutomorphismLifts

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}

theorem S4AlgP2_inj (C : KCurve Om F f) :
    Function.Injective ((aeval C.x : Om[X] →ₐ[Om] F) : Om[X] →+* F) :=
  (transcendental_iff_injective).1 C.tr

def S4AlgP2_i (C : KCurve Om F f) : RatFunc Om →+* F := IsFractionRing.lift (S4AlgP2_inj C)

theorem S4AlgP2_i_alg (C : KCurve Om F f) (a : Om[X]) :
    S4AlgP2_i C (algebraMap Om[X] (RatFunc Om) a) = aeval C.x a :=
  IsFractionRing.lift_algebraMap _ _

section
variable [Fact (Irreducible (HyperellipticDefiningPoly f))]

def S4AlgP2_Phi (C : KCurve Om F f) : AdjoinRoot (HyperellipticDefiningPoly f) →+* F :=
  AdjoinRoot.lift (S4AlgP2_i C) C.y (by
    simp only [HyperellipticDefiningPoly, eval₂_sub, eval₂_X_pow, eval₂_C, S4AlgP2_i_alg, C.eq, sub_self])

theorem S4AlgP2_Phi_of (C : KCurve Om F f) (r : RatFunc Om) :
    S4AlgP2_Phi C (AdjoinRoot.of _ r) = S4AlgP2_i C r :=
  AdjoinRoot.lift_of _

theorem S4AlgP2_Phi_const (C : KCurve Om F f) (c : Om) :
    S4AlgP2_Phi C (algebraMap Om (AdjoinRoot (HyperellipticDefiningPoly f)) c) = algebraMap Om F c := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, S4AlgP2_Phi_of,
    IsScalarTower.algebraMap_apply Om Om[X] (RatFunc Om), S4AlgP2_i_alg]
  simp

theorem S4AlgP2_Phi_x (C : KCurve Om F f) : S4AlgP2_Phi C (HyperellipticCoordX f) = C.x := by
  rw [HyperellipticCoordX, AdjoinRoot.algebraMap_eq, S4AlgP2_Phi_of, ← RatFunc.algebraMap_X, S4AlgP2_i_alg,
    aeval_X]

theorem S4AlgP2_Phi_y (C : KCurve Om F f) : S4AlgP2_Phi C (HyperellipticCoordY f) = C.y :=
  AdjoinRoot.lift_root _

def AdjoinRootToFunctionFieldAlgHom (C : KCurve Om F f) : AdjoinRoot (HyperellipticDefiningPoly f) →ₐ[Om] F :=
  { S4AlgP2_Phi C with commutes' := S4AlgP2_Phi_const C }

theorem S4AlgP2_bij (C : KCurve Om F f) : Function.Bijective (AdjoinRootToFunctionFieldAlgHom C) := by
  refine ⟨(S4AlgP2_Phi C).injective, ?_⟩
  have h : IntermediateField.adjoin Om ({C.x, C.y} : Set F) ≤ (AdjoinRootToFunctionFieldAlgHom C).fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact ⟨HyperellipticCoordX f, S4AlgP2_Phi_x C⟩
    · exact ⟨HyperellipticCoordY f, S4AlgP2_Phi_y C⟩
  rw [C.gen] at h
  intro z
  exact h (IntermediateField.mem_top)

def S4AlgP2_Psi (C : KCurve Om F f) : AdjoinRoot (HyperellipticDefiningPoly f) ≃ₐ[Om] F :=
  AlgEquiv.ofBijective (AdjoinRootToFunctionFieldAlgHom C) (S4AlgP2_bij C)

theorem S4AlgP2_Psi_apply (C : KCurve Om F f) (z : AdjoinRoot (HyperellipticDefiningPoly f)) :
    S4AlgP2_Psi C z = S4AlgP2_Phi C z := rfl

def S4AlgP2_s (C : KCurve Om F f) (σ : Om ≃+* Om) (hσ : f.map (σ : Om →+* Om) = f) : F ≃+* F :=
  (S4AlgP2_Psi C).toRingEquiv.symm.trans ((HyperellipticLiftEquiv f σ hσ).trans (S4AlgP2_Psi C).toRingEquiv)

theorem S4AlgP2_s_lifts (C : KCurve Om F f) (σ : Om ≃+* Om) (hσ : f.map (σ : Om →+* Om) = f) :
    C.Lifts σ (S4AlgP2_s C σ hσ) := by
  have hL := hyperellipticLiftEquiv_lifts f σ hσ
  have hsx : (S4AlgP2_Psi C).symm C.x = HyperellipticCoordX f := by
    rw [AlgEquiv.symm_apply_eq, S4AlgP2_Psi_apply, S4AlgP2_Phi_x]
  have hsy : (S4AlgP2_Psi C).symm C.y = HyperellipticCoordY f := by
    rw [AlgEquiv.symm_apply_eq, S4AlgP2_Psi_apply, S4AlgP2_Phi_y]
  refine ⟨fun c => ?_, ?_, ?_⟩
  · show S4AlgP2_Psi C (HyperellipticLiftEquiv f σ hσ ((S4AlgP2_Psi C).symm (algebraMap Om F c))) = _
    rw [AlgEquiv.commutes, hL.1 c, AlgEquiv.commutes]
  · show S4AlgP2_Psi C (HyperellipticLiftEquiv f σ hσ ((S4AlgP2_Psi C).symm C.x)) = _
    rw [hsx]
    have := hL.2.1
    change HyperellipticLiftEquiv f σ hσ (HyperellipticCoordX f) = HyperellipticCoordX f at this
    rw [this, S4AlgP2_Psi_apply, S4AlgP2_Phi_x]
  · show S4AlgP2_Psi C (HyperellipticLiftEquiv f σ hσ ((S4AlgP2_Psi C).symm C.y)) = _
    rw [hsy]
    have := hL.2.2
    change HyperellipticLiftEquiv f σ hσ (HyperellipticCoordY f) = HyperellipticCoordY f at this
    rw [this, S4AlgP2_Psi_apply, S4AlgP2_Phi_y]

end

theorem S4AlgP2_lift (C : KCurve Om F f) (hf : Squarefree f) (hd : 0 < f.natDegree)
    (σ : Om ≃+* Om) (hσ : f.map (σ : Om →+* Om) = f) : ∃ s : B.ConstantPreservingAut₃ Om F, C.Lifts σ s.σ := by
  haveI : Fact (Irreducible (HyperellipticDefiningPoly f)) := ⟨irr_of_squarefree hf hd⟩
  have hl := S4AlgP2_s_lifts C σ hσ
  refine ⟨⟨S4AlgP2_s C σ hσ, fun c => ⟨σ c, hl.1 c⟩, fun c => ⟨σ.symm c, ?_⟩⟩, hl⟩
  rw [RingEquiv.symm_apply_eq, hl.1, RingEquiv.apply_symm_apply]

end K
end PadicSections

end
