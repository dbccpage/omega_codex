import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.EdgeClassDual.HeisenbergRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap AbsoluteGrothendieck.ClosedSurfaceGroups MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem continuous_of_isHom_top {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) : Continuous l := by
  have h := hl.1
  rw [Subgroup.coe_top, continuousOn_univ] at h
  exact h

theorem isLocallyConstant_toZModPow_of_isHom₃ (n : ℕ) {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) :
    IsLocallyConstant fun x => PadicInt.toZModPow n (l x) :=
  (isLocallyConstant_toZModPow₄ p n).comp_continuous (continuous_of_isHom_top p hl)

theorem toZModPow_map_mul_of_isHom (n : ℕ) {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (x y : F) :
    PadicInt.toZModPow n (l (x * y)) = PadicInt.toZModPow n (l x) + PadicInt.toZModPow n (l y) := by
  rw [hl.2 x (Subgroup.mem_top x) y (Subgroup.mem_top y), map_add]

theorem locallyConstant_hom_eq_zero_of_generators {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hS : SurfSys p ⊤ g a b) (n : ℕ)
    (H : F → ZMod (p ^ n)) (hlc : IsLocallyConstant H) (hadd : ∀ x y, H (x * y) = H x + H y)
    (ha : ∀ j, H (a j) = 0) (hb : ∀ j, H (b j) = 0) (x : F) : H x = 0 := by
  have h1 : H 1 = 0 := by
    have := hadd 1 1; rw [mul_one] at this; exact left_eq_add.mp this
  let T : (⊤ : Subgroup F) →* Multiplicative (ZMod (p ^ n)) :=
    { toFun := fun y => Multiplicative.ofAdd (H y)
      map_one' := by simp [h1]
      map_mul' := fun y y' => by simp [hadd] }
  have hT : IsLocallyConstant T :=
    (hlc.comp_continuous continuous_subtype_val).comp Multiplicative.ofAdd
  have e := zmodHom_ext_of_isAbelianPPowerBasis p (gen_of_surf p hS) hT (IsLocallyConstant.const 1) (t' := 1) (fun i => by
    cases i with
    | inl j => show Multiplicative.ofAdd (H (a j)) = 1; rw [ha j]; rfl
    | inr j => show Multiplicative.ofAdd (H (b j)) = 1; rw [hb j]; rfl)
  have e2 : Multiplicative.ofAdd (H x) = Multiplicative.ofAdd 0 := DFunLike.congr_fun e ⟨x, Subgroup.mem_top x⟩
  exact Multiplicative.ofAdd.injective e2
end
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
