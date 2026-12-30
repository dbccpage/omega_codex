import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import Mathlib.FieldTheory.RatFunc.IntermediateField

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime]
variable (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem liftsDifferByInner_of_towerGaloisCorrespondence (hA : TowerGaloisCorrespondence k Q) : liftsDifferByInner p k Q a b := by
  intro T
  obtain ⟨hm, hV, -, -⟩ := hA T
  obtain ⟨n, _, _, _, -⟩ := T.curveCondition
  have h1 : Algebra.EssFiniteType k (RatFunc k) :=
    IntermediateField.fg_top_iff.1 ⟨{RatFunc.X}, by rw [Finset.coe_singleton]; exact RatFunc.adjoin_X⟩
  obtain ⟨B0, hB⟩ := IntermediateField.essFiniteType_iff.1
    (Algebra.EssFiniteType.comp k (RatFunc k) (fx k T.af ⊤))
  refine ⟨B0, hB, fun σ τ τ' κ κ' h h' => ?_⟩
  have e : ∀ z ∈ fx k T.af ⊤, τ' z = τ z := by
    intro z hz
    rw [← hB] at hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => rw [h.2.2 x hx, h'.2.2 x hx]
    | algebraMap x => rw [h.1, h'.1]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  obtain ⟨u, -, hu⟩ := (hV ⊤ (by simp)).2.2 (τ' * τ⁻¹) fun z hz => by
    obtain ⟨w, rfl⟩ := τ.surjective z
    have hw : w ∈ fx k T.af ⊤ := (hm _ _).2 fun d _ => τ.injective (by
      rw [h.2.1, (hm _ _).1 hz _ (Subgroup.mem_top _)])
    show τ' (τ.symm (τ w)) = τ w
    rw [τ.symm_apply_apply, e w hw]
  have hτ : τ' = T.af u * τ := by rw [← hu, inv_mul_cancel_right]
  have hκ : ∀ y, κ' y = u * κ y * u⁻¹ := fun y => by
    refine eq_mul_inv_of_mul_eq (T.inj (RingEquiv.ext fun z => ?_))
    obtain ⟨w, rfl⟩ := τ.surjective z
    have := h'.2.1 y w
    rw [hτ] at this
    rw [map_mul, map_mul]
    show T.af (κ' y) (T.af u (τ w)) = T.af u (T.af (κ y) (τ w))
    rw [← h.2.1]
    exact this.symm
  refine ⟨⟨u, hτ, hκ⟩, fun v => ?_⟩
  have hl : ∀ l : Q → ℤ_[p], IsHom p ⊤ l → (fun z => l (κ' z)) = fun z => l (κ z) := fun l hl => funext fun z => by
    have t := fun x y => hl.2 x (Subgroup.mem_top _) y (Subgroup.mem_top _)
    have h2 := t (u * κ z * u⁻¹) u
    rw [inv_mul_cancel_right, t, add_comm] at h2
    rw [hκ]
    exact (add_right_cancel h2).symm
  refine forall_congr' fun l => forall_congr' fun l' => forall_congr' fun h2 => forall_congr' fun h3 => ?_
  rw [hl l h2, hl l' h3]

end ProPGrothendieck
