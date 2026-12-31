import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.SectionAction

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {F1 : Type} [Group F1] {KK : Type} [Field KK] [Algebra (Qb p) KK]
  {af : F1 →* RingAut KK} {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {pr : D →* padicAbsGaloisGroup p} {Φ : D →* RingAut KK}

theorem tr_D0 (hAr : IsArithmeticSemilinearAction p af pr Φ) (B : Finset KK) :
    ∃ G2 : Subgroup (padicAbsGaloisGroup p), IsOpen (G2 : Set (padicAbsGaloisGroup p)) ∧
      ∀ τ ∈ G2, ∃ d : D, pr d = τ ∧ ∀ z ∈ B, Φ d z = z := by
  let D0 : Subgroup D :=
    { carrier := {d | ∀ z ∈ B, Φ d z = z}
      mul_mem' := fun {u v} hu hv z hz => by
        show (Φ (u * v)) z = z
        rw [map_mul]
        change Φ u (Φ v z) = z
        rw [hv z hz, hu z hz]
      one_mem' := fun z _ => by rw [map_one]; rfl
      inv_mem' := fun {u} hu z hz => by
        show (Φ u⁻¹) z = z
        rw [map_inv]
        change (Φ u).symm z = z
        rw [RingEquiv.symm_apply_eq, hu z hz] }
  have hD0 : IsOpen (D0 : Set D) := by
    have : (D0 : Set D) = ⋂ z ∈ B, {d : D | Φ d z = z} := by
      ext d
      simp only [Set.mem_iInter]
      rfl
    rw [this]
    exact isOpen_biInter_finset fun z _ => hAr.2.2.2.1 z
  have hcl : IsClosed ((D0.map pr : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_map]
    exact ((D0.isClosed_of_isOpen hD0).isCompact.image hAr.1).isClosed
  have : Finite (D ⧸ D0) := Subgroup.quotient_finite_of_isOpen D0 hD0
  have : D0.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (D0 ⊔ pr.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  have : Finite (padicAbsGaloisGroup p ⧸ pr.range) := Subgroup.quotient_finite_of_isOpen pr.range hAr.2.1
  have : pr.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (D0.map pr).FiniteIndex := ⟨by
    rw [Subgroup.index_map]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  refine ⟨D0.map pr, Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl, fun τ hτ => ?_⟩
  obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.1 hτ
  exact ⟨d, rfl, hd⟩

theorem exists_inner_of_projection_eq {κ : D →* MulAut F1} (hAr : IsArithmeticSemilinearAction p af pr Φ)
    (hκ : ∀ (d : D) (f : F1), Φ d * af f * (Φ d)⁻¹ = af (κ d f)) (hi : Function.Injective af)
    (d1 d : D) (h : pr d1 = pr d) : ∃ v : F1, ∀ y : F1, κ d1 y = v * κ d y * v⁻¹ := by
  obtain ⟨f1, hf1⟩ := hAr.2.2.2.2.2 (d1⁻¹ * d) (by rw [map_mul, map_inv, h, inv_mul_cancel])
  have e : ∀ y : F1, κ (d1⁻¹ * d) y = f1 * y * f1⁻¹ := fun y => hi (by
    rw [← hκ, hf1, map_mul, map_mul, map_inv])
  refine ⟨(κ d1 f1)⁻¹, fun y => ?_⟩
  have e2 : κ d y = κ d1 (κ (d1⁻¹ * d) y) := by
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left]
  rw [e2, e, map_mul, map_mul, map_inv]
  group

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
