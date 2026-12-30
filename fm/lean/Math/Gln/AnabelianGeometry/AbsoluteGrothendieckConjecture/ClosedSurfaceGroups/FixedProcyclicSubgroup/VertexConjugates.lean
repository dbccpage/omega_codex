import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FixedProcyclicSubgroup.RestrictionAndNormalizers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.VertexGroupTransport

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def conjMapSubgroup (g : F) (D : Subgroup F) : Subgroup F := D.map (MulAut.conj g).toMonoidHom
def ht_cm (g : F) (D : Subgroup F) : D →* conjMapSubgroup g D := (MulAut.conj g).toMonoidHom.subgroupMap D

theorem ht_cm_coe (g : F) (D : Subgroup F) (d : D) : ((ht_cm g D d : conjMapSubgroup g D) : F) = g * d * g⁻¹ := rfl

theorem mem_conjMapSubgroup (g : F) (D : Subgroup F) (x : F) : x ∈ conjMapSubgroup g D ↔ g⁻¹ * x * g ∈ D := by
  unfold conjMapSubgroup
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

theorem ht_cm_bij (g : F) (D : Subgroup F) : Function.Bijective (ht_cm g D) :=
  ⟨fun _ _ h => Subtype.ext ((MulAut.conj g).injective (congrArg Subtype.val h)),
    MonoidHom.subgroupMap_surjective _ _⟩

theorem ht_c_cont (g : F) : Continuous (MulAut.conj g).toMonoidHom := by
  exact (continuous_const.mul continuous_id).mul continuous_const

theorem ht_cm_cont (g : F) (D : Subgroup F) : Continuous (ht_cm g D) :=
  ((ht_c_cont g).comp continuous_subtype_val).subtype_mk _

theorem markSys_conjMapSubgroup [CompactSpace F] [T2Space F] (g : F) (D : Subgroup F) (hD : IsClosed (D : Set F))
    {g' n' : ℕ} {α β : Fin g' → D} {y : Fin n' → D} (h : MarkSys p α β y) :
    IsClosed (conjMapSubgroup g D : Set F) ∧ MarkSys p (fun j => ht_cm g D (α j)) (fun j => ht_cm g D (β j))
      (fun c => ht_cm g D (y c)) :=
  markSys_subgroupMap p _ (ht_c_cont g) D hD (ht_cm_bij g D) h

theorem stable_conjMapSubgroup {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} (g : F) (D : Subgroup F)
    (h : OpenKeepsSubgroupUpToConj p ρ D) : OpenKeepsSubgroupUpToConj p ρ (conjMapSubgroup g D) := by
  obtain ⟨H, ho, hle, hk⟩ := h
  refine ⟨H, ho, hle, fun σ hσ => ?_⟩
  obtain ⟨f, hf⟩ := hk σ hσ
  refine ⟨g * f * (ρ σ g)⁻¹, fun d => ?_⟩
  rw [mem_conjMapSubgroup, mem_conjMapSubgroup, ← hf (g⁻¹ * d * g)]
  have e : g⁻¹ * (g * f * (ρ σ g)⁻¹ * ρ σ d * (g * f * (ρ σ g)⁻¹)⁻¹) * g =
      f * ρ σ (g⁻¹ * d * g) * f⁻¹ := by
    simp only [map_mul, map_inv]
    group
  rw [e]

theorem peripheral_conjMapSubgroup {k m : ℕ} (z : Fin k → F) (g : F) (D : Subgroup F) (y : Fin m → D)
    (h : Per D y (Cusp z)) : Per (conjMapSubgroup g D) (fun c => ht_cm g D (y c)) (Cusp z) := by
  intro d hd
  obtain ⟨d0, rfl⟩ := (ht_cm_bij g D).2 d
  have h1 : (d0 : F) ∈ Cusp z := by
    obtain ⟨c, t, ht⟩ := hd
    refine ⟨c, g⁻¹ * t, ?_⟩
    have h2 := conj_mem_cyc_conj_of_mem₂ g⁻¹ ht
    rw [ht_cm_coe, show g⁻¹ * (g * (d0 : F) * g⁻¹) * g⁻¹⁻¹ = d0 by group,
      show g⁻¹ * (t * z c * t⁻¹) * g⁻¹⁻¹ = g⁻¹ * t * z c * (g⁻¹ * t)⁻¹ by group] at h2
    exact h2
  obtain ⟨c, t, ht⟩ := h d0 h1
  refine ⟨c, ht_cm g D t, ?_⟩
  have h3 := grp_map_mem (ht_cm g D) (ht_cm_cont g D) ht
  simpa only [map_mul, map_inv] using h3

theorem cyc_conj_eq_cyc_conj_cusp {k m : ℕ} (z : Fin k → F) (g : F) (D : Subgroup F) (y : Fin m → D)
    (h : ∀ e, ∃ s u, Cyc (y e : F) = Cyc (u * z s * u⁻¹)) :
    ∀ e, ∃ s u, Cyc ((ht_cm g D (y e) : conjMapSubgroup g D) : F) = Cyc (u * z s * u⁻¹) := by
  intro e
  obtain ⟨s, u, hu⟩ := h e
  refine ⟨s, g * u, ?_⟩
  rw [ht_cm_coe, cyc_conj_eq_cyc_conj g hu,
    show g * (u * z s * u⁻¹) * g⁻¹ = g * u * z s * (g * u)⁻¹ by group]
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
