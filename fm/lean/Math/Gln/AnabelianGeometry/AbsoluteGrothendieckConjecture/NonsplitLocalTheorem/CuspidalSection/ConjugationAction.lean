import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.InertiaAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.Conjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def inertiaInclusion (G3 : Subgroup (padicAbsGaloisGroup p)) : InertiaOfOpenSubgroup p G3 →* G3 where
  toFun τ := ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), τ.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_subgroupInclusion (G3 : Subgroup (padicAbsGaloisGroup p)) : Continuous (inertiaInclusion p G3) :=
  Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem Cyc_map_eq_of_Cyc_eq {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : F →* F)
    (hφ : Continuous φ) {a b : F} (h : Cyc a = Cyc b) :
    Cyc (φ a) = Cyc (φ b) := by
  apply le_antisymm
  · apply AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_le_of_mem
    apply AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem φ hφ
    rw [← h]; exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self a
  · apply AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_le_of_mem
    apply AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem φ hφ
    rw [h]; exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self b

theorem exists_finset_conjCyc_of_conj [CompactSpace E] (π : E →* Γ) (hπ : Continuous π) (G3 : Subgroup (padicAbsGaloisGroup p))
    (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p))) (s : G3 →* E) (hs : ∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ)
    (H : Subgroup (padicAbsGaloisGroup p)) (hH : IsOpen (H : Set (padicAbsGaloisGroup p))) (c : π.ker)
    (hc : ∀ σ : G3, (σ : padicAbsGaloisGroup p) ∈ H → ConjCyc c (MulAut.conjNormal (s σ) c)) :
    ∃ S : Finset π.ker, ∀ (γ : E) (c' : π.ker), (c' : E) = γ * c * γ⁻¹ → ∃ z ∈ S, ConjCyc z c' := by
  classical
  let K : Subgroup E := (H ⊓ G3).comap (Γ.subtype.comp π)
  have hK : IsOpen (K : Set E) := by
    rw [Subgroup.coe_comap, Subgroup.coe_inf]
    exact (hH.inter hG3).preimage (show Continuous (Γ.subtype.comp π) from continuous_subtype_val.comp hπ)
  haveI : Finite (E ⧸ K) := Subgroup.quotient_finite_of_isOpen K hK
  haveI := Fintype.ofFinite (E ⧸ K)
  refine ⟨Finset.univ.image (fun q : E ⧸ K => (MulAut.conjNormal q.out c : π.ker)), fun γ c' hc' => ?_⟩
  set r : E := (QuotientGroup.mk γ : E ⧸ K).out with hr
  have hk : r⁻¹ * γ ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
  have hkK := Subgroup.mem_inf.1 (Subgroup.mem_comap.1 hk)
  let σ : G3 := ⟨((π (r⁻¹ * γ) : Γ) : padicAbsGaloisGroup p), hkK.2⟩
  obtain ⟨t, ht⟩ := hc σ hkK.1
  have hπσ : π (s σ) = π (r⁻¹ * γ) := Subtype.ext (hs σ)
  let f : π.ker := ⟨r⁻¹ * γ * (s σ)⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hπσ, mul_inv_cancel]⟩
  have hf : (f : E) = r⁻¹ * γ * (s σ)⁻¹ := rfl
  let ψ : π.ker →* π.ker := (MulAut.conjNormal (r * (f : E)) : MulAut π.ker).toMonoidHom
  have hψ : Continuous ψ := InertiaExtension.continuous_conjNormal_ker p π _
  have hψv : ∀ v : π.ker, ((ψ v : π.ker) : E) = r * (f : E) * v * (r * (f : E))⁻¹ :=
    fun v => MulAut.conjNormal_apply _ _
  let g : π.ker := MulAut.conjNormal r f
  have hg : (g : E) = r * (f : E) * r⁻¹ := MulAut.conjNormal_apply _ _
  refine ⟨MulAut.conjNormal r c, Finset.mem_image_of_mem _ (Finset.mem_univ _), ψ t * g, ?_⟩
  have e1 : c' = ψ (MulAut.conjNormal (s σ) c) := by
    apply Subtype.ext
    rw [hψv, MulAut.conjNormal_apply, hc', hf]
    group
  have e2 : ψ (t * c * t⁻¹) = ψ t * g * (MulAut.conjNormal r c) * (ψ t * g)⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hψv, hg, MulAut.conjNormal_apply]
    group
  rw [e1, Cyc_map_eq_of_Cyc_eq ψ hψ ht, e2]
end

end
end AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
