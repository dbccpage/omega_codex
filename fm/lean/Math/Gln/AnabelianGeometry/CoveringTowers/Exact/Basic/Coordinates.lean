import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.MagnusKernel
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Rigidity

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Tower.Profinite Function Matrix Topology

variable {p g : ℕ} {G : ProfiniteGrp.{0}} (Φ : Extension (SurfaceGroup p g) G)

def torelli : Subgroup Φ.group := centralizerModulo Φ.kernel (derived Φ.kernel 1)

instance torelli_normal : (torelli Φ).Normal := centralizerModulo_normal

theorem isClosed_torelli : IsClosed (torelli Φ : Set Φ.group) :=
  isClosed_centralizerModulo _ (isClosed_derived_kernel Φ 1)

instance compactSpace_torelli : CompactSpace (torelli Φ) := compactSpace_of_isClosed (isClosed_torelli Φ)

variable {Φ} in
theorem mem_torelli {e : Φ.group} : e ∈ torelli Φ ↔ layerAction Φ e = .id _ :=
  mem_centralizerModulo.trans (layerAction_eq_id_iff_commutator_mem Φ).symm

theorem kernel_le_torelli : Φ.kernel ≤ torelli Φ := fun _ h => mem_torelli.2 (layerAction_of_mem Φ h)

theorem magnusKernel_le_torelli : magnusKernel Φ (derived Φ.kernel 1) ≤ torelli Φ :=
  magnusKernel_le_centralizerModulo (isClosed_derived_kernel Φ 1)

variable [Fact p.Prime]

theorem rank_layer_kernel : IsFree.rank p (Layer Φ.kernel) = 2 * g := by
  simpa [two_mul] using (IsFree.isBasis p _).card_eq (isBasis_generator Φ)

section LiesOver

variable {Φ} {ρ : FullRepresentation p g G} (h : Φ.LiesOver ρ) {e e' : Φ.group}

include h

theorem exists_layerEquiv : ∃ b : Layer Φ.kernel ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]),
    ∀ e x, (b (layerAction Φ e x)).toAdd = ρ.hom (Φ.proj e) *ᵥ (b x).toAdd := by
  obtain ⟨f, hf, h⟩ := h
  have hs := Layer.lift_surjective hf
  let b := (isBasis_generator Φ).equiv.symm
  exact ⟨equivOfBijective (Layer.lift f) ⟨IsTopologicallyFG.injective_of_surjective_of_surjective _ hs
    (b : Multiplicative (Fin g ⊕ Fin g → ℤ_[p]) →ₜ* Layer Φ.kernel) b.surjective, hs⟩,
    fun e => (Layer.mk_surjective _).forall.2 (h e)⟩

def layerEquiv : Layer Φ.kernel ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]) := (exists_layerEquiv h).choose

theorem layerEquiv_layerAction (e : Φ.group) (x : Layer Φ.kernel) :
    (layerEquiv h (layerAction Φ e x)).toAdd = ρ.hom (Φ.proj e) *ᵥ (layerEquiv h x).toAdd :=
  (exists_layerEquiv h).choose_spec e x

theorem layerAction_eq_matrixHom (e : Φ.group) :
    layerAction Φ e = Iwasawa.matrixHom (layerEquiv h) (ρ.hom (Φ.proj e)) :=
  (Iwasawa.matrixHom_eq _ (layerEquiv_layerAction h e)).symm

theorem layerAction_eq_iff :
    layerAction Φ e = layerAction Φ e' ↔ ρ.hom (Φ.proj e) = ρ.hom (Φ.proj e') := by
  refine ⟨fun he => Matrix.ext_iff_mulVec.2 fun v => ?_, fun he => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, (layerEquiv h x).toAdd = v := (layerEquiv h).surjective (.ofAdd v)
    rw [← layerEquiv_layerAction, he, layerEquiv_layerAction]
  · rw [layerAction_eq_matrixHom h, he, ← layerAction_eq_matrixHom]

theorem layerAction_eq_id_iff : layerAction Φ e = .id _ ↔ ρ.hom (Φ.proj e) = 1 := by
  rw [← layerAction_one, layerAction_eq_iff h, map_one, map_one]

theorem mem_torelli_iff_hom_eq_one : e ∈ torelli Φ ↔ ρ.hom (Φ.proj e) = 1 :=
  mem_torelli.trans (layerAction_eq_id_iff h)

theorem torelli_eq_ker : torelli Φ = (ρ.hom.comp Φ.proj).toMonoidHom.ker :=
  Subgroup.ext fun _ => mem_torelli_iff_hom_eq_one h

theorem eq_one_of_layerAction_pow_eq (he : IsGeneral ρ (Φ.proj e)) {j : ℕ} (hj : 0 < j)
    {x : Layer Φ.kernel} (hx : layerAction Φ (e ^ j) x = x) : x = 1 := by
  refine (layerEquiv h).map_eq_one_iff.1
    (eq_zero_of_mulVec_eq_zero (v := (layerEquiv h x).toAdd) (he j hj).1 ?_)
  rw [sub_mulVec, one_mulVec, ← map_pow, ← map_pow, ← layerEquiv_layerAction, hx, sub_self]

end LiesOver

end MainClauses.AnabelianReciprocity.Tower.Exact
