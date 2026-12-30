import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.CuspPlacesPreserved

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {E : Type} [Group E] {KK L : Type} [Field KK] [Field L]

def trΦ (θ : KK ≃+* L) (ac : E →* RingAut KK) : E →* RingAut L where
  toFun e := θ.symm.trans ((ac e : KK ≃+* KK).trans θ)
  map_one' := RingEquiv.ext fun z => by
    show θ (ac 1 (θ.symm z)) = z
    rw [map_one]
    exact θ.apply_symm_apply z
  map_mul' e f := RingEquiv.ext fun z => by
    show θ (ac (e * f) (θ.symm z)) = θ (ac e (θ.symm (θ (ac f (θ.symm z)))))
    rw [RingEquiv.symm_apply_apply, map_mul]
    rfl

theorem trΦ_apply (θ : KK ≃+* L) (ac : E →* RingAut KK) (e : E) (z : L) :
    trΦ θ ac e z = θ (ac e (θ.symm z)) := rfl

def trFix (Φ : E →* RingAut L) : Subfield L where
  carrier := {z | ∀ e : E, Φ e z = z}
  mul_mem' {u v} hu hv e := (map_mul (Φ e) u v).trans (by rw [hu e, hv e])
  one_mem' e := map_one (Φ e)
  add_mem' {u v} hu hv e := (map_add (Φ e) u v).trans (by rw [hu e, hv e])
  zero_mem' e := map_zero (Φ e)
  neg_mem' {u} hu e := (map_neg (Φ e) u).trans (by rw [hu e])
  inv_mem' u hu e := (map_inv₀ (Φ e) u).trans (by rw [hu e])

theorem tr_artin [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {Φ : E →* RingAut L}
    (hO : ∀ z : L, IsOpen {e : E | Φ e z = z}) (T : RingAut L) (hT : ∀ z : L, (∀ e : E, Φ e z = z) → T z = z) :
    ∃ e : E, Φ e = T := by
  let δ : L ≃ₐ[trFix Φ] L := AlgEquiv.ofRingEquiv (f := T) fun m => hT m.1 m.2
  obtain ⟨e, he⟩ := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_group_element_eq_algEquiv (M := trFix Φ) (af := Φ) hO (fun z h => ⟨⟨z, h⟩, rfl⟩)
    (fun f m => m.2 f) δ
  exact ⟨e, RingEquiv.ext he⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
