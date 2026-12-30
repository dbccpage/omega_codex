import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.DualComplex
set_option autoImplicit false
open CategoryTheory groupCohomology
noncomputable section
namespace ArtinGaloisProofs.AcyclicResolution
open LocallySymmetricDeRham.KernelRepresentationShift

section
variable {Γ Γ' : Type} [Group Γ] [Group Γ'] (α : Γ' →* Γ)

theorem delta_nat {X1 : ShortComplex (Rep.{0} ℂ Γ)} {X2 : ShortComplex (Rep.{0} ℂ Γ')}
    (h1 : X1.ShortExact) (h2 : X2.ShortExact)
    (φ1 : Rep.res α X1.X₁ ⟶ X2.X₁) (φ2 : Rep.res α X1.X₂ ⟶ X2.X₂) (φ3 : Rep.res α X1.X₃ ⟶ X2.X₃)
    (c12 : ∀ x, φ2.hom (X1.f.hom x) = X2.f.hom (φ1.hom x))
    (c23 : ∀ x, φ3.hom (X1.g.hom x) = X2.g.hom (φ2.hom x)) (i : ℕ) (x : groupCohomology X1.X₃ i) :
    map α φ1 (i + 1) (δ h1 i (i + 1) rfl x) = δ h2 i (i + 1) rfl (map α φ3 i x) := by
  let Φ : X1.map (cochainsFunctor ℂ Γ) ⟶ X2.map (cochainsFunctor ℂ Γ') :=
    { τ₁ := cochainsMap α φ1
      τ₂ := cochainsMap α φ2
      τ₃ := cochainsMap α φ3
      comm₁₂ := by
        ext n y
        funext g
        exact (c12 _).symm
      comm₂₃ := by
        ext n y
        funext g
        exact (c23 _).symm }
  have := HomologicalComplex.HomologySequence.δ_naturality Φ (map_cochainsFunctor_shortExact h1)
    (map_cochainsFunctor_shortExact h2) i (i + 1) rfl
  exact ConcreteCategory.congr_hom this x

theorem map_H0Iso_inv_of_hom_eq {A : Rep.{0} ℂ Γ} {B : Rep.{0} ℂ Γ'} (φ : Rep.res α A ⟶ B) (m : A.ρ.invariants)
    (m' : B.ρ.invariants) (h : φ.hom m.1 = m'.1) : map α φ 0 ((H0Iso A).inv m) = (H0Iso B).inv m' := by
  apply (ModuleCat.mono_iff_injective (H0Iso B).hom).1 inferInstance
  apply (ModuleCat.mono_iff_injective (shortComplexH0 B).f).1 inferInstance
  have := map_H0Iso_hom_f_apply α φ ((H0Iso A).inv m)
  refine this.trans ?_
  simp only [Iso.inv_hom_id_apply]
  exact h

structure ResolutionHomAlong (Q : AcyclicResolution₂ ℂ Γ) (Q' : AcyclicResolution₂ ℂ Γ') where
  fM : Rep.res α Q.M ⟶ Q'.M
  f : ∀ k, Rep.res α (Q.X k) ⟶ Q'.X k
  comm : ∀ k (v : Q.X k), (f (k + 1)).hom ((Q.d k).hom v) = (Q'.d k).hom ((f k).hom v)
  comm_e : ∀ m : Q.M, (f 0).hom (Q.e.hom m) = Q'.e.hom (fM.hom m)

variable {α} {Q : AcyclicResolution₂ ℂ Γ} {Q' : AcyclicResolution₂ ℂ Γ'}

def ResolutionHomAlong.shiftM (F : ResolutionHomAlong α Q Q') : Rep.res α Q.shift.M ⟶ Q'.shift.M :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (LinearMap.codRestrict (kerSub (Q'.d 1)).toSubmodule
      ((F.f 1).hom.toLinearMap ∘ₗ (kerSub (Q.d 1)).toSubmodule.subtype) (fun w => by
        have hw : (Q.d 1).hom w.1 = 0 := w.2
        show (Q'.d 1).hom ((F.f 1).hom w.1) = 0
        rw [← F.comm, hw, map_zero]))
    (fun g w => Subtype.ext (Rep.hom_comm_apply (F.f 1) g w.1)))

theorem ResolutionHomAlong.shiftM_val (F : ResolutionHomAlong α Q Q') (w : Q.shift.M) :
    Q'.shift.e.hom (F.shiftM.hom w) = (F.f 1).hom (Q.shift.e.hom w) := rfl

theorem ResolutionHomAlong.shiftM_proj (F : ResolutionHomAlong α Q Q') (u : Q.X 0) :
    F.shiftM.hom (Q.proj.hom u) = Q'.proj.hom ((F.f 0).hom u) :=
  Q'.shift.inj (by rw [F.shiftM_val, Q.proj_apply, Q'.proj_apply, F.comm])

def ResolutionHomAlong.shift (F : ResolutionHomAlong α Q Q') : ResolutionHomAlong α Q.shift Q'.shift where
  fM := F.shiftM
  f k := F.f (k + 1)
  comm k v := F.comm (k + 1) v
  comm_e _ := rfl

theorem resolution_cl_naturality : ∀ (k : ℕ) (Q : AcyclicResolution₂ ℂ Γ) (Q' : AcyclicResolution₂ ℂ Γ') (F : ResolutionHomAlong α Q Q') (v : Q.X k), Q.IsClosedInvariant₂ k v →
    AcyclicResolution₂.cl k Q' ((F.f k).hom v) = map α F.fM k (AcyclicResolution₂.cl k Q v)
  | 0, Q, Q', F, v, hv => by
    obtain ⟨m, rfl⟩ := Q.exists_invariant_of_isClosedInvariant_zero v hv
    let m' : Q'.M.ρ.invariants := ⟨F.fM.hom m.1, fun γ => by
      rw [← Rep.hom_comm_apply]; exact congrArg F.fM.hom (m.2 (α γ))⟩
    show Q'.cl0 _ = map α F.fM 0 (Q.cl0 _)
    rw [F.comm_e, Q.class_zero_augmentation_eq_H0Iso_inv, map_H0Iso_inv_of_hom_eq α F.fM m m' rfl, ← Q'.class_zero_augmentation_eq_H0Iso_inv]
  | k + 1, Q, Q', F, v, hv => by
    have e := resolution_cl_naturality k Q.shift Q'.shift F.shift v hv
    have n := delta_nat α Q.resolutionShortComplex_shortExact Q'.resolutionShortComplex_shortExact F.fM (F.f 0) F.shiftM (fun m => F.comm_e m)
      (fun u => F.shiftM_proj u) k (AcyclicResolution₂.cl k Q.shift v)
    exact (congrArg (fun x => δ Q'.resolutionShortComplex_shortExact k (k + 1) rfl x) e).trans n.symm
end
end ArtinGaloisProofs.AcyclicResolution
