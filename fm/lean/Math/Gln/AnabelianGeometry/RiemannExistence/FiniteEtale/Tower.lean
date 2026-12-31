import Gln.AnabelianGeometry.RiemannExistence.FiniteEtale.Statement

noncomputable section

namespace NonPolarizableAndCovers

theorem tow_intElem_trans {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
    (g : R →+* A) (hg : ∀ a, g.IsIntegralElem a) (f : A →+* T) (x : T)
    (hx : f.IsIntegralElem x) : (f.comp g).IsIntegralElem x := by
  let _ : Algebra R A := g.toAlgebra
  let _ : Algebra A T := f.toAlgebra
  let _ : Algebra R T := (f.comp g).toAlgebra
  have : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral R A := ⟨hg⟩
  exact isIntegral_trans (R := R) (A := A) x hx

theorem tow_etale_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (hf : f.Etale) (hg : g.Etale) : (g.comp f).Etale := by
  let _ : Algebra R S := f.toAlgebra
  let _ : Algebra S T := g.toAlgebra
  let _ : Algebra R T := (g.comp f).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.Etale R S := hf
  have : Algebra.Etale S T := hg
  exact Algebra.Etale.comp R S T

def tow_ptsMap {C D : Type} [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D]
    (e : C ≃ₐ[ℂ] D) (φ : Pts C) : Pts D :=
  (φ.hom.comp (e.symm : D →ₐ[ℂ] C) : D →ₐ[ℂ] ℂ)

theorem tow_continuous_ptsMap {C D : Type} [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D]
    (e : C ≃ₐ[ℂ] D) : Continuous (tow_ptsMap e) :=
  continuous_induced_rng.2 (continuous_pi fun b => Pts.continuous_eval (e.symm b))

def tow_ptsHomeo {C D : Type} [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D]
    (e : C ≃ₐ[ℂ] D) : Pts C ≃ₜ Pts D where
  toFun := tow_ptsMap e
  invFun := tow_ptsMap e.symm
  left_inv φ := AlgHom.ext fun c => by
    change φ.hom (e.symm (e.symm.symm c)) = φ.hom c
    simp
  right_inv ψ := AlgHom.ext fun c => by
    change ψ.hom (e.symm.symm (e.symm c)) = ψ.hom c
    simp
  continuous_toFun := tow_continuous_ptsMap e
  continuous_invFun := tow_continuous_ptsMap e.symm

theorem tow_main {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A] [Algebra R A]
    [IsScalarTower ℂ R A] (hEt : Algebra.Etale R A) (hFin : Module.Finite R A)
    {Y : Type} [TopologicalSpace Y] (p : C(Y, Pts A)) (q : C(Y, Pts R))
    (hq : ∀ y, q y = Pts.res (p y)) (hR : REp q) : REp p := by
  unfold REp at hR ⊢
  obtain ⟨hEtq, hFinq, hHomq⟩ := hR
  have hpull : pull q = (pull p).comp (algebraMap R A) :=
    RingHom.ext fun r => ContinuousMap.ext fun y => by
      show (q y).hom r = (p y).hom (algebraMap R A r)
      rw [hq]; rfl
  have : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  have hint : ∀ a : A, (algebraMap R A).IsIntegralElem a := fun a => Algebra.IsIntegral.isIntegral (R := R) a
  have hset : IntFun q = IntFun p := by
    ext f
    change (pull q).IsIntegralElem f ↔ (pull p).IsIntegralElem f
    rw [hpull]
    exact ⟨fun h => RingHom.IsIntegralElem.of_comp h, fun h => tow_intElem_trans _ hint _ f h⟩
  let e : IntFun q ≃ₐ[ℂ] IntFun p := Subalgebra.equivOfEq _ _ hset
  have hcomp : (toIntFun p).comp (algebraMap R A) = (e.toRingEquiv : IntFun q →+* IntFun p).comp (toIntFun q) :=
    RingHom.ext fun r => Subtype.ext (by
      show pull p (algebraMap R A r) = pull q r
      rw [hpull]; rfl)
  have hfin : (toIntFun p).Finite := by
    apply RingHom.Finite.of_comp_finite (f := algebraMap R A)
    rw [hcomp]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ e.toRingEquiv.surjective) hFinq
  have het : (toIntFun p).Etale := by
    have h1 : ((toIntFun p).comp (algebraMap R A)).Etale := by
      rw [hcomp]
      exact tow_etale_comp _ _ hEtq (RingHom.Etale.of_bijective e.toRingEquiv.bijective)
    let _ : Algebra A (IntFun p) := (toIntFun p).toAlgebra
    let _ : Algebra R (IntFun p) := ((toIntFun p).comp (algebraMap R A)).toAlgebra
    have : IsScalarTower R A (IntFun p) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Algebra.Etale R (IntFun p) := h1
    exact Algebra.Etale.of_restrictScalars R A (IntFun p)
  have hev : (ev p : Y → Pts (IntFun p)) = tow_ptsHomeo e ∘ ev q := by
    funext y
    exact AlgHom.ext fun b => rfl
  refine ⟨het, hfin, ?_⟩
  rw [hev]
  exact (tow_ptsHomeo e).isHomeomorph.comp hHomq

theorem tow_proof : TOW := by
  intro R A _ _ _ _ _ _ _ hEt hFin Y _ p _ _ hR
  exact tow_main hEt hFin p _ (fun _ => rfl) hR

end NonPolarizableAndCovers

end
