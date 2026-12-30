import Gln.ArtinConjecture.GaloisFields.Statements.Germs.GermData
import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.CrystallineScalarChange
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.GaloisProperties

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8
noncomputable section
namespace ArtinGaloisProofs.GermRepresentationCrystalline

theorem of_map {Γ : Type} [Group Γ] {n T R R' : Type} [Fintype n] [DecidableEq n] [CommRing T] [CommRing R] [CommRing R']
    (d : ArtinSoluble.Det Γ n T) (φ : T →+* R) (f : R →+* R') (r : Γ →* Matrix n n R) (h : d.map φ = .of r) :
    d.map (f.comp φ) = .of (f.mapMatrix.toMonoidHom.comp r) := by
  refine ArtinSoluble.Det.ext (funext fun g => ?_)
  have hg := congrArg (fun e : ArtinSoluble.Det Γ n R => (e.poly g).map f) h
  simp only [ArtinSoluble.Det.map_poly, ArtinSoluble.Det.of_poly, Polynomial.map_map] at hg ⊢
  rw [hg]
  show ((r g).charpolyRev).map f = ((r g).map f).charpolyRev
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases e : i = j <;> simp [e, Matrix.one_apply]

theorem germ_rep_crystalline_at_p : ∀ (U : ArtinGalois.JG.At) (V : ArtinGalois.JG.GermData U), ArtinGalois.JG.Jets U V fun A _ _ _ π => ∀ ρ, ArtinGalois.JG.IsRhoOf U V π ρ →
    ∀ P : Ideal Zb, P.IsMaximal → (U.B.p : Zb) ∈ P → CrysAAt U.S.E A U.Δ.d9.K P fun g => ρ fun _ => g := by
  intro U V A _ _ _ hJ π _ ρ hρ P hPm hpP
  letI aT : Algebra U.M.Y.𝕋 A := (π.toRingHom.comp (V.j.comp (V.g.comp U.M.e.toRingHom))).toAlgebra
  obtain ⟨ρY, hY, r, hr, -, ⟨κ, _, πκ, jκ, hπκ, hjκ, hcomp, hseed⟩, Pg, hPg⟩ := hρ
  haveI := hJ.fin
  haveI : IsArtinianRing A := IsArtinianRing.of_finite U.S.E A
  letI : Algebra U.c.Ep U.S.E := (IntermediateField.inclusion U.hcS).toRingHom.toAlgebra
  letI : Algebra U.c.Ep A := ((algebraMap U.S.E A).comp (algebraMap U.c.Ep U.S.E)).toAlgebra
  haveI : IsScalarTower U.c.Ep U.S.E A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℚ_[U.B.p] U.c.Ep U.S.E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := U.S.fd
  haveI : FiniteDimensional U.c.Ep U.S.E := Module.Finite.of_restrictScalars_finite ℚ_[U.B.p] U.c.Ep U.S.E
  haveI : FiniteDimensional U.c.Ep A := Module.Finite.trans U.S.E A
  let f : ArtinGalois.Fam.Germ U.Gr.D U.c →ₐ[U.c.Ep] A :=
    { π.toRingHom.comp V.j with
      commutes' := fun a => by
        show π (V.j (algebraMap U.c.Ep (MvPowerSeries (Fin U.Gr.D.r) U.c.Ep) a)) = _
        rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, V.scal]
        exact π.commutes (IntermediateField.inclusion U.hcS a) }
  haveI : FiniteDimensional U.c.Ep f.range :=
    Module.Finite.of_injective f.range.val.toLinearMap Subtype.val_injective
  haveI : IsArtinianRing f.range := IsArtinianRing.of_finite U.c.Ep f.range
  haveI : IsLocalRing f.range := IsLocalRing.of_surjective' f.rangeRestrict.toRingHom f.rangeRestrict_surjective
  letI bT : Algebra U.M.Y.𝕋 f.range := (f.rangeRestrict.toRingHom.comp (V.g.comp U.M.e.toRingHom)).toAlgebra
  have hcB : (f.range.val.toRingHom).comp (algebraMap U.M.Y.𝕋 f.range) = algebraMap U.M.Y.𝕋 A := RingHom.ext fun _ => rfl
  let τ : f.range →+* κ := πκ.comp f.range.val.toRingHom
  have hmax : (RingHom.ker τ).IsMaximal := by
    haveI : (RingHom.ker τ).IsPrime := RingHom.ker_isPrime τ
    exact IsArtinianRing.isMaximal_of_isPrime _
  letI : Field (f.range ⧸ RingHom.ker τ) := Ideal.Quotient.field _
  let τ' : f.range ⧸ RingHom.ker τ →+* κ := RingHom.kerLift τ
  let πB : f.range →+* f.range ⧸ RingHom.ker τ := Ideal.Quotient.mk _
  let inO : U.M.Y.O →+* U.M.Y.𝕋 := U.M.e.symm.toRingHom.comp
    (((algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c) U.Gr.fam.TT).comp (algebraMap U.c.O (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c))).comp U.M.eO.toRingHom)
  have horig : ∀ o, U.M.Y.origin (inO o) = o := fun o => by
    have h1 := U.M.axis (inO o)
    have h2 : U.M.e (inO o) = algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c) U.Gr.fam.TT (algebraMap U.c.O _ (U.M.eO o)) :=
      U.M.e.apply_symm_apply _
    rw [h2, U.Gr.axis.αS] at h1
    have h3 := congrArg (ArtinSoluble.Iwasawa.aug U.c.O U.Gr.A.Wax) h1
    simp only [ArtinGalois.Fam.iwasawaAlgebraMap, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ArtinSoluble.Iwasawa.aug_push, ArtinSoluble.Iwasawa.aug_mapCoeff, AlgHom.commutes, RingHom.id_apply,
      ArtinSoluble.Iwasawa.mapCoeff_algebraMap] at h3
    exact U.M.eO.injective h3
  let jB : U.M.Y.O →+* f.range ⧸ RingHom.ker τ := πB.comp ((algebraMap U.M.Y.𝕋 f.range).comp inO)
  have hτj : τ'.comp jB = jκ := RingHom.ext fun o => by
    have := RingHom.congr_fun hcomp (inO o)
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    show πκ (algebraMap U.M.Y.𝕋 A (inO o)) = jκ o
    rw [this]
    exact congrArg jκ (horig o)
  have hjB : Function.Injective jB := fun a b h => hjκ (by rw [← hτj]; exact congrArg τ' h)
  have hcompB : πB.comp (algebraMap U.M.Y.𝕋 f.range) = jB.comp U.M.Y.origin := RingHom.ext fun t => by
    refine RingHom.kerLift_injective τ ?_
    show τ' (πB (algebraMap U.M.Y.𝕋 f.range t)) = τ' (jB (U.M.Y.origin t))
    rw [← RingHom.comp_apply τ' jB, hτj]
    exact RingHom.congr_fun hcomp t
  have hD := U.hasRho.d ρY hY
  obtain ⟨rB, hseedB, hrB, -, -⟩ := hD f.range _ πB jB Ideal.Quotient.mk_surjective hjB hcompB
  obtain ⟨r₀, -, -, huniq, -⟩ := hD A κ πκ jκ hπκ hjκ hcomp
  obtain ⟨Q₁, hQ₁, -, h₁⟩ := huniq r hseed hr
  have s2 : (rB.map f.range.val.toRingHom).map πκ = U.M.Y.seed.map jκ := by
    refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
    have := congrArg τ' (congrFun (congrFun (DFunLike.congr_fun hseedB g) i) j)
    rw [← hτj]
    exact this
  have hr2 : ρY.map (algebraMap U.M.Y.𝕋 A) = .of ((rB.map f.range.val.toRingHom).res U.M.S.K_le_kF) := by
    have e3 := of_map ρY (algebraMap U.M.Y.𝕋 f.range) f.range.val.toRingHom (rB.res U.M.S.K_le_kF) hrB
    rw [hcB] at e3
    refine e3.trans (congrArg ArtinSoluble.Det.of ?_)
    exact MonoidHom.ext fun g => rfl
  obtain ⟨Q₂, hQ₂, -, h₂⟩ := huniq _ s2 hr2
  obtain ⟨u₁, rfl⟩ := hQ₁
  obtain ⟨u₂, rfl⟩ := hQ₂
  let eq : Fin U.B.p ≃ ZMod U.B.p := ⟨fun i => ((i : ℕ) : ZMod U.B.p), fun z => ⟨z.val, z.val_lt⟩,
    fun i => Fin.ext (ZMod.val_cast_of_lt i.2), fun z => ZMod.natCast_zmod_val z⟩
  let RF : U.M.S.GK →* Matrix (Fin U.B.p) (Fin U.B.p) f.range :=
    (Matrix.reindexRingEquiv f.range eq.symm).toMonoidHom.comp (rB.res U.M.S.K_le_kF)
  let r' : ArtinSoluble.GQ → GL (Fin U.B.p) f.range := fun s =>
    if h : ArtinSoluble.ofAbsGaloisRat U.B.p s ∈ U.M.S.K then RF.toHomUnits ⟨_, h⟩ else 1
  obtain ⟨x, hx, hxg⟩ := V.toGerm
  have hc := U.crys P ⟨hPm, hpP⟩ x V.g hx hxg f.range f.rangeRestrict f.rangeRestrict_surjective ρY hY
    (rB.res U.M.S.K_le_kF) hrB r' (fun s h i j => by simp only [r', dif_pos h]; rfl)
  intro j hj
  rw [← U.hK]
  let RA : (Matrix (ZMod U.B.p) (ZMod U.B.p) A) →* Matrix (Fin U.B.p) (Fin U.B.p) A :=
    (Matrix.reindexRingEquiv A eq.symm).toMonoidHom
  refine crysA_of_conj_map U.hcS f.range.val.toRingHom (fun _ => rfl)
    (Pg * Units.map RA (u₁ * u₂⁻¹)) (fun γ hγ => ?_) (hc j hj)
  have hs : ArtinSoluble.ofAbsGaloisRat U.B.p (DworkFamily.St.res j γ) ∈ U.M.S.K := (U.M.fits.K _).2 (by
    rw [ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat]; exact hγ.2)
  let g : U.M.S.GkF := ⟨_, U.M.S.K_le_kF hs⟩
  have e1 : r g = u₁.val * r₀ g * (u₁⁻¹).val := by
    rw [← h₁ g, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have e2 : r₀ g = (u₂⁻¹).val * rB.map f.range.val.toRingHom g * u₂.val := by
    rw [Matrix.mul_assoc, h₂ g, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have key : r g = (u₁ * u₂⁻¹).val * rB.map f.range.val.toRingHom g * ((u₁ * u₂⁻¹)⁻¹).val := by
    rw [mul_inv_rev, inv_inv, e1, e2, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]
  show (ρ fun _ => DworkFamily.St.res j γ).val = _
  rw [hPg (fun _ => DworkFamily.St.res j γ) (U.M.S.K_le_kF hs)]
  show Pg.val * RA (r g) * (Pg⁻¹).val = _
  rw [key]
  generalize u₁ * u₂⁻¹ = W
  rw [map_mul, map_mul, mul_inv_rev, Units.val_mul, Units.val_mul, ← map_inv, Units.coe_map, Units.coe_map]
  have hr' : (r' (DworkFamily.St.res j γ)).val.map f.range.val.toRingHom = RA (rB.map f.range.val.toRingHom g) := by
    simp only [r', dif_pos hs]; rfl
  rw [hr']
  simp only [Matrix.mul_assoc]

end ArtinGaloisProofs.GermRepresentationCrystalline

theorem ArtinGalois.JG.impAt_D_holds : ArtinGalois.JG.ImpAt_D := by
  unfold ArtinGalois.JG.ImpAt_D
  exact ArtinGaloisProofs.GermRepresentationCrystalline.germ_rep_crystalline_at_p
