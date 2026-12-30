import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Statement
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.TorusCoordinates
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.GaloisNumbers
noncomputable section
namespace ArtinSoluble.T.KatzSeriesTwists
open ArtinSoluble.D Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Fields p} (Y : Fam D) {A : Type} [CommRing A] [Algebra Y.𝕋 A]

structure Recip (K : LimitField p) (H : Place p → Polynomial Y.𝕋) (θ : Bool → System K.toSubgroup A) : Prop where
  le : K.toSubgroup ≤ D.K.toSubgroup
  normRel : ∀ t, (θ t).NormRel D.pR
  euler : ∀ t, ∀ w ∉ D.pR, w.IsDeep K → (θ t).H w = (H w).map (algebraMap _ A)
  H_eq : ∀ w ∉ D.R, D.Good w → w.IsDeep K → ∀ φ : K.toSubgroup, w.IsFrob K φ →
    (H w).map (algebraMap _ Y.Loc) = (Y.ρ.res le φ).charpolyRev
  main : ∀ t T [IsFiniteZpModule p (Cl K.toSubgroup T)], IsLevel K T → D.R ⊆ T → (∀ w ∈ T, w ∉ pPlaces p → D.Good w ∧ w.IsDeep K) →
    ∃ Ξ : Iwasawa Y.𝕋 (Cl K.toSubgroup T), Associated ((θ t).meas T) (mapCoeff _ (algebraMap _ A) Ξ) ∧
      ∀ (R : Type) [CommRing R] [Algebra (Iwasawa Y.𝕋 (Cl K.toSubgroup T)) R] (g : Y.Loc →+* R) (χ : K.toSubgroup →* Rˣ),
        (∀ a : Y.𝕋, g (algebraMap _ _ a) = algebraMap (Iwasawa Y.𝕋 (Cl K.toSubgroup T)) R (algebraMap _ _ a)) →
        (∀ x, (χ x : R) = algebraMap (Iwasawa Y.𝕋 (Cl K.toSubgroup T)) R
          (algebraMap ℤ_[p] _ (D.sqrtEps (Subgroup.inclusion le x)) * of Y.𝕋 (toCl _ T x))) →
        (((Y.ρ.res le).map g).twist χ).selmerDetIdeal (Iwasawa Y.𝕋 (Cl K.toSubgroup T)) T (T \ (if t then D.E.star else D.E).P) =
          .span {algebraMap _ R Ξ}

variable {Y}

theorem rev_map {n R R' : Type} [Fintype n] [DecidableEq n] [CommRing R] [CommRing R'] (M : Matrix n n R) (g : R →+* R') :
    (M.map g).charpolyRev = M.charpolyRev.map g := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Polynomial.coe_mapRingHom, RingHom.map_det, map_sub, map_one]
  congr 2; ext : 1; simp

theorem isRep_map {K : Subgroup (𝔾 p)} (le : K ≤ D.K.toSubgroup) {Λ R : Type} [CommRing Λ] [CA.IsCNL Λ] [Algebra Y.𝕋 Λ]
    [IsLocalHom (algebraMap Y.𝕋 Λ)] [CommRing R] [Algebra Λ R] {g : Y.Loc →+* R}
    (hg : ∀ a : Y.𝕋, g (algebraMap _ _ a) = algebraMap Λ R (algebraMap _ _ a)) {T} (hT : D.pR ⊆ T) : ((Y.ρ.res le).map g).IsRep Λ T := by
  let _ := ((algebraMap Λ R).comp (algebraMap Y.𝕋 _)).toAlgebra
  have : IsScalarTower Y.𝕋 Λ R := .of_algebraMap_eq' rfl
  exact (((Y.isRep.res le).map (R' := R) ⟨g, hg⟩).extend Λ).mono hT

variable (Y) in
structure OverLayer {D' : R.Setting p} (Y' : R.Family D') (f : Y'.𝕋 →+* Y.𝕋) (fW : Y'.𝕋W →+* A) : Prop where
  low : R.Statement Y.toFamily
  high : R.Statement Y'
  rho : ∃ ρ, R.IsRho Y.toFamily ρ ∧ ρ.map (algebraMap Y.𝕋 Y.Loc) = .of Y.ρ
  bc : Y.toFamily.IsBaseChange Y' f
  scalars : ∀ a : ℤ_[p], f (algebraMap _ _ a) = algebraMap _ _ a
  comm : fW.comp (algebraMap _ _) = (algebraMap _ A).comp f
  P_eq : ∀ t : Bool, (if t then D'.E.star else D'.E).P = (if t then D.E.star else D.E).P
  R_le : D'.R ⊆ D.R
  good : ∀ w, D.Good w → D'.Good w
  N_le : ∀ x : D.GK, (x : 𝔾 p) ∈ D'.N → Y.ρ x = 1

theorem OverLayer.recip {D' : R.Setting p} {Y' : R.Family D'} {f fW} (h : OverLayer Y Y' f fW)
    {θ : Bool → System D'.K.toSubgroup A} (meas : ∀ t T, (θ t).meas T = mapCoeff _ fW (Y'.Θ t T)) (normRel : ∀ t, (θ t).NormRel D.pR)
    {H : Place p → Polynomial Y.𝕋} (hH : ∀ w ∉ D.pR, H w = (Y'.H w).map f)
    (euler : ∀ t, ∀ w ∉ D.pR, w.IsDeep D'.K → (θ t).H w = (H w).map (algebraMap _ A)) : Recip Y D'.K H θ := by
  obtain ⟨ρ, hρ, e⟩ := h.rho
  obtain ⟨ρ', hρ', -⟩ := h.high.existsUnique
  have le : D'.K.toSubgroup ≤ D.K.toSubgroup := h.bc.le
  have poly : ∀ x, ((ρ'.poly x).map f).map (algebraMap _ Y.Loc) = (Y.ρ.res le x).charpolyRev := fun x =>
    (congrArg (fun d => (d.poly x).map (algebraMap Y.𝕋 Y.Loc)) ((h.low.a ρ hρ).baseChange D' Y' f h.bc ρ' hρ')).trans
      (congrArg (·.poly (Subgroup.inclusion le x)) e)
  refine ⟨le, normRel, euler, fun w hw g d φ hφ => ?_, fun t T _ hT hR good => ?_⟩
  · rw [hH w fun k => k.elim g.1 hw, ← hρ'.frob w (mt (h.R_le ·) hw) (h.good w g) d φ hφ, poly]
  obtain ⟨Ξ, sel, ass⟩ := h.high.c ρ' hρ' t T ⟨⟨hT, h.R_le.trans hR⟩, fun w a b => h.good w (good w a b).1, fun w a b => (good w a b).2⟩
  refine ⟨mapCoeff _ f Ξ, ?_, fun R _ _ g χ hg hχ => ?_⟩
  · rw [meas, mapCoeff_mapCoeff, ← h.comm, ← mapCoeff_mapCoeff]; exact ass.map (mapCoeff _ fW)
  have := h.bc.isLocalHom
  have : CA.IsCNL (Iwasawa Y.𝕋 (Cl D'.K.toSubgroup T)) := {}
  rw [← h.P_eq]
  refine sel (Iwasawa Y.𝕋 (Cl D'.K.toSubgroup T)) R (mapCoeff _ f) ((Y.ρ.res le).map g) χ (isRep_map le hg (Set.union_subset hT.pPlaces_subset hR)) (fun x hx => ?_) ?_ fun x => ?_
  · exact (congrArg g.mapMatrix (h.N_le (Subgroup.inclusion le x) hx)).trans (map_one _)
  · refine Det.ext (funext fun x => ?_)
    change (ρ'.poly x).map _ = ((Y.ρ.res le x).map g).charpolyRev
    rw [rev_map, ← poly, Polynomial.map_map, Polynomial.map_map]
    congr 1; ext a; simp only [RingHom.comp_apply, hg, mapCoeff_algebraMap]
  · have : (D'.sqrtEps x : ℤ_[p]) = D.sqrtEps (Subgroup.inclusion le x) :=
      TorusCoord.sqrt_unique D.p_ne_two (D'.sqrtEps_spec.2.1 _) (D.sqrtEps_spec.2.1 _)
        (congrArg Units.val ((D'.sqrtEps_spec.1 x).trans (D.sqrtEps_spec.1 (Subgroup.inclusion le x)).symm))
    rw [hχ, show (Y'.twistChar T x).1 = algebraMap ℤ_[p] _ (D'.sqrtEps x) * of Y'.𝕋 (toCl _ T x) from rfl, (mapCoeff _ f).map_mul,
      mapCoeff_of, IsScalarTower.algebraMap_apply ℤ_[p] Y'.𝕋 (Iwasawa Y'.𝕋 _), mapCoeff_algebraMap, h.scalars,
      ← IsScalarTower.algebraMap_apply, this]

end ArtinSoluble.T.KatzSeriesTwists
