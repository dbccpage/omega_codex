import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies
import Gln.ArtinConjecture.SolubleLayers.Main.AxisData
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.KatzSeries.OverLayer
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
variable {S S' : R.Setting B.p}

theorem c_eq (b2 : PartB2 Δ) (h : G.Fits S) (h' : G'.Fits S') (l : DatumLiesOver G.D G'.D) : S'.c * S.c⁻¹ ∈ S.K := by
  rw [h.K, map_mul, map_inv, G.datumOf.2.1]
  refine (b2.inOmega G).mem_K.2 ⟨mul_mem (FrobeniusInertiaGalois₂.Gal_anti l.hF ((h'.F _).1 S'.c_mem_F)) (inv_mem ((h.F _).1 S.c_mem_F)),
    mul_mem h'.c_L (inv_mem h.c_L), ?_, ?_⟩ <;> rw [map_mul, map_inv, mul_inv_eq_one]
  · exact ((Int.units_eq_one_or _).resolve_left fun e => S'.c_notMem_E ((h'.E _).2 (Δ.base.2.2.2.2 ▸ R.Construct.quadChar_eq_one.1 e))).trans
      ((Int.units_eq_one_or _).resolve_left fun e => S.c_notMem_E ((h.E _).2 (Δ.base.2.2.2.2 ▸ R.Construct.quadChar_eq_one.1 e))).symm
  exact Units.ext (congrArg (fun u : ℤ_[B.p]ˣ => PadicInt.toZMod u.1) (S'.eps_c.trans S.eps_c.symm))

theorem isLocalHom_of_finite {A T : Type} [CommRing A] [CommRing T] [IsLocalRing A] [IsLocalRing T] [Finite (IsLocalRing.ResidueField T)]
    (f : A →+* T) : IsLocalHom f := by
  let g := (IsLocalRing.residue T).comp f
  have := RingHom.ker_isPrime g
  have := Finite.of_injective _ g.kerLift_injective
  have := IsLocalRing.eq_maximalIdeal (Ideal.Quotient.maximal_of_isField (RingHom.ker g) (Finite.isField_of_domain _))
  exact ⟨fun a u => by_contra fun n => (u.map (IsLocalRing.residue T)).ne_zero (this.ge n)⟩

variable {D : D.Fields B.p} {F : Z.Flip Bz} {𝒞 : Z.Coeffs Bz} {Y : ArtinSoluble.D.Data D} (k : Link G Y.toFam) {X₀ : Z.Family Bz D.K G.fam.HeckeRingScalarExtension} {L : D.TotallyRealLayer}

theorem Floor.overLayer (a : Floor G F 𝒞 L) (b2 : PartB2 Δ) (fits : G.Fits D.toSetting) (hX : X₀.IsClassicalPointFamily G.fam) (lev : X₀.S₀ = D.pR)
    (low : R.Statement Y.toFamily) (high : R.Statement a.M.Y) (rho : ∃ ρ, R.IsRho Y.toFamily ρ ∧ ρ.map (algebraMap Y.𝕋 Y.Loc) = .of Y.ρ)
    (H : ∀ v w, Place.ofSeq B.p v ∉ D.pR → (∀ n, Lies (v n).ideal (w n)) → (Y.H (Place.ofSeq B.p v)).map k.e.symm.toRingHom = G.fam.FamilyHeckePolynomial w)
    (H_smul : ∀ w, ∀ g ∈ D.K, Y.H (g • w) = Y.H w) :
    T.KatzSeriesTwists.OverLayer Y.toFam a.M.Y (k.e.toRingHom.comp (a.f.comp a.M.e.toRingHom)) ((k.eW.toRingHom.comp a.j).comp a.M.eW.toRingHom) := by
  have le : a.M.S.K ≤ D.K := a.K_eq.trans_le L.le
  have hc := c_eq b2 fits a.M.fits a.l
  have ω : ∀ g, a.M.S.ω g = D.ω g := fun g => Units.ext (by rw [fits.ω, a.M.fits.ω, G.initialFamilyOf.2.1, a.G'.initialFamilyOf.2.1])
  have pR : a.M.S.pR = D.pR := by rw [← a.M.level, ← lev, level_eq a.l le hX a.M.fake]
  have P : a.M.S.E.P = D.E.P := by
    obtain ⟨v, v1, v2⟩ := fits.P
    obtain ⟨w, w1, w2⟩ := a.M.fits.P
    rw [ImagQuad.P, ImagQuad.P, v2, w2, QPlace.ext (v1.trans w1.symm), SetLike.ext fun g => (a.M.fits.E g).trans (fits.E g).symm]
  refine
    { low, high, rho
      bc := ⟨le, hc, fun g _ => ω g, fun g hg => ?_, isLocalHom_of_finite _, fun w hw sp => ?_⟩
      scalars := RingHom.congr_fun (padicHom_unique (PComplete.mem_maximalIdeal B.p Y.𝕋)
        ((k.e.toRingHom.comp (a.f.comp a.M.e.toRingHom)).comp (algebraMap _ _)) _)
      comm := RingHom.ext fun t => (congrArg (k.eW.toRingHom.comp a.j) (a.M.extendedEquiv_algebraMap t)).trans (a.comm k _)
      P_eq := fun t => by cases t <;> simp [ImagQuad.ConjugatePlaces, P]
      R_le := fun w hw => (pR.le (.inr hw)).resolve_left (a.M.S.R_deep w hw).1.not_mem_pPlaces
      good := T.KatzSeriesTwists.good_over le hc
      N_le := T.KatzSeriesTwists.N_over rho fun g h => D.mem_Kω.2 ((a.M.S.mem_Kω.1 h).imp (le ·) (ω g).symm.trans) }
  · rw [fits.rot g (D.K_le_F (le hg)), a.M.fits.rot g (a.M.S.K_le_F hg), G.initialFamilyOf.2.2.1, a.G'.initialFamilyOf.2.2.1]
  · obtain ⟨v, g, hg, rfl⟩ := exists_rep a.M.S.K w
    rw [pR, Set.union_self, ← lev, smul_mem_iff X₀.level (le hg)] at hw
    have sp : (Place.ofSeq B.p v).D ⊓ a.M.S.K.toSubgroup = (Place.ofSeq B.p v).D ⊓ D.K.toSubgroup :=
      le_antisymm (fun _ h => ⟨h.1, le h.2⟩) fun x h => ⟨h.1, (mul_mem_cancel_left hg).1 ((mul_mem_cancel_right (inv_mem hg)).1
        (sp ⟨Place.conj_mem_D_smul.2 h.1, D.K.toSubgroup.mul_mem (D.K.toSubgroup.mul_mem (le hg) h.2) (le (inv_mem hg))⟩))⟩
    obtain ⟨e, r, e0, he, -, r1, r2⟩ := powRoots a.bc fits.K a.M.fits.K ((hX.level v (fun n => pl _ (v n)) fun _ => rfl).1.1 hw)
      ((algebraMap Y.𝕋 (AlgebraicClosure (FractionRing Y.𝕋))).comp k.e.toRingHom)
    obtain rfl : e = 1 := by
      rw [Place.resDeg, Place.resDeg, sp] at he
      have := he.trans_le (Nat.div_le_of_le_mul (mul_one _).ge); omega
    simp only [pow_one, Multiset.map_id'] at r2
    rw [← r1, ← Polynomial.map_map] at r2
    rw [a.M.H_smul _ g hg, H_smul _ g (le hg), ← Polynomial.map_map, ← Polynomial.map_map,
      a.M.H v (fun n => pl _ (v n)) (pR ▸ lev ▸ hw) fun _ => ⟨inferInstance, rfl⟩,
      Polynomial.map_injective _ (by exact ((algebraMap (FractionRing Y.𝕋) (AlgebraicClosure (FractionRing Y.𝕋))).injective.comp (IsFractionRing.injective Y.𝕋 (FractionRing Y.𝕋))).comp k.e.injective) r2,
      ← H v (fun n => pl _ (v n)) (lev ▸ hw) fun _ => ⟨inferInstance, rfl⟩, Polynomial.map_map, k.e.toRingHom_comp_symm_toRingHom, Polynomial.map_id]

end ArtinSoluble.Main.LayerFamilies
