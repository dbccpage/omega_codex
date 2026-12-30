import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Induced
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.Model
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.HeckeAxisLocal
open ArtinSoluble ArtinSoluble.Main Polynomial

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p}

def Φ (M : G.Model Bz) : Iwasawa M.Y.O M.S.W →+* G.A.AxisIwasawaAlgebra c :=
  (Iwasawa.push c.O M.toAxisHom).toRingHom.comp (Iwasawa.mapCoeff M.S.W M.eO.toRingHom)

theorem Φ_injective (M : G.Model Bz) : Function.Injective (Φ M) :=
  (Iwasawa.push_injective (p := B.p) (φ := M.toAxisHom) (fun x y h =>
    Multiplicative.toAdd.injective (funext fun i => by rw [← M.toWax_apply, h, M.toWax_apply]))).comp
    (Iwasawa.mapCoeff_injective M.eO.injective)

theorem Φ_axis (M : G.Model Bz) (t : M.Y.𝕋) : Φ M (M.Y.axis t) = G.axis.α (M.e t) := M.axis t

theorem Φ_algebraMap (M : G.Model Bz) (a : M.Y.O) : Φ M (algebraMap _ _ a) = algebraMap c.O _ (M.eO a) := by
  simp [Φ]

theorem Φ_of (M : G.Model Bz) (x : M.S.W) : Φ M (Iwasawa.of M.Y.O x) = Iwasawa.of c.O (M.toAxisHom x) := by
  simp [Φ, Iwasawa.mapCoeff_of, Iwasawa.push_of]


theorem toAxisHom_ξ (M : G.Model Bz) (g : M.S.GK) (h : M.S.rot g = 0) :
    M.toAxisHom (M.S.ξ 0 g) = G.A.xi (toAbsoluteGalois B.p g) := by
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  obtain ⟨i', rfl⟩ : ∃ i', Fin.cast M.fits.d i' = i := ⟨Fin.cast M.fits.d.symm i, by ext; simp⟩
  rw [M.toWax_apply, M.fits.ξ g g.2 h i']
  rfl

theorem ind_conj (M : G.Model Bz) (g : M.S.GK) :
    ((M.Y.ind g).map (Φ M)).charpolyRev = (G.A.InducedAxisMatrix c (toAbsoluteGalois B.p g)).charpolyRev := by
  classical
  let U : Subgroup GQ := DworkFamily.St.Gal (G.D.kF ⊔ G.A.M)
  let b : GQ → G.A.AxisIwasawaAlgebra c := fun h => algebraMap c.O _ (G.A.psiIntegral c h) * Iwasawa.of c.O (G.A.xi h)
  let π : M.S.GK →* GQ := (toAbsoluteGalois B.p).toMonoidHom.comp (Subgroup.subtype _)
  let r : M.S.GK →* Matrix (ZMod B.p) (ZMod B.p) (G.A.AxisIwasawaAlgebra c) := (Φ M).mapMatrix.toMonoidHom.comp M.Y.ind
  have hb : ∀ x ∈ U, ∀ y ∈ U, b (x * y) = b x * b y := by
    intro x hx y hy
    have vi := G.seed.2.2.1
    have e1 : G.A.psiIntegral c (x * y) = G.A.psiIntegral c x * G.A.psiIntegral c y := by
      unfold ArtinGalois.Fam.F0.psiIntegral
      rw [dif_pos (vi _ (mul_mem hx hy)), dif_pos (vi _ hx), dif_pos (vi _ hy)]
      ext
      simp [G.A.rep.1 x hx y hy, Matrix.mul_apply]
    have e2 : G.A.xi (x * y) = G.A.xi x * G.A.xi y := by
      unfold ArtinGalois.Fam.F0.xi
      rw [G.A.isW.hom x hx y hy]; rfl
    simp only [b, e1, e2, map_mul]; ring
  have memU : ∀ g : M.S.GK, π g ∈ U ↔ M.S.rot g = 0 := by
    intro g
    have hF := M.S.K_le_F g.2
    have gF : toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal G.D.F := (M.fits.F _).1 hF
    have gE : toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal B.E := (M.fits.E _).1 (M.S.K_le_E g.2)
    change toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal (G.D.kF ⊔ G.A.M) ↔ _
    refine R.Construct.mem_sup.trans ?_
    have hm := G.A.hM (toAbsoluteGalois B.p g)
    rw [M.fits.rot _ hF]
    exact ⟨fun k => (hm.1 k.2).2, fun k => ⟨R.Construct.mem_sup.2 ⟨gE, gF⟩, hm.2 ⟨gF, k⟩⟩⟩
  have hr : ∀ g, r g 0 0 = if π g ∈ U then b (π g) else 0 := by
    intro g
    rw [memU]
    show Φ M ((M.Y.ind g) 0 0) = _
    simp only [R.Family.ind, R.Setting.monomial, R.Setting.act, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, mul_zero,
      add_zero]
    by_cases k : M.S.rot g = 0
    · rw [if_pos k.symm, if_pos k]
      simp only [Units.val_mul, Units.coe_map, Iwasawa.coe_univChar, map_mul, Φ_of, toAxisHom_ξ M g k]
      change Φ M (algebraMap M.Y.O _ (M.Y.ψ 0 g : M.Y.O)) * _ = _
      rw [Φ_algebraMap, M.ψ g (M.S.K_le_kF g.2) k]
      rfl
    · rw [if_neg (Ne.symm k), if_neg k, map_zero]
  have hs : ∀ x y, (G.A.t x)⁻¹ * G.A.t y ∈ U → x = y := fun x y k =>
    G.A.cos.2.1 x y (R.Construct.mem_sup.2 ⟨mul_mem (inv_mem (G.A.cos.1 x)) (G.A.cos.1 y), (R.Construct.mem_sup.1 k).2⟩)
  have ht : ∀ x, ∃ t, ∃ u ∈ U, G.A.t x = π t * u := fun x =>
    ⟨⟨ofAbsGaloisRat B.p (G.A.t x), (M.fits.K _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact G.A.cos.1 x)⟩, 1, one_mem _, by simp [π, toAbsGaloisRat_ofAbsGaloisRat]⟩
  obtain ⟨P, Q, pq, h⟩ := CrystallineBoundaryPoints.exists_conj r π U b hb 0 hr G.A.t hs ht
  have e : G.A.InducedAxisMatrix c (π g) = P * r g * Q := Matrix.ext fun x y => (h g x y).symm
  have qp := (Matrix.mul_eq_one_comm_of_equiv (ZMod.finEquiv B.p).toEquiv).1 pq
  have := Matrix.charpoly_mul_comm' (P * r g) Q
  rw [← Matrix.mul_assoc, qp, one_mul, ZMod.card, Fintype.card_fin] at this
  change (r g).charpolyRev = _
  rw [show toAbsoluteGalois B.p g = π g from rfl, e, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly,
    ((monic_X_pow B.p).isRegular.left this)]

end ArtinGaloisProofs.HeckeAxisLocal
