import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.BaseChangeTransitive
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Weights
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Layers
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.ExtensionOfScalars
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BoundaryAssembly
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
variable {D : D.Fields B.p} {F : Z.Flip Bz} {𝒞 : Z.Coeffs Bz} (hF : FamilyTheorems) (hM : AuxiliaryFamilyStatements)

theorem exists_rep (K : LimitField B.p) (w : Place B.p) : ∃ v, ∃ g ∈ K, w = g • Place.ofSeq B.p v := by
  obtain ⟨v, g, a, b⟩ := Z.exists_ofSeq_mem_prime K w
  exact ⟨v, g⁻¹, inv_mem a, eq_inv_smul_iff.2 b⟩

theorem smul_mem_iff {S} (h : IsLevel K S) {g} (hg : g ∈ K) {w : Place B.p} : g • w ∈ S ↔ w ∈ S :=
  ⟨fun k => inv_smul_smul g w ▸ h.stable _ (inv_mem hg) _ k, h.stable g hg w⟩

theorem level_eq {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension} (l : DatumLiesOver G.D G'.D) (le : K' ≤ K) (hX : X.IsClassicalPointFamily G.fam) (hX' : X'.IsClassicalPointFamily G'.fam) : X'.S₀ = X.S₀ := by
  ext w
  obtain ⟨v, g, hg, rfl⟩ := exists_rep K' w
  rw [smul_mem_iff X'.level hg, smul_mem_iff X.level (le hg), ← not_iff_not, (hX.level v (fun n => pl _ (v n)) fun _ => rfl).1,
    (hX'.level v (fun n => pl _ (v n)) fun _ => rfl).1, off_iff l]

def famAt (M : G.Model Bz) (e : M.S.K = K) : Z.Family Bz K G.fam.HeckeRingScalarExtension :=
  { M.X with le_E := (by subst e; exact M.X.le_E), level := (by subst e; exact M.X.level), field := (by subst e; exact M.X.field), H_smul := (by subst e; exact M.X.H_smul) }

theorem famAt_isPushedForwardFamily (M : G.Model Bz) (e : M.S.K = K) : (famAt M e).IsClassicalPointFamily G.fam := by subst e; exact M.fake

theorem model_H (M : G.Model Bz) {w} (hw : w ∉ M.X.S₀) : M.X.H w = ((M.Y.H w).map M.e.toRingHom).map G.fam.toW := by
  obtain ⟨v, g, hg, rfl⟩ := exists_rep M.S.K w
  rw [smul_mem_iff M.X.level hg] at hw
  obtain ⟨a, b⟩ := M.fake.level v (fun n => pl _ (v n)) fun _ => rfl
  rw [M.X.H_smul _ g hg, M.H_smul _ g hg, b (a.1 hw), M.H v (fun n => pl _ (v n)) (M.level ▸ hw) fun _ => ⟨inferInstance, rfl⟩]

variable (G F 𝒞) in
structure Floor (L : D.TotallyRealLayer) where
  G' : Ground Δ c
  M : G'.Model Bz
  K_eq : M.S.K = L.K
  F_eq : M.S.F = L.F
  free : Free F G'.D
  l : DatumLiesOver G.D G'.D
  f : G'.fam.TT →+* G.fam.TT
  bc : IsFamilyBaseChangeMap G'.fam G.fam l f
  j : G'.fam.HeckeRingScalarExtension →+* G.fam.HeckeRingScalarExtension
  overW : IsLinearExtensionOverW G G' f j
  map_familySection : ∀ s, j (G'.fam.sW s) = G.fam.sW (ArtinGalois.Fam.iwasawaAlgebraMap (.id _) l.ν l.cont s)
  Θ : Z.Flipped (famAt M K_eq) 𝒞 F (weights B)
  β : Θ.Boundary
  e : ℕ → G'.fam.TT
  e_eq : ∀ i, G'.fam.toW (e i) = Θ.e i
  z : ℕ → G'.fam.TT
  z_eq : ∀ n, G'.fam.toW (z n) = β.z n

variable (G D F 𝒞) in
structure Tower where
  fl : ∀ L : D.TotallyRealLayer, Floor G F 𝒞 L
  step : ∀ L L' : D.TotallyRealLayer, L.Abelian L' → ∃ l : DatumLiesOver (fl L).G'.D (fl L').G'.D, (fl L').l.ν = (fl L).l.ν.comp l.ν

variable {Y : ArtinSoluble.D.Data D} (k : Link G Y.toFam) {X₀ : Z.Family Bz D.K G.fam.HeckeRingScalarExtension}

theorem Link.symm_algebraMap_eq_toW (t) : k.eW.symm (algebraMap _ _ (k.e t)) = G.fam.toW t := k.eW.symm_apply_eq.2 (k.toW t).symm

namespace Floor
variable {L : D.TotallyRealLayer} (a : Floor G F 𝒞 L)
abbrev fam := famAt a.M a.K_eq
theorem isPushedForwardFamily_fam : a.fam.IsClassicalPointFamily a.G'.fam := famAt_isPushedForwardFamily ..

theorem comm (t) : k.eW.toRingHom.comp a.j (a.G'.fam.toW t) = algebraMap _ _ (k.e (a.f t)) :=
  (congrArg k.eW (a.overW.toW t)).trans (k.toW _)

theorem isUnit_z (n) : IsUnit (k.e (a.f (a.z n))) :=
  .of_map (algebraMap _ Y.𝕋W) _ (by rw [← a.comm, a.z_eq]; exact RingHom.isUnit_map _ (Units.isUnit _))

theorem j_eq {t b} (e : a.G'.fam.toW t = b) : k.eW.toRingHom.comp a.j b = algebraMap _ _ (k.e (a.f t)) := (congrArg _ e.symm).trans (a.comm k t)

theorem j_H (w) (hw : w ∉ a.fam.S₀) : (a.fam.H w).map (k.eW.toRingHom.comp a.j) =
    ((a.M.Y.H w).map (k.e.toRingHom.comp (a.f.comp a.M.e.toRingHom))).map (algebraMap _ _) :=
  (congrArg _ (model_H a.M hw)).trans (Polynomial.ext fun n => by simp only [coeff_map]; exact a.comm k _)

include hF hM

theorem e_null (hX : X₀.IsClassicalPointFamily G.fam) (n : ℕ) : ∀ᶠ i in atTop, k.e (a.f (a.e i)) ∈ IsLocalRing.maximalIdeal Y.𝕋 ^ n :=
  null hF hM k hX a.isPushedForwardFamily_fam a.overW (fun n => (a.Θ.e_null n).mono fun i h => by rw [a.e_eq]; exact h) n

theorem isLin (hX : X₀.IsClassicalPointFamily G.fam) {J : Type} [NormedAddCommGroup J] [NormedSpace 𝒞.C J] {y : G.fam.HeckeRingScalarExtension → J} (h : X₀.IsLin 𝒞 y) :
    a.fam.IsLin 𝒞 fun t => y (k.eW.symm (k.eW.toRingHom.comp a.j t)) :=
  (congrArg (a.fam.IsLin 𝒞) (funext fun t => congrArg y (k.eW.symm_apply_apply (a.j t)))).mpr (isLin_comp hF hM 𝒞 hX a.isPushedForwardFamily_fam a.overW h)

theorem step {L' : D.TotallyRealLayer} (b : Floor G F 𝒞 L') (h : ∃ l : DatumLiesOver a.G'.D b.G'.D, b.l.ν = a.l.ν.comp l.ν) :
    ∃ i, k.eW.toRingHom.comp b.j = (k.eW.toRingHom.comp a.j).comp i ∧ a.fam.OnOpen b.fam i Z.Form.IsBC :=
  exists_trans hF hM a.bc b.bc a.overW b.overW a.map_familySection b.map_familySection h a.isPushedForwardFamily_fam b.isPushedForwardFamily_fam k.eW.toRingHom
end Floor

@[reducible] def Tower.importsD (T : Tower G D F 𝒞) (hX : X₀.IsClassicalPointFamily G.fam) (lev : X₀.S₀ = D.pR) (fits : F.Fits D) (top : ∀ t, (B.b * B.κ : ℤ) ≤ Y.vert.k t) :
    Z.ImportsD 𝒞 F Y where
  fits := fits
  k := weights B
  k_le t _ _ h := (weights_le h).trans (top t)
  A L := (T.fl L).G'.fam.HeckeRingScalarExtension
  X L := (T.fl L).fam
  level L := (level_eq (T.fl L).l L.le hX (T.fl L).isPushedForwardFamily_fam).trans lev
  Θ L := (T.fl L).Θ
  β L := (T.fl L).β
  j L := k.eW.toRingHom.comp (T.fl L).j
  step L L' ab := (T.fl L).step hF hM k (T.fl L') (T.step L L' ab)
  e L i := k.e ((T.fl L).f ((T.fl L).e i))
  j_e L i := (T.fl L).j_eq k ((T.fl L).e_eq i)
  e_null L := (T.fl L).e_null hF hM k hX
  z L n := ((T.fl L).isUnit_z k n).unit
  j_z L n := (T.fl L).j_eq k ((T.fl L).z_eq n)
  H L w := ((T.fl L).M.Y.H w).map (k.e.toRingHom.comp ((T.fl L).f.comp (T.fl L).M.e.toRingHom))
  j_H L := (T.fl L).j_H k
  consts L _ _ := consts hF hM 𝒞 k (T.fl L).isPushedForwardFamily_fam
  lin y hy := (lin hF hM 𝒞 k hX y hy).elim fun y' h => ⟨fun a => y' (k.eW.symm a),
    k.e.surjective.forall.2 fun a => (congrArg y' (k.symm_algebraMap_eq_toW a)).trans (h.1 a), fun L => (T.fl L).isLin hF hM k hX h.2⟩
  hom R _ _ _ x hx hO := (hom hF hM 𝒞 k hX R x hx hO).elim fun y h => ⟨y.comp k.eW.symm.toRingHom,
    RingHom.ext (k.e.surjective.forall.2 fun a => ((congrArg y (k.symm_algebraMap_eq_toW a)).trans (h.1 a)).symm), fun L => (T.fl L).isLin hF hM k hX h.2⟩

end ArtinSoluble.Main.LayerFamilies
