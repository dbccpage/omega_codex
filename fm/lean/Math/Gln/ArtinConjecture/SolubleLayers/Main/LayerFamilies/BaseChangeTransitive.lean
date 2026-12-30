import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.BaseChange
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
open ArtinGalois.Fam (iwasawaAlgebraMap)

theorem tw_ext {R : Type} [CommRing R] {a b : G.fam.HeckeRingScalarExtension →+* R} (h : a.comp G.fam.toW = b.comp G.fam.toW) (k : a.comp G.fam.sW = b.comp G.fam.sW) : a = b := 
  Algebra.TensorProduct.ringHom_ext h k

theorem squares {A A' A'' T T' T'' R : Type} [CommRing A] [CommRing A'] [CommRing A''] [CommRing T] [CommRing T'] [CommRing T''] [CommRing R]
    (i : T →+* A) (i' : T' →+* A') (i'' : T'' →+* A'') (k : A →+* R) {f : T' →+* T} {f' : T'' →+* T'} {f'' : T'' →+* T}
    {j : A' →+* A} {j' : A'' →+* A'} {j'' : A'' →+* A}
    (a : ∀ t, j (i' t) = i (f t)) (b : ∀ t, j' (i'' t) = i' (f' t)) (c : ∀ t, j'' (i'' t) = i (f'' t)) (e : f'' = RingHom.comp f f') :
    (k.comp j'').comp i'' = ((k.comp j).comp j').comp i'' := by ext; simp [a, b, c, e]

set_option maxHeartbeats 800000 in
theorem exists_trans (hF : FamilyTheorems) (hM : AuxiliaryFamilyStatements) {l : DatumLiesOver G.D G'.D} {l'' : DatumLiesOver G.D G''.D} {f f'' j j''} (h : IsFamilyBaseChangeMap G'.fam G.fam l f)
    (h'' : IsFamilyBaseChangeMap G''.fam G.fam l'' f'') (o : IsLinearExtensionOverW G G' f j) (o'' : IsLinearExtensionOverW G G'' f'' j'') (s : ∀ s, j (G'.fam.sW s) = G.fam.sW (iwasawaAlgebraMap (.id _) l.ν l.cont s))
    (s'' : ∀ s, j'' (G''.fam.sW s) = G.fam.sW (iwasawaAlgebraMap (.id _) l''.ν l''.cont s)) (e : ∃ l' : DatumLiesOver G'.D G''.D, l''.ν = l.ν.comp l'.ν)
    {X : Z.Family Bz K G'.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G''.fam.HeckeRingScalarExtension} (hX : X.IsClassicalPointFamily G'.fam) (hX' : X'.IsClassicalPointFamily G''.fam) {R : Type} [CommRing R] (k : G.fam.HeckeRingScalarExtension →+* R) :
    ∃ i, k.comp j'' = (k.comp j).comp i ∧ X.OnOpen X' i Z.Form.IsBC := by
  refine e.elim fun l' e => (exists_baseChangeMap (G := G') (G' := G'') hF hM l').elim fun f' h' => (exists_isLinearExtensionOverW h').elim fun j' x => ?_
  have o' := x.1
  have s' := x.2
  have A := squares G.fam.toW G'.fam.toW G''.fam.toW k o.toW o'.toW o''.toW (baseChangeMap_trans hF hM h h' h'' e)
  have S := squares G.fam.sW G'.fam.sW G''.fam.sW k s s' s'' (RingHom.ext fun s => by
    rw [RingHom.comp_apply]; exact (iwasawaAlgebraMap_comp l.cont l'.cont l''.cont e s).symm)
  exact ⟨j', tw_ext A S, onOpen hF hM h' o' hX hX'⟩

end ArtinSoluble.Main.LayerFamilies
