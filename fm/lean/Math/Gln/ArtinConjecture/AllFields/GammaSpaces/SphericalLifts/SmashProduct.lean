import Gln.ArtinConjecture.AllFields.GammaSpaces.TensorProduct.SmashProduct
open CategoryTheory MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum LiftTensorProduct
open SphericalLifts (lm isMap_comp)

variable {p : ℕ} [Fact p.Prime] {I J : Type} [SmallCategory I] [SmallCategory J]

namespace LiftTensorProduct
variable {X Y Z X' Y' : Cx p I} {a : GammaLift X} {b : GammaLift Y} {a' : GammaLift X'} {b' : GammaLift Y'}

@[irreducible] def smash (a : GammaLift X) (b : GammaLift Y) : GammaLift (auxComplex X Y) := (exists_tens p I).choose X Y a b

theorem smash_flat (A B : FlatGammaDiagram I) : IsSphericalQuasiIso (smash (fl p A) (fl p B)) (fl p (A ⊗ B)) (sh p A B) := by
  unfold smash; exact ⟨(exists_tens p I).choose_spec.1 A B, (isDiagramQuasiIso_sh p A B).2⟩

theorem smash_swap (a : GammaLift X) (b : GammaLift Y) : GSph (smash a b) (smash b a) 0 (swp X Y) := by
  unfold smash; exact (exists_tens p I).choose_spec.2.1 ..

theorem smash_right (a : GammaLift X) {e g} (h : GSph b b' e g) : TM (smash a b) (smash a b') e (fun _ x => x) g := by
  unfold smash; exact (exists_tens p I).choose_spec.2.2 a h

theorem smash_map {e f g} (k : GSph a a' 0 f) (h : GSph b b' e g) : TM (smash a b) (smash a' b') e f g :=
  have : TM (smash a b) (smash a' b) 0 f fun _ x => x := ⟨k.isMap, mp_id Y,
    sq_target (smash_swap a b) ⟨smash_swap a' b, quasiIso_tensorSwap⟩ (mp_tensorMap k.isMap (mp_id Y)) (smash_right b k).sph (tensorMap_tensorSwap k.isMap (mp_id Y))⟩
  this.comp (smash_right a' h)

protected theorem IsSphericalQuasiIso.smash {f g} (k : IsSphericalQuasiIso a a' f) (h : IsSphericalQuasiIso b b' g) : IsSphericalQuasiIso (smash a b) (smash a' b') (tensorComplexMap k.1.isMap.1 h.1.isMap.1) :=
  (smash_map k.1 h.1).sq k.2 h.2

theorem IsSphericalQuasiIso.comp {f g} (k : IsSphericalQuasiIso a b f) (h : IsSphericalQuasiIso b b' g) : IsSphericalQuasiIso a b' fun i x => g i (f i x) := ⟨k.1.comp h.1, (k.cx.comp h.cx).2⟩

theorem IsSphericalQuasiIso.comap {f} (k : IsSphericalQuasiIso a b f) (u : J ⥤ I) : IsSphericalQuasiIso (a.comap u) (b.comap u) fun j => f (u.obj j) := ⟨k.1.comap u, fun _ => k.2 _⟩

theorem smash_comap (a : GammaLift X) (b : GammaLift Y) (u : J ⥤ I) : GSph (smash (a.comap u) (b.comap u)) ((smash a b).comap u) 0 fun _ z => z := by
  have key {X Y X' Y' : Cx p I} {a : GammaLift X} {b : GammaLift Y} {a' : GammaLift X'} {b' : GammaLift Y'} {f g} (k : IsSphericalQuasiIso a a' f) (h : IsSphericalQuasiIso b b' g) :
      GSph (smash (a.comap u) (b.comap u)) ((smash a b).comap u) 0 (fun _ z => z) ↔
      GSph (smash (a'.comap u) (b'.comap u)) ((smash a' b').comap u) 0 fun _ z => z :=
    sq_iff ((k.comap u).smash (h.comap u)) ((k.smash h).comap u) (mp_id _) (mp_id _) fun _ _ => rfl
  obtain ⟨A, _, _, _, _, s, t⟩ := exists_flat a
  obtain ⟨B, _, _, _, _, s', t'⟩ := exists_flat b
  have : GSph (smash ((fl p A).comap u) ((fl p B).comap u)) ((fl p (A ⊗ B)).comap u) 0 fun j => sh p A B (u.obj j) :=
    (smash_flat (p := p) (u ⋙ A) (u ⋙ B)).1
  exact (key t t').1 ((key s s').2 (.cancel_target (e := 0) (mp_id _) ((smash_flat A B).comap u).1 ((smash_flat A B).comap u).2 this))

theorem smash_assoc (a : GammaLift X) (b : GammaLift Y) (c : GammaLift Z) : GSph (smash (smash a b) c) (smash a (smash b c)) 0 (asc X Y Z) := by
  have key {X Y Z X' Y' Z' : Cx p I} {a b c a' b' c' f g k} (r : IsSphericalQuasiIso a a' f) (s : IsSphericalQuasiIso b b' g) (t : IsSphericalQuasiIso c c' k) :
      GSph (smash (smash a b) c) (smash a (smash b c)) 0 (asc X Y Z) ↔ GSph (smash (smash a' b') c') (smash a' (smash b' c')) 0 (asc X' Y' Z') :=
    sq_iff ((r.smash s).smash t) (r.smash (s.smash t)) mp_asc mp_asc
      (ext_tmul₃ (isMap_comp ((r.smash s).smash t).cx.1 mp_asc rfl) (isMap_comp mp_asc (r.smash (s.smash t)).cx.1 rfl) fun _ _ _ _ => rfl)
  obtain ⟨A, _, _, _, _, r, r'⟩ := exists_flat a
  obtain ⟨B, _, _, _, _, s, s'⟩ := exists_flat b
  obtain ⟨C, _, _, _, _, t, t'⟩ := exists_flat c
  have u := ((smash_flat A B).smash (.id (fl p C))).comp (smash_flat _ _)
  have v := ((IsSphericalQuasiIso.id (fl p A)).smash (smash_flat B C)).comp (smash_flat _ _)
  refine (key r' s' t').1 ((key r s t).2 (sq_target u.1 v mp_asc (spherical_flat_chain_map (α_ A B C).hom)
    (ext_tmul₃ (isMap_comp u.cx.1 (isChainMapOverId_flat_chain_map p _) rfl) (isMap_comp mp_asc v.cx.1 rfl :) fun i x y z => ?_)))
  exact (congrArg (fun w => lf p (α_ A B C).hom i (sh p _ _ i w)) (tensorComplexMap_tmul ..)).trans ((sh_assoc p A B C i x y z).trans (congrArg (sh p _ _ i) rfl))
end LiftTensorProduct

def smashProductLift {X Y Z : Cx p J} (β : X.Tens Y Z) (a : GammaLift X) (b : GammaLift Y) : GammaLift Z := (smash a b).push (isDiagramQuasiIso_ofTens β)

theorem LiftTensorProduct.sq_smashProductLift {X Y Z : Cx p I} (β : X.Tens Y Z) (a b) : IsSphericalQuasiIso (smash a b) (smashProductLift β a b) (ofTens β) := ⟨.push .., (isDiagramQuasiIso_ofTens β).2⟩

theorem smashProductLift_map {u : I ⥤ J} {X Y Z : Cx p I} {X' Y' Z' : Cx p J} (β : X.Tens Y Z) (β' : X'.Tens Y' Z') {a b} {a' : GammaLift X'} {b' : GammaLift Y'} {e f g h}
    (hf : GSph a (a'.comap u) 0 f) (hg : GSph b (b'.comap u) e g) (hh : IsMap u Z Z' e h)
    (c : ∀ i x y, h i (β.mul i x y) = β'.mul _ (f i x) (g i y)) : GSph (smashProductLift β a b) ((smashProductLift β' a' b').comap u) e h := by
  have m : IsChainMapOverId Z (Z'.comap u) e h := ⟨⟨hh.add, hh.deg, hh.nat⟩, hh.comm⟩
  have v := (smash_comap a' b' u).comp ((sq_smashProductLift β' a' b').1.comap u)
  exact sq_source (sq_smashProductLift β a b) v (smash_map hf hg).sph m (ext_tmul (isMap_comp (isDiagramQuasiIso_ofTens β).1 m rfl) ((smash_map hf hg).sph.comp v).isMap c)

theorem smashProductLift_comm {X Y Z : Cx p I} (β : X.Tens Y Z) (β' : Y.Tens X Z) (a b)
    (h : ∀ i (m n : ℤ), ∀ x ∈ DifferentialGrading.X m, ∀ y ∈ DifferentialGrading.X n, β.mul i x y = (m * n).negOnePow • β'.mul i y x) :
    GSph (smashProductLift β a b) (smashProductLift β' b a) 0 fun _ z => z := by
  refine sq_source (sq_smashProductLift β a b) (sq_smashProductLift β' b a).1 (smash_swap a b) (mp_id Z)
    (ext_hom (isDiagramQuasiIso_ofTens β).1 (isMap_comp mp_tensorSwap (isDiagramQuasiIso_ofTens β').1 rfl) fun i m n x u y v => (h i m n x u y v).trans ?_)
  rw [swp, tensorSwapLinear_tmul u v, ofTens, map_zsmul, ← Int.coe_negOnePow_natCast]; rfl

theorem smashProductLift_assoc {X Y Z A B W : Cx p I} (α : X.Tens Y A) (α' : A.Tens Z W) (β : Y.Tens Z B) (β' : X.Tens B W) (a b c)
    (h : ∀ i x y z, α'.mul i (α.mul i x y) z = β'.mul i x (β.mul i y z)) :
    GSph (smashProductLift α' (smashProductLift α a b) c) (smashProductLift β' a (smashProductLift β b c)) 0 fun _ z => z := by
  have u := ((sq_smashProductLift α a b).smash (.id c)).comp (sq_smashProductLift α' _ _)
  have v := ((IsSphericalQuasiIso.id a).smash (sq_smashProductLift β b c)).comp (sq_smashProductLift β' _ _)
  exact sq_source u v.1 (smash_assoc a b c) (mp_id W) (ext_tmul₃ u.cx.1 (isMap_comp mp_asc v.cx.1 rfl :) h)

end ArtinAllFields.GammaSpaceModel
