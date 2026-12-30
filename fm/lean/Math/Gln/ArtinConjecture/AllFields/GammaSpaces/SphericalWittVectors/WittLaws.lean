import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.RigidLift
noncomputable section
open CategoryTheory Limits TensorProduct
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum
variable {p : ℕ} [Fact p.Prime] {I J : Type} [SmallCategory I] [SmallCategory J] {X Y Z : Cx p I}

namespace Witt

abbrev meanSpaceComplex (F : I ⥤ MeanSpace p) : Cx p I := cx0 (F ⋙ MeanSpace.toMod p)

def means (F : I ⥤ MeanSpace p) : (meanSpaceComplex F).Means where
  mean i := (F.obj i).mean
  deg := discrete_degreeZeroComplex _
  nat φ := (F.map φ).comm
  emb i := by
    obtain ⟨R, _, _, _, ι, h⟩ := (F.obj i).emb
    exact ⟨R, _, ι, (isReduced_iff_pow_one_lt p (Fact.out : p.Prime).one_lt).2 fun x h => pow_inj p (by rw [h, zero_pow (NeZero.ne p)]),
      CharP.cast_eq_zero R p, h⟩

abbrev meanSpaceFunctor (m : X.Means) : I ⥤ MeanSpace p where
  obj i := ⟨X.M i, m.mean i, by obtain ⟨R, _, ι, _, h, inj, e⟩ := m.emb i; exact MeanSpace.emb_of_reduced h ι inj _ e⟩
  map φ := ⟨(X.map φ).toZModLinearMap p, m.nat φ⟩
  map_id i := MeanSpace.hom_ext (X.map_id i)
  map_comp φ ψ := MeanSpace.hom_ext (X.map_comp φ ψ)

def meansComap (m : X.Means) (u : J ⥤ I) : (X.comap u).Means :=
  ⟨fun _ => m.mean _, fun _ => m.deg _, fun φ => m.nat (u.map φ), fun _ => m.emb _⟩

def MeanSpace.iso {A B : MeanSpace p} (f : A ⟶ B) (h : Function.Bijective f.f) : A ≅ B where
  hom := f
  inv := ⟨(LinearEquiv.ofBijective f.f h).symm, fun v => h.1 (by simp [f.comm])⟩
  hom_inv_id := MeanSpace.hom_ext (LinearEquiv.ofBijective f.f h).symm_apply_apply
  inv_hom_id := MeanSpace.hom_ext (LinearEquiv.ofBijective f.f h).apply_symm_apply

omit [Fact p.Prime] in
theorem MeanSpace.congr {A B : MeanSpace p} {f g : A ⟶ B} (h : f = g) (x) : f.f x = g.f x := by rw [h]

theorem isDiagramQuasiIso_of_meanSpace_iso {m : X.Means} {F : I ⥤ MeanSpace p} (e : meanSpaceFunctor m ≅ F) : IsDiagramQuasiIso X (meanSpaceComplex F) fun i x => (e.hom.app i).f x :=
  Disc.qis (X := X) (Y := meanSpaceComplex F) m.deg (discrete_degreeZeroComplex _) (fun i => (e.hom.app i).f) (fun φ => MeanSpace.congr (e.hom.naturality φ)) fun i =>
    by exact Function.bijective_iff_has_inverse.2 ⟨(e.inv.app i).f, MeanSpace.congr (e.hom_inv_id_app i), MeanSpace.congr (e.inv_hom_id_app i)⟩

theorem exists_cat (F : I ⥤ MeanSpace p) (F' : J ⥤ MeanSpace p) : ∃ (C : Type) (_ : SmallCategory C) (G : C ⥤ MeanSpace p) (_ : G.FullyFaithful)
    (u : I ⥤ C) (v : J ⥤ C), F = u ⋙ G ∧ F' = v ⋙ G ∧ Rigid ((G.prod G ⋙ MeanSpace.tensorF p) ⋙ MeanSpace.toMod p) := by
  obtain ⟨s, h⟩ := exists_rigid p
  exact ⟨_, _, inducedFunctor (Sum.elim (Sum.elim F.obj F'.obj) s), fullyFaithfulInducedFunctor _,
    { obj i := Sum.inl (.inl i)
      map φ := InducedCategory.homMk (F.map φ)
      map_id _ := InducedCategory.hom_ext (F.map_id _)
      map_comp _ _ := InducedCategory.hom_ext (F.map_comp _ _) },
    { obj i := Sum.inl (.inr i)
      map φ := InducedCategory.homMk (F'.map φ)
      map_id _ := InducedCategory.hom_ext (F'.map_id _)
      map_comp _ _ := InducedCategory.hom_ext (F'.map_comp _ _) }, rfl, rfl, h _ _⟩

def IsWitt (m : X.Means) (a : GammaLift X) : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (G : C ⥤ MeanSpace p) (u : I ⥤ C) (e : meanSpaceFunctor m ≅ u ⋙ G) (c : GammaLift (meanSpaceComplex G)),
    Rigid (G ⋙ MeanSpace.toMod p) ∧ GSph a (c.comap u) 0 fun i x => (e.hom.app i).f x

def MeanSpace.rid (A : MeanSpace p) : A.tensor (.ofRing p (ZMod p)) ≅ A :=
  (MeanSpace.iso (A := A) (B := A.tensor (.ofRing p (ZMod p))) ⟨(TensorProduct.rid (ZMod p) A).symm.toLinearMap, fun v =>
    Eq.trans (by simp) (MeanSpace.mean_tmul A (.ofRing p (ZMod p)) v fun _ => 1).symm⟩ (TensorProduct.rid (ZMod p) A).symm.bijective).symm

theorem exists_isWitt (m : X.Means) : ∃ a, IsWitt m a := by
  obtain ⟨F, F', ⟨e⟩⟩ : ∃ F F' : I ⥤ MeanSpace p, Nonempty (meanSpaceFunctor m ≅ F.prod' F' ⋙ MeanSpace.tensorF p) :=
    ⟨meanSpaceFunctor m, (Functor.const I).obj (.ofRing p (ZMod p)), ⟨NatIso.ofComponents (fun i => (MeanSpace.rid _).symm) fun _ => MeanSpace.hom_ext fun _ => rfl⟩⟩
  obtain ⟨C, _, G, -, u, v, rfl, rfl, r⟩ := exists_cat F F'
  obtain ⟨c⟩ := Rigid.nonempty r
  obtain ⟨a, h⟩ := GSph.exists_source (c.comap (u.prod' v)) (isDiagramQuasiIso_of_meanSpace_iso e).1 (isDiagramQuasiIso_of_meanSpace_iso e).2
  exact ⟨a, _, _, G.prod G ⋙ MeanSpace.tensorF p, u.prod' v, e, c, r, h⟩

theorem IsWitt.comap {m : X.Means} {a} (h : IsWitt m a) (v : J ⥤ I) : IsWitt (meansComap m v) (a.comap v) := by
  obtain ⟨C, _, G, u, e, c, r, h⟩ := h
  exact ⟨C, _, G, v ⋙ u, Functor.isoWhiskerLeft v e, c, r, h.comap v⟩

theorem IsWitt.gSph_of_isWitt {m : X.Means} {n : Y.Means} {a b} (ha : IsWitt m a) (hb : IsWitt n b) (f : meanSpaceFunctor m ⟶ meanSpaceFunctor n) :
    GSph a b 0 fun i x => (f.app i).f x := by
  obtain ⟨C, _, G, u, e, c, r, h⟩ := ha
  obtain ⟨C', _, G', u', e', c', r', h'⟩ := hb
  obtain ⟨E, _, H, ff, v, v', rfl, rfl, -⟩ := exists_cat G G'
  obtain ⟨w, -⟩ := exists_isWitt (means H)
  have k : GSph a (w.comap (u ⋙ v)) 0 fun i x => (e.hom.app i).f x := h.comp ((Rigid.gSph_id_of_rigid r c (w.comap v)).comap u)
  have k' : GSph b (w.comap (u' ⋙ v')) 0 fun i x => (e'.hom.app i).f x := h'.comp ((Rigid.gSph_id_of_rigid r' c' (w.comap v')).comap u')
  obtain ⟨α, hα⟩ := (ff.whiskeringRight I).map_surjective (X := u ⋙ v) (Y := u' ⋙ v') (e.inv ≫ f ≫ e'.hom)
  refine .cancel_target (Disc.isMap m.deg n.deg (fun i => (f.app i).f) fun φ => MeanSpace.congr (f.naturality φ)) k' (isDiagramQuasiIso_of_meanSpace_iso e').2 ?_
  convert k.comp (GSph.whisker w α) using 1
  exact funext₂ fun i x => (MeanSpace.congr (congr_app (e.eq_inv_comp.1 hα) i) x).symm

end Witt
open Witt

def sphericalWittLift (m : X.Means) : GammaLift X := (exists_isWitt m).choose

theorem isWitt_sphericalWittLift (m : X.Means) : IsWitt m (sphericalWittLift m) := (exists_isWitt m).choose_spec

theorem sphericalWittLift_map {u : I ⥤ J} {X : Cx p I} {Y : Cx p J} (m : X.Means) (n : Y.Means) {f} (hf : IsMap u X Y 0 f)
    (h : ∀ i v, f i (m.mean i v) = n.mean _ (f i ∘ v)) : GSph (sphericalWittLift m) ((sphericalWittLift n).comap u) 0 f :=
  (isWitt_sphericalWittLift m).gSph_of_isWitt ((isWitt_sphericalWittLift n).comap u)
    ⟨fun i => ⟨(AddMonoidHom.mk' (f i) (hf.add i)).toZModLinearMap p, h i⟩, fun _ _ φ => MeanSpace.hom_ext (hf.nat φ)⟩

theorem sphericalWittLift_tens (T : ∀ {J : Type} [SmallCategory J] {X Y Z : Cx p J}, X.Tens Y Z → GammaLift X → GammaLift Y → GammaLift Z)
    (hT : ∀ {J : Type} [SmallCategory J] {u : I ⥤ J} {X' Y' Z' : Cx p J} (β : X.Tens Y Z) (β' : X'.Tens Y' Z') {a b} {a' : GammaLift X'}
      {b' : GammaLift Y'} {f g h}, GSph a (a'.comap u) 0 f → GSph b (b'.comap u) 0 g → IsMap u Z Z' 0 h →
      (∀ i x y, h i (β.mul i x y) = β'.mul _ (f i x) (g i y)) → GSph (T β a b) ((T β' a' b').comap u) 0 h)
    (β : X.Tens Y Z) (l : X.Means) (m : Y.Means) (n : Z.Means)
    (h : ∀ i v w, n.mean i (fun k => β.mul i (v k) (w k)) = β.mul i (l.mean i v) (m.mean i w)) :
    GSph (T β (sphericalWittLift l) (sphericalWittLift m)) (sphericalWittLift n) 0 fun _ z => z := by
  refine IsWitt.gSph_of_isWitt (m := n) ?_ (isWitt_sphericalWittLift n) (𝟙 _)
  obtain ⟨F, F', f, g, e, he⟩ : ∃ (F F' : I ⥤ MeanSpace p) (f : meanSpaceFunctor l ⟶ F) (g : meanSpaceFunctor m ⟶ F') (e : meanSpaceFunctor n ≅ F.prod' F' ⋙ MeanSpace.tensorF p),
      ∀ i x y, (e.hom.app i).f (β.mul i x y) = (f.app i).f x ⊗ₜ[ZMod p] (g.app i).f y := by
    let e : (meanSpaceFunctor l).prod' (meanSpaceFunctor m) ⋙ MeanSpace.tensorF p ≅ meanSpaceFunctor n := NatIso.ofComponents
      (fun i => MeanSpace.iso (MeanSpace.desc (X := (meanSpaceFunctor l).obj i) (Y := (meanSpaceFunctor m).obj i) (Z := (meanSpaceFunctor n).obj i) (lift (β.mul i))
        fun v w => (h i v w).symm) (β.isTensorProduct i)) fun φ => MeanSpace.Hom.ext (ext' fun x y => (β.nat φ x y).symm)
    exact ⟨_, _, 𝟙 _, 𝟙 _, e.symm, fun i x y => MeanSpace.congr (e.hom_inv_id_app i) (x ⊗ₜ y)⟩
  obtain ⟨C, _, G, -, u, v, rfl, rfl, r⟩ := exists_cat F F'
  let β' : (meanSpaceComplex (CategoryTheory.Prod.fst C C ⋙ G)).Tens (meanSpaceComplex (CategoryTheory.Prod.snd C C ⋙ G)) (meanSpaceComplex (G.prod G ⋙ MeanSpace.tensorF p)) :=
    Disc.tens (discrete_degreeZeroComplex _) (discrete_degreeZeroComplex _) (discrete_degreeZeroComplex _) (fun j => TensorProduct.mk (ZMod p) (G.obj j.1) (G.obj j.2))
      (fun j => TensorProduct.isTensorProduct (ZMod p) (G.obj j.1) (G.obj j.2)) fun _ _ _ => rfl
  have q := (isDiagramQuasiIso_of_meanSpace_iso e).1
  exact ⟨_, _, G.prod G ⋙ MeanSpace.tensorF p, u.prod' v, e, T β' (sphericalWittLift (means _)) (sphericalWittLift (means _)), r,
    hT (u := u.prod' v) β β' ((isWitt_sphericalWittLift l).gSph_of_isWitt ((isWitt_sphericalWittLift _).comap (u.prod' v)) f)
      ((isWitt_sphericalWittLift m).gSph_of_isWitt ((isWitt_sphericalWittLift _).comap (u.prod' v)) g) ⟨⟨q.add, q.deg, q.nat⟩, q.comm⟩ (by exact he)⟩

theorem isWitt_discrete {α : Type} {X : Cx p (Discrete α)} (m : X.Means) (a : GammaLift X) : IsWitt m a :=
  ⟨_, _, meanSpaceFunctor m, 𝟭 _, .refl _, a.push (isDiagramQuasiIso_of_meanSpace_iso (.refl (meanSpaceFunctor m))), rigid_discrete _, GSph.push a (isDiagramQuasiIso_of_meanSpace_iso (.refl (meanSpaceFunctor m)))⟩

theorem Witt.unit_comm {U : Cx p I} {Y : Cx p J} (o : U.Unit) (n : Y.Means) {i j} (f : U.M i →ₗ[ZMod p] Y.M j)
    (h : n.mean j (fun _ => f (o.one i)) = f (o.one i)) (v) : f (o.mean i v) = n.mean j (f ∘ v) :=
  MeanSpace.comm_of_span (X := (meanSpaceFunctor o.toMeans).obj i) (Y := (meanSpaceFunctor n).obj j) f (fun _ : Unit => o.one i)
    (by rw [Set.range_const, Submodule.span_singleton_eq_top_iff]; exact (o.bijective i).2)
    (fun _ => (congrArg f (o.mean_one i)).trans h.symm) v

theorem sphericalWittLift_unit {α : Type} {u : I ⥤ Discrete α} {U : Cx p I} {U' : Cx p (Discrete α)} (o : U.Unit) (o' : U'.Unit) (a : GammaLift U') {f}
    (hf : IsMap u U U' 0 f) (h : ∀ i, f i (o.one i) = o'.one _) : GSph (sphericalWittLift o.toMeans) (a.comap u) 0 f :=
  (isWitt_sphericalWittLift _).gSph_of_isWitt ((isWitt_discrete o'.toMeans a).comap u)
    ⟨fun i => ⟨(AddMonoidHom.mk' (f i) (hf.add i)).toZModLinearMap p, unit_comm o o'.toMeans (j := u.obj i) _ (by simp [h, o'.mean_one])⟩,
      fun _ _ φ => MeanSpace.hom_ext (hf.nat φ)⟩

end ArtinAllFields.GammaSpaceModel
