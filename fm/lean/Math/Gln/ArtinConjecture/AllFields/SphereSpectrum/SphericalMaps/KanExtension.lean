import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.HomotopyColimits.StrictKanExtension
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.SphericalCalculus
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [Fact p.Prime]

structure IsKan (u : I ⥤ J) (X : Cx p I) (Y : Cx p J) (f : ∀ i, X.M i → Y.M (u.obj i)) : Prop where
  isMap : IsMap u X Y 0 f
  ex : ∃ (R : X.Res) (S : Y.Res) (g : _) (B : Type) (o : B → I) (x : _), IsMap u R.P S.P 0 g ∧ R.P.IsBasis o x ∧
    S.P.IsBasis (fun b => u.obj (o b)) (fun b => g _ (x b)) ∧ ∀ i y, S.ε _ (g i y) = f i (R.ε i y)

def IsCocartesianFibration (u : I ⥤ J) : Prop := ∀ i j (φ : u.obj i ⟶ j), ∃ (i' : I) (η : i ⟶ i') (α : u.obj i' ≅ j), u.map η ≫ α.hom = φ ∧
  ∀ k (θ : i ⟶ k) (ψ : u.obj i' ⟶ u.obj k), u.map η ≫ ψ = u.map θ → ∃! g, η ≫ g = θ ∧ u.map g = ψ

structure IsQuot (u : I ⥤ J) {Γ : I → Type} [∀ i, Group (Γ i)] (ι : ∀ i, Γ i →* CategoryTheory.End i) : Prop where
  obj : Surjective u.obj
  full : u.Full
  triv : ∀ i γ, u.map (ι i γ) = 𝟙 _
  free : ∀ {i j} (φ ψ : i ⟶ j), u.map φ = u.map ψ → ∃! γ, φ ≫ ι j γ = ψ

variable {u : I ⥤ J} {v : J ⥤ K} {X X' : Cx p I} {Y Y' : Cx p J} {Z : Cx p K} {f : ∀ i, X.M i → Y.M (u.obj i)}

theorem IsQuot.isCofib {Γ : I → Type} [∀ i, Group (Γ i)] {ι : ∀ i, Γ i →* CategoryTheory.End i} (h : IsQuot u ι) : IsCocartesianFibration u := by
  intro i j φ
  have := h.full
  obtain ⟨j, rfl⟩ := h.obj j
  obtain ⟨η, rfl⟩ := u.map_surjective φ
  refine ⟨j, η, .refl _, Category.comp_id _, fun k θ => u.map_surjective.forall.2 fun ψ e => ?_⟩
  obtain ⟨γ, a, un⟩ := h.free (η ≫ ψ) θ (by rwa [u.map_comp])
  refine ⟨ψ ≫ ι k γ, ⟨(Category.assoc _ _ _).symm.trans a, by simp [h.triv]⟩, fun g b => ?_⟩
  obtain ⟨δ, rfl, -⟩ := h.free ψ g b.2.symm
  rw [un δ ((Category.assoc _ _ _).trans b.1)]

def IsQuot.fib {Γ : I → Type} [∀ i, Group (Γ i)] {ι : ∀ i, Γ i →* CategoryTheory.End i} (h : IsQuot u ι) (i : I) :
    HomotopyColimitChains.Fib (SingleObj (Γ i)) u (u.obj i) :=
  ⟨SingleObj.functor (ι i), fun _ => .refl _, fun γ => (Category.comp_id _).trans (h.triv i γ), fun _ => h.full.1.forall.2 fun η =>
    ⟨.star _, η, Category.comp_id _, fun _ θ e => h.free η θ (e.symm.trans (Category.comp_id _))⟩⟩

theorem IsCocartesianFibration.exists_fib (h : IsCocartesianFibration u) (j : J) : ∃ (C : Type) (_ : SmallCategory C), Nonempty (HomotopyColimitChains.Fib C u j) := by
  let cat : SmallCategory (Σ i, u.obj i ≅ j) :=
    { Hom a b := {θ : a.1 ⟶ b.1 // u.map θ ≫ b.2.hom = a.2.hom}, id _ := ⟨𝟙 _, by simp⟩, comp a b := ⟨a.1 ≫ b.1, by simp [a.2, b.2]⟩ }
  refine ⟨_, cat, ⟨{ obj := Sigma.fst, map := Subtype.val }, Sigma.snd, fun θ => θ.2, fun i φ => ?_⟩⟩
  obtain ⟨i', η, α, e, un⟩ := h i j φ
  refine ⟨⟨i', α⟩, η, e, fun k θ a => ?_⟩
  obtain ⟨g, b, un⟩ := un k.1 θ (α.hom ≫ k.2.inv) (by rw [← Category.assoc, e, Iso.comp_inv_eq]; exact a.symm)
  exact ⟨⟨g, (Iso.eq_comp_inv _).1 b.2⟩, b.1, fun g' e => Subtype.ext (un _ ⟨e, (Iso.eq_comp_inv _).2 g'.2⟩)⟩

theorem isQuot_of_exact {N G H : Type} [Group N] [Group G] [Group H] (ι : N →* G) (q : G →* H) (inj : Injective ι) (ex : ι.range = q.ker)
    (su : Surjective q) : IsQuot q.toFunctor fun _ => (SingleObj.toEnd G).toMonoidHom.comp ι := by
  have (a b : G) (e : q a = q b) : ∃! γ, ι γ * a = b := by
    simp only [← eq_mul_inv_iff_mul_eq]
    exact inj.existsUnique_of_mem_range (ex.ge (show b * a⁻¹ ∈ q.ker by simp [e]))
  exact ⟨fun x => ⟨x, rfl⟩, ⟨su⟩, fun _ γ => ex.le ⟨γ, rfl⟩, this⟩

theorem Cx.Free.exists_kan (h : X.Free) (u : I ⥤ J) : ∃ Y f, IsKan u X Y f :=
  let ⟨Y, f, s⟩ := HomotopyColimitChains.exists_strict h u
  let ⟨B, o, x, a, b⟩ := s.ex
  ⟨Y, f, s.1, ⟨X, _, h, .id X, fun _ => quasiIso_id⟩, ⟨Y, _, s.free, .id Y, fun _ => quasiIso_id⟩, f, B, o, x, s.1, a, b, fun _ _ => rfl⟩

def HomotopyColimitChains.push {g} (R : X.Res) (m : IsMap (𝟭 I) X X' 0 g) (q : ∀ i, IsQuasiIsomorphism (g i)) : X'.Res :=
  ⟨R.P, fun i x => g i (R.ε i x), R.free, R.isMap.comp m, fun i => R.isMap.quasiIso_comp_of_isMap₂ m (R.qis i) (q i)⟩

namespace IsKan

theorem isKan_id_of_quasiIso {g} (m : IsMap (𝟭 I) X X' 0 g) (q : ∀ i, IsQuasiIsomorphism (g i)) : IsKan (𝟭 I) X X' g :=
  let ⟨B, o, x, h⟩ := X.res.free
  ⟨m, X.res, HomotopyColimitChains.push X.res m q, _, B, o, x, .id _, h, h, fun _ _ => rfl⟩

theorem push {a b g} (h : IsKan u X Y f) (ha : IsMap (𝟭 I) X X' 0 a) (qa : ∀ i, IsQuasiIsomorphism (a i)) (hb : IsMap (𝟭 J) Y Y' 0 b) (qb : ∀ j, IsQuasiIsomorphism (b j))
    (m : IsMap u X' Y' 0 g) (e : ∀ i x, b _ (f i x) = g i (a i x)) : IsKan u X' Y' g :=
  let ⟨R, S, g, B, o, x, n, r, s, k⟩ := h.ex
  ⟨m, HomotopyColimitChains.push R ha qa, HomotopyColimitChains.push S hb qb, g, B, o, x, n, r, s, fun i y => (congrArg (b _) (k i y)).trans (e _ _)⟩

theorem of_fibres (m : IsMap u X Y 0 f) (h : ∀ j, ∃ (C : Type) (_ : SmallCategory C) (F : HomotopyColimitChains.Fib C u j), HomotopyColimitChains.IsHocolim (X.comap F.w) (F.leg m)) :
    IsKan u X Y f := by
  obtain ⟨R⟩ := X.nonempty_res
  obtain ⟨Q, g, s⟩ := HomotopyColimitChains.exists_strict R.free u
  obtain ⟨ε, hε, e⟩ := s.exists_map (e := 0) (R.isMap.comp m)
  obtain ⟨B, o, x, a, b⟩ := s.ex
  refine ⟨m, R, ⟨Q, ε, s.free, hε, fun j => ?_⟩, g, B, o, x, s.1, a, b, e⟩
  obtain ⟨C, _, F, h⟩ := h j
  exact h ⟨R.P.comap F.w, fun _ => R.ε _, (F.strict s).1, ⟨⟨fun _ => R.isMap.add _, fun _ => R.isMap.deg _, fun _ => R.isMap.nat _⟩,
    fun _ => R.isMap.comm _⟩, fun _ => R.qis _⟩ _ _ (hε.lm j) (F.strict s).2 (hε.isHom j) fun c x => (hε.nat _ _).trans (congrArg _ (e _ x))

theorem tensor (h : IsKan u X Y f) (c : IsCocartesianFibration u) {W : Cx p J} (β : X.Tens (W.comap u) X') (β' : Y.Tens W Y') {g} (m : IsMap u X' Y' 0 g)
    (k : ∀ i x w, g i (β.mul i x w) = β'.mul _ (f i x) w) : IsKan u X' Y' g := by
  obtain ⟨R, S, t, B, o, x, n, r, s, e⟩ := h.ex
  obtain ⟨G, hG, eG⟩ := (R.P.tensorTens (W.comap u)).exists_tensor (S.P.tensorTens W) n (.comap W u)
  obtain ⟨a, ha, ea⟩ := (R.P.tensorTens (W.comap u)).exists_tensor β R.isMap (.id _)
  obtain ⟨b, hb, eb⟩ := (S.P.tensorTens W).exists_tensor β' S.isMap (.id _)
  exact (of_fibres hG fun j => let ⟨C, _, ⟨F⟩⟩ := c.exists_fib j; ⟨C, _, F, F.tensor ⟨n, B, o, x, r, s⟩ hG eG⟩).push
    ha (fun i => Cx.Tens.qis _ _ R.isMap (.id _) ha (ea i) (R.qis i) quasiIso_id) hb (fun j => Cx.Tens.qis _ _ S.isMap (.id _) hb (eb j) (S.qis j) quasiIso_id) m
    fun i => (R.P.tensorTens (W.comap u)).ext' _ _ (fun _ _ => by rw [hG.add, hb.add]) (fun _ _ => by rw [ha.add]; exact m.add _ _ _)
      fun x w => by rw [eG, eb, ea, e]; exact (k _ _ _).symm

variable [StableData p] [Stable p] {a : Lift X} {b : Lift Y} {c : Lift Z} {e : ℤ}

theorem exists_lift (h : IsKan u X Y f) (a : Lift X) : ∃ b : Lift Y, Sph u a b 0 f := by
  obtain ⟨R, S, g, B, o, x, m, r, s, e⟩ := h.ex
  obtain ⟨b, k⟩ := (Stable.kan I J).exists_kan (a.res R) m r s
  exact ⟨b.target S.isMap S.qis, (a.sph_res R).cancel_source (n := 0) R.qis h.isMap ((k.post (b.sph_target S.isMap S.qis)).congr e)⟩

theorem sph {g} (h : IsKan u X Y f) (s : Sph u a b 0 f) (m : IsMap v Y Z e g) (k : Sph (u ⋙ v) a c e fun i x => g _ (f i x)) : Sph v b c e g := by
  obtain ⟨R, S, t, B, o, x, n, r, r', eq⟩ := h.ex
  have st : HomotopyColimitChains.Strict u R.P S.P t := ⟨n, B, o, x, r, r'⟩
  have ht : Sph u (a.res R) (b.res S) 0 t :=
    (b.sph_res S).cancel_target (n := 0) S.qis n ((s.pre (a.sph_res R)).congr fun i y => (eq i y).symm)
  refine (b.sph_res S).cancel_source (n := e) S.qis m (sph_comap_iff.1 ((Stable.kan I J).rigid S.free R.free ht ((c.comap v).sph_comap u) (sph_id _)
    (fun _ _ w hw => (st.exists_map (isMap_comap.1 hw)).imp fun _ h => ⟨h.1, Null.zero.congr fun i y => (sub_eq_zero.2 (h.2 i y).symm).symm⟩)
    (fun _ _ w hw z => st.null hw (null_comap.1 z)) (isMap_comap.2 (S.isMap.comp m)) ?_))
  rw [← c.comap_comp]
  exact (sph_comap_iff.2 (k.pre (n := e) (a.sph_res R))).congr fun i y => congrArg (g _) (eq i y).symm

def lift (h : IsKan u X Y f) (a : Lift X) : Lift Y := (h.exists_lift a).choose

theorem sph_lift (h : IsKan u X Y f) (a : Lift X) : Sph u a (h.lift a) 0 f := (h.exists_lift a).choose_spec

theorem lift_eq (h : IsKan u X Y f) (s : Sph u a b 0 f) : h.lift a = b := (h.sph (h.sph_lift a) (.id Y) s).eq

end IsKan
end ArtinAllFields.SphereSpectrum
