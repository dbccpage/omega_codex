import Gln.ArtinConjecture.AllFields.SphereSpectrum.Layer
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.TubularNeighbourhood
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open CategoryTheory Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K L R G I J B : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G]
  [MulSemiringAction G K] [MulSemiringAction G L] [SmallCategory I] [SmallCategory J] [CommGroup B] {β : B →* R}
  {W : J → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)] {Q : I → Type}

abbrev pullVals (V : Vals N L R G W) (u : I ⥤ J) : Vals N L R G fun j => W (u.obj j) :=
  ⟨fun _ => V.π _, fun φ => V.σ (u.map φ), fun φ => V.map (u.map φ), by simp [V.σ_comp], by simp [V.map_id], by simp [V.map_comp], fun _ => V.mem _⟩

variable (Y : Side p L) (S : Set (Pl L)) (e : K →+* L) (P : BuildingTube N K G) (V : Vals N L R G fun j => Q j → R) (U : ∀ j, P.P → GA L N → Q j → Prop)

abbrev tubes (j : I) := P.tube Y e (U j) (coef S (cong p L N) (V.π j))

structure IsTubes : Prop where
  lev : IsGalLev G Y S
  eqv : ∀ (σ : G) a, e (σ • a) = σ • e a
  valid : ∀ j, (tubes Y S e P V U j).Valid
  proj : ∀ j, Module.Projective R (tubes Y S e P V U j).Ch
  supp : ∀ {i j} (φ : i ⟶ j) f a q, V.fn φ f a q ≠ 0 → ∃ a' q', f a' q' ≠ 0 ∧ ∀ x, U i x a' q' → U j (P.gal (V.σ φ) x) a q

namespace IsTubes
variable {Y S e P V U} (h : IsTubes Y S e P V U)
include h

theorem gk (σ : G) (γ : GeneralLinearOver K N) : generalLinearEmbeddingMap e (generalLinearEmbeddingMap (gal K σ) γ) = generalLinearEmbeddingMap (gal L σ) (generalLinearEmbeddingMap e γ) := by ext; exact h.eqv ..

theorem fn_ρ {i j} (φ : i ⟶ j) (γ f) : V.fn φ ((tubes Y S e P V U i).ρ γ f) = (tubes Y S e P V U j).ρ (generalLinearEmbeddingMap (gal K (V.σ φ)) γ) (V.fn φ f) :=
  funext fun a => congrArg (V.map φ ∘ f) (by beta_reduce; rw [map_mul, map_inv, h.gk, h.lev.adelicGeneralLinearMap_inv_emb])

theorem isMap {i j} (φ : i ⟶ j) : (tubes Y S e P V U i).IsMap (tubes Y S e P V U j) (generalLinearEmbeddingMap (gal K (V.σ φ))) (P.galoisActVertex (V.σ φ)) (V.fn φ) where
  act := P.galoisActVertex_actVx _
  lin _ _ := ⟨fun _ _ _ _ => funext fun _ => map_add (V.map φ) _ _, fun _ _ _ => funext fun _ => map_smul (V.map φ) _ _⟩
  eqv _ _ _ _ _ := h.fn_ρ ..
  null := by rintro _ _ _ _ rfl; exact funext fun _ => map_zero (V.map φ)
  sub s _ f m := by
    rw [P.mem_sub] at m ⊢
    refine ⟨h.lev.galFn_coef (V.mem φ) _ m.1, fun a q n => ?_⟩
    obtain ⟨a', q', n, k⟩ := h.supp φ f a q n
    obtain ⟨x, sh, u⟩ := m.2 _ _ n
    exact ⟨_, List.forall_mem_map.2 fun v m => ⟨x, sh v m, rfl⟩, k x u⟩

theorem scalars (β : B →* R) : IsTubes Y S e P (V.scalars β) fun j => U j.1 :=
  ⟨h.lev, h.eqv, fun j => h.valid j.1, fun j => h.proj j.1, fun φ f a q n => h.supp φ.1 f a q (right_ne_zero_of_mul (a := β φ.2) n)⟩

abbrev tubeLinearComplexDiagram : Pat.LinearComplexDiagram R I := V.systemLinearComplexDiagram (tubes Y S e P V U) h.valid (q := fun σ => generalLinearEmbeddingMap (gal K σ)) P.galoisActVertex P.galoisActVertex_one P.galoisActVertex_mul h.isMap

variable [Mean p R]

abbrev tubeDiagram (me : V.HasMeans p) : SystemDiagram p (A := fun j => GA L N → Q j → R) (tubes Y S e P V U) where
  q φ := generalLinearEmbeddingMap (gal K (V.σ φ))
  q_id _ _ := by rw [V.σ_id, gal_one]; rfl
  q_comp _ _ _ := by rw [V.σ_comp, gal_mul]; rfl
  toMeanDiagram := me.functionMeanDiagram
  act φ := P.galoisActVertex (V.σ φ)
  act_id _ _ := by rw [V.σ_id, P.galoisActVertex_one]
  act_comp _ _ _ := by rw [V.σ_comp, P.galoisActVertex_mul]
  valid j := ⟨h.valid j, fun _ _ => rfl, fun _ _ => .bot ⟨fun v m => ⟨(meanClosed_coef (me.closed j) _ _).mem v fun k => (m k).1,
    fun a u q n => mean_eq_zero (0 : Fin p) ((m 0).2 a u q n)⟩⟩ fun _ _ => .rfl⟩
  isMap := h.isMap
  eqv := h.fn_ρ

variable [Algebra (ZMod p) R] (me : (V.scalars β).HasMeans p)

theorem isMap_tubeDiagram_complex : IsMap (𝟭 _) ((h.scalars β).tubeDiagram me).cx (h.tubeLinearComplexDiagram.cx p β) 0 fun _ x => x :=
  { IsMap.id ((h.scalars β).tubeDiagram me).cx with nat := fun φ => map_smul_fn (β φ.2) (h.isMap φ.1) ((h.scalars β).isMap φ) }

variable [StableData p] [Stable p]

abbrev obj : Pat.Obj p β I := ⟨h.tubeLinearComplexDiagram, h.proj, (((h.scalars β).tubeDiagram me).lift 1).target (h.isMap_tubeDiagram_complex me) fun _ => quasiIso_id⟩

theorem sph {M H : Type} [Field M] [NumberField M] [Group H] [MulSemiringAction H M] [∀ j, Mean p (W j)] [∀ j, Module (ZMod p) (W j)] {X : Side p M} {T}
    {V' : Vals N M R H W} (me' : (V'.scalars β).HasMeans p) (lev : IsGalLev H X T) (pr : V'.IsProj X T) (u : I ⥤ J) (r : GeneralLinearOver K N →* GeneralLinearOver M N)
    (f : ∀ j, (GA L N → Q j → R) →ₗ[R] GA M N → W (u.obj j))
    (m : ∀ j, (tubes Y S e P V U j).IsMap (X.sys (coef T (cong p M N) (V'.π (u.obj j))) .univ) r (fun v => .plain (r v.g)) (f j))
    (hr : ∀ {i j} (φ : i ⟶ j) γ, r (generalLinearEmbeddingMap (gal K (V.σ φ)) γ) = generalLinearEmbeddingMap (gal M (V'.σ (u.map φ))) (r γ))
    (nat : ∀ {i j} (φ : i ⟶ j) a, f j (V.fn φ a) = V'.fn (u.map φ) (f i a)) (mn : ∀ j, IsMean p (f j)) :
    Sph (Pat.ix B u) (h.obj me).lift (me'.obj lev pr .univ).lift 0 fun j =>
      (tubes Y S e P V U j.1).map (X.sys (coef T (cong p M N) (V'.π (u.obj j.1))) .univ) (fun v => .plain (r v.g)) (f j.1) := by
  have k := (me'.layerChainDiagram lev .univ).sph_map 1 ((h.scalars β).tubeDiagram me) (Pat.ix B u) (r := r) (f := fun j => f j.1) (fun j => m j.1) (fun φ => hr φ.1)
    (fun φ v => Vx.ext (hr φ.1 v.g) (Set.image_empty _).symm) (fun φ _ _ a _ => (map_smul (f _) (β φ.2) (V.fn φ.1 a)).trans (congrArg (β φ.2 • ·) (nat φ.1 a)))
    fun j _ _ v _ => by rw [mn, sub_self]; exact zero_mem _
  rw [map_one] at k
  replace k := k.post (me'.sph_obj lev pr .univ (.inr rfl)) (add_zero 0)
  exact (StableData.Lift.sph_target _ (h.isMap_tubeDiagram_complex me) fun _ => quasiIso_id).cancel_source (fun _ => quasiIso_id)
    ((h.isMap_tubeDiagram_complex me).of_surjective (v := Pat.ix B u) Function.surjective_id inferInstance (fun _ => Function.surjective_id) k.isMap) k

end ArtinAllFields.SphereSpectrum.SmithTheory.IsTubes
