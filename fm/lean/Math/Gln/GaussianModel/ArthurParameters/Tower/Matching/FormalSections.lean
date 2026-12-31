import Gln.GaussianModel.ArthurParameters.Tower.Defs
import Gln.GaussianModel.ArthurParameters.Tower.Matching.LinearSystems
import Gln.GaussianModel.ArthurParameters.Tower.Matching.LocalSplitting

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Variety Average GrMod Spectator

noncomputable section

theorem leftExact_iff {G B σ : Type} [AddCommGroup G] [Ring B] [SetLike σ B] {𝒜 : G → σ} {C : Type*} [Category C] [Abelian C] {L M N : GrMod 𝒜 C}
    {u : L ⟶ M} {v : M ⟶ N} : Mono u ∧ Lift.Exact u v ↔ ∀ g, Mono (u.app g) ∧ Lift.Exact (u.app g) (v.app g) :=
  ⟨fun h g => leftExact_map h (eval 𝒜 C g), fun h => ⟨(mono_iff u).2 (h · |>.1), hom_ext (h · |>.2.1), (exact_iff _).2 (h · |>.2.2)⟩⟩

variable {k K : Type} [Field k] [Field K] [Algebra k K] {P : Variety k} [P.Projective]

section

variable {C : Type} [SmallCategory C] [Abelian C] {L M N : P.Sheaf C} (T : Set P.Point) [HasSat T M] {u : L ⟶ M} {v : M ⟶ N}

theorem sat_square (u : L ⟶ M) : (M.toSatOn T).el.hom ∘ₗ u.el.hom = (satMap T u).el.hom ∘ₗ (L.toSatOn T).el.hom := by
  have := congr(modMap (FreydMitchellEmbedding C) $(toSatOn_satMap (Z := T) u))
  rw [modMap_comp, modMap_comp] at this
  exact congr($(this).hom).symm

theorem injOn_sat (h : Mono u) : P.InjOn T (satMap T u).el.hom := by
  have := (M.isoNear_toSatOn T).isoOn.inj.comp (.of_injective ((mono_iff_mod (FreydMitchellEmbedding C) u).1 h) : P.InjOn T u.el.hom)
  rw [sat_square] at this
  exact this.of_comp_right (isoOn_iff.1 (L.isoNear_toSatOn T).isoOn).2

variable [HasSat T L]

theorem mono_sat (h : Mono u) : Mono (satMap T u) := (mono_iff_mod (FreydMitchellEmbedding C) _).2 ((L.saturated T).injective (injOn_sat T h))

theorem leftExact_sat [HasSat T N] (h : Mono u ∧ Lift.Exact u v) : Mono (satMap T u) ∧ Lift.Exact (satMap T u) (satMap T v) := by
  have w : satMap T u ≫ satMap T v = 0 := by rw [← satMap_comp, h.2.zero, satMap_zero]
  refine ⟨mono_sat T h.1, w, (exact_iff_mod (FreydMitchellEmbedding C) _).2 fun m => ⟨fun z => ?_, by rintro ⟨m, rfl⟩; simpa using congr(modMap (FreydMitchellEmbedding C) $w m)⟩⟩
  have a : P.ExactOn T u.el.hom v.el.hom := .of_exact ((exact_iff_mod (FreydMitchellEmbedding C) _).1 h.2.2)
  rw [← (N.isoNear_toSatOn T).isoOn.inj.exactOn_comp, sat_square, ← (M.isoNear_toSatOn T).isoOn.exactOn_comp, sat_square] at a
  refine (L.saturated T).exists_eq (M.saturated T) (injOn_sat T h.1) fun x i =>
    (M.satOn T).el.exists_form_of_deg (S := (satMap T u).el.hom.range) (T := (satMap T v).el.hom.ker) (fun _ m _ z => ?_) z
  obtain ⟨c, n, t, e⟩ := (Point.exact_iff.1 (a x i)).2 m z
  exact ⟨c, n, _, e⟩

end

variable {r : ℕ} {𝔏 : (base k r).Alg}

theorem isSum_proj {ι : Type} [Fintype ι] (F : ι → Spectator.Sheaf 𝔏) : IsSum (Sheaf.proj F) :=
  ⟨_, Sheaf.total F, Sheaf.single_proj F, fun _ _ n => Sheaf.single_proj_of_ne F n.symm⟩

theorem solves_map {A : Type*} [Category A] [Abelian A] (F : Spectator.Sheaf 𝔏 ⥤ A) [F.Additive] {S : Set ℕ}
    (exact : ∀ {L M N} {u : L ⟶ M} {v : M ⟶ N}, Sheaf.LeftExact S u v → Mono (F.map u) ∧ Lift.Exact (F.map u) (F.map v)) {ι κ α : Type} [Fintype ι]
    [Fintype κ] [Fintype α] {X : Spectator.Sheaf 𝔏} {Y : ι → Spectator.Sheaf 𝔏} {Z : κ → Spectator.Sheaf 𝔏} (σ : α → κ → ι) (u : ∀ i, X ⟶ Y i)
    (v : ∀ a k, Y (σ a k) ⟶ Z k) (zero : ∀ x k, ∑ a, (v a k).hom ((u _).hom x) = 0)
    (inj : ∀ j ∈ S, ∀ x ∈ X.mod.deg (j : ℤ), (∀ i, (u i).hom x = 0) → x = 0)
    (lift : ∀ j ∈ S, ∀ y : ∀ i, (Y i).mod, (∀ i, y i ∈ (Y i).mod.deg (j : ℤ)) → (∀ k, ∑ a, (v a k).hom (y _) = 0) →
      ∃ x ∈ X.mod.deg (j : ℤ), ∀ i, (u i).hom x = y i) : Solves σ (fun i => F.map (u i)) fun a k => F.map (v a k) := by
  have key (y k) : (∑ a, Sheaf.proj Y _ ≫ v a k).hom y = ∑ a, (v a k).hom (y _) := by rw [Sheaf.sum_hom, LinearMap.sum_apply]; rfl
  exact (solves_iff (isSum_proj Y) (isSum_proj Z) (f := Sheaf.lift u) (g := Sheaf.lift fun k => ∑ a, Sheaf.proj Y _ ≫ v a k) (fun _ => rfl) (fun _ => rfl) F).2 <|
    exact ⟨Sheaf.hom_ext fun x => funext fun k => (key _ k).trans (zero x k), fun j m x d z => inj j m x d (congrFun z),
      fun j m y d z => (lift j m y (d · trivial) fun k => (key y k).symm.trans (congrFun z k)).imp fun _ => .imp_right funext⟩

variable {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ] {B : P.Params} [B.Good π.I]
  {R : Roots B} {β : B.generic.CMBound} {b : ℕ} {d : P.Point → P.Mod → ℝ} {w : ℝ} {C : LenCat K} (L : Lifts π 𝒞 R 𝔏 β b d w C) (Q : π.Patch)
  {X M N : Spectator.Sheaf 𝔏} {u : X ⟶ M} {v : M ⟶ N}

instance : HasSat (horizontal B π.I) (L.E.obj N) := (L.generic N).hasSat π.I

instance : ((L.E.obj N).tensor (P.O.quot Q.J)).IsRegular := (L.col N).regular.out _ (onPatch Q).supp_subset

variable (N) in
@[reducible] def lifted : Lifted C R π 𝒞 :=
  haveI := (L.generic N).isRegular
  ⟨L.a, L.E.obj N, L.col N, L.below N, fun V => (L.generic N).saturated_sec π.I V.supp_subset⟩

@[reducible] def formal : Spectator.Sheaf 𝔏 ⥤ P.Sheaf C where
  obj N := (L.E.obj N).satOn (horizontal B π.I)
  map f := satMap _ (L.E.map f)

instance : (formal L).Additive where

@[reducible] def jets : Spectator.Sheaf 𝔏 ⥤ P.Sheaf (Coloured 𝒞 C) where
  obj N := colour ((L.E.obj N).sec (P.O.quot Q.J)) ((L.col N).e (onPatch Q)) (fun b => ((L.col N).space (onPatch Q) b).rules) ((L.col N).bounded (onPatch Q))
  map f := ⟨fun b => ⟨((L.E.map f).sec (P.O.quot Q.J)).app b, fun A => GrMod.congr_app (L.natural f (onPatch Q) A) b⟩,
    fun a b x => Coloured.hom_ext (((L.E.map f).sec (P.O.quot Q.J)).comm a b x)⟩
  map_id N := GrMod.hom_ext fun b => Coloured.hom_ext (GrMod.congr_app (show (L.E.map (𝟙 N)).sec (P.O.quot Q.J) = 𝟙 _ by simp [Hom.sec]) b)
  map_comp f g := GrMod.hom_ext fun b => Coloured.hom_ext
    (GrMod.congr_app (show (L.E.map (f ≫ g)).sec (P.O.quot Q.J) = (L.E.map f).sec _ ≫ (L.E.map g).sec _ by simp [Hom.sec]) b)

variable (N) in
@[reducible] def toJets : (formal L).obj N ⟶ ((jets L Q).obj N).map (Coloured.forget 𝒞 C) :=
  ⟨((L.E.obj N).jet _ (P.O.toQuot Q.J)).app, ((L.E.obj N).jet _ (P.O.toQuot Q.J)).comm⟩

theorem toJets_natural (f : M ⟶ N) (a) : ((formal L).map f).app a ≫ (toJets L Q N).app a = (toJets L Q M).app a ≫ (((jets L Q).map f).app a).f :=
  GrMod.congr_app (((lifted L N).saturated (onPatch Q)).satMap_jet (P.O.toQuot Q.J) ((lifted L M).saturated (onPatch Q)) (L.E.map f)) a

theorem leftExact_formal (h : Sheaf.LeftExact (.Iic b) u v) : Mono ((formal L).map u) ∧ Lift.Exact ((formal L).map u) ((formal L).map v) :=
  leftExact_sat _ (leftExact_iff.2 fun g => ⟨L.mono h.inj g, L.exact h g⟩)

omit [B.Good π.I] in
theorem onto (h : Sheaf.Short (.Iic b) u v) : Onto β (L.E.map v) :=
  ⟨L.generic _, L.generic _, L.onto h, _, L.E.map u, L.generic _, fun g => ⟨L.mono h.inj g, L.exact h.toLeftExact g⟩⟩

end

end ArthurParameters.Tower.Match
