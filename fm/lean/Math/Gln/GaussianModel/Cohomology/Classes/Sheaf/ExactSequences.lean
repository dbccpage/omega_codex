import Gln.GaussianModel.Cohomology.Classes.Sheaf.Defs
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Stalks
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution
import Gln.GaussianModel.Ramanujan.Cycles.Tor.EulerCharacteristic

namespace RamanujanBound.Variety.Rep
open CategoryTheory Function

variable {k : Type} [Field k] {X Y : Variety k} {Λ : Type} [Ring Λ] [Algebra k Λ] {E F G E' F' G' : X.Rep Λ} {u : E ⟶ F} {v : F ⟶ G} {g h : X.G}

noncomputable def isoH (u : E ⟶ F) (h : X.IsoOn .univ u.hom) (i : ℕ) : E.H i ≅ F.H i := isoOfBijective (mapH u i) (Mod.mapH_bijective (f := u.mod) h i)

noncomputable def partEquiv (e : E ≅ F) (g : X.G) : E.Part g ≃ₗ[Λ] F.Part g :=
  .ofBijective (e.hom.part g) ⟨part_injective (bijective_iso e).1 g, part_surjective (bijective_iso e).2 g⟩

theorem like_of_isoOn (u : E ⟶ F) (h : X.IsoOn .univ u.hom) : E.Like F := ⟨isoH u h 0⟩

theorem like_of_null (u : E ⟶ F) (h : X.Null u.hom.ker) (h' : X.Null (F ⧸ u.hom.range)) : E.Like F :=
  like_of_isoOn u ((Mod.isoOn_univ u.mod).2 ⟨h, h'⟩)

theorem like_of_bijective (u : E ⟶ F) (h : Bijective u.hom) : E.Like F := like_of_isoOn u (.of_bijective h)
theorem like_of_iso (e : E ≅ F) : E.Like F := like_of_bijective _ (bijective_iso e)
theorem like_H (E : X.Rep Λ) : E.Like (E.H 0) := like_of_isoOn E.toH (X.isoOn_toH E _)

theorem like_of_mod (e : E.toMod ≅ F.toMod) (c : ∀ r, E.op r ≫ e.hom = e.hom ≫ F.op r) : E.Like F :=
  like_of_bijective ⟨e.hom, fun r m => congr($(c r).hom m)⟩ (Mod.equiv e).bijective

theorem like_of_nulls (a : X.Null E) (b : X.Null F) : E.Like F := like_of_null 0 (a.sub _) (b.quot _)

theorem torsion_of_ray (u : E ⟶ F) (hh : X.Ample h) (z : ∀ n : ℕ, ∀ m ∈ E.deg (g + n • h), u m = 0) (m : E) : u m ∈ X.torsion F :=
  map_mem_torsion (u.mod.hom.ker.liftQ u.hom le_rfl)
    (Mod.null_of_ray (M := E.toMod.quot u.mod.hom.ker) (g := g) hh (fun n => Mod.quot_deg_eq_bot (z n)) (Submodule.Quotient.mk m))

theorem null_ker_of_ray (u : E ⟶ F) (hh : X.Ample h) (b : ∀ n : ℕ, Injective (u.part (g + n • h))) : X.Null u.hom.ker :=
  Mod.null_of_ray (M := Mod.ker u.mod) (g := g) hh fun n => eq_bot_iff.2 fun m hm =>
    Subtype.ext congr($((map_eq_zero_iff _ (b n) (x := ⟨m.1, hm⟩)).1 (Part.ext m.2)).val)

theorem null_coker_of_ray (u : E ⟶ F) (hh : X.Ample h) (b : ∀ n : ℕ, Surjective (u.part (g + n • h))) : X.Null (F ⧸ u.hom.range) :=
  Mod.null_of_ray (M := Mod.coker u.mod) (g := g) hh fun n => Mod.quot_deg_eq_bot fun m hm => mem_range_part.1 (b n ⟨m, hm⟩)

theorem like_of_ray (u : E ⟶ F) (hh : X.Ample h) (b : ∀ n : ℕ, Bijective (u.part (g + n • h))) : E.Like F :=
  like_of_null u (null_ker_of_ray u hh fun n => (b n).1) (null_coker_of_ray u hh fun n => (b n).2)

theorem degreeCohomology_eq_bot_iff {i : ℕ} : E.cohomologyDegreePart i g = ⊥ ↔ Subsingleton ((E.H i).Part g) := (Part.subsingleton_iff (E := E.H i)).symm

namespace Like
@[refl] theorem refl (E : X.Rep Λ) : E.Like E := ⟨.refl _⟩
theorem symm (e : E.Like F) : F.Like E := e.map Iso.symm
theorem trans (e : E.Like F) (e' : F.Like G) : E.Like G := e.map2 Iso.trans e'

theorem congr {α : Sort*} (e : E.Like F) (P : X.Rep Λ → α) (h : ∀ (E F : X.Rep Λ) (u : E ⟶ F), X.IsoOn .univ u.hom → P E = P F) : P E = P F :=
  (h _ _ E.toH (X.isoOn_toH E _)).trans ((h _ _ e.some.hom (.of_bijective (bijective_iso _))).trans (h _ _ F.toH (X.isoOn_toH F _)).symm)

theorem apply {k' Λ' : Type} [Field k'] [Ring Λ'] [Algebra k' Λ'] {Y : Variety k'} (e : E.Like F) (T : X.Rep Λ → Y.Rep Λ')
    (h : ∀ (E F : X.Rep Λ) (u : E ⟶ F), X.IsoOn .univ u.hom → (T E).Like (T F)) : (T E).Like (T F) :=
  (e.congr (fun G => (T E).Like (T G)) fun _ _ u i => propext ⟨(·.trans (h _ _ u i)), (·.trans (h _ _ u i).symm)⟩).mp (refl _)

theorem twist (e : E.Like F) (g : X.G) : (E.twist g).Like (F.twist g) := e.apply (·.twist g) fun _ _ u => like_of_isoOn (twistMap u g)

theorem pull (e : E.Like F) (f : Map Y X) [f.Linear] : (E.pull f).Like (F.pull f) :=
  e.apply (·.pull f) fun _ _ u i => like_of_isoOn (pullMap u f) (IsoOn.pull (u := u.mod) f i)

theorem tensor (e : E.Like F) (V : X.Mod) : (E.tensor V).Like (F.tensor V) :=
  e.apply (·.tensor V) fun _ _ u i => like_of_isoOn (tensorMap u (𝟙 V)) (i.rTensor V)

theorem mod (e : E.Like F) : Mod.Like .univ E.toMod F.toMod :=
  (e.congr (fun G => Mod.Like .univ E.toMod G.toMod) fun _ _ u i =>
    propext ⟨(·.trans (.of_isoOn u.mod i)), (·.trans (Mod.Like.of_isoOn u.mod i).symm)⟩).mp (.of_iso (.refl _))

theorem isoH (e : E.Like F) (i : ℕ) : Nonempty (E.H i ≅ F.H i) :=
  (e.congr (fun G => Nonempty (E.H i ≅ G.H i)) fun _ _ u h =>
    propext ⟨.map (· ≪≫ Rep.isoH u h i), .map (· ≪≫ (Rep.isoH u h i).symm)⟩).mp ⟨.refl _⟩

theorem nonempty_cohomology_part_equiv (e : E.Like F) (i : ℕ) (g : X.G) : Nonempty ((E.H i).Part g ≃ₗ[Λ] (F.H i).Part g) := (e.isoH i).map (partEquiv · g)

theorem degreeCohomology_eq_bot_of_like (e : E.Like F) {i : ℕ} (z : E.cohomologyDegreePart i g = ⊥) : F.cohomologyDegreePart i g = ⊥ :=
  Rep.degreeCohomology_eq_bot_iff.2 ((e.nonempty_cohomology_part_equiv i g).some.toEquiv.subsingleton_congr.1 (Rep.degreeCohomology_eq_bot_iff.1 z))

theorem fine (e : E.Like F) (h : E.Fine g) : F.Fine g :=
  let ⟨z, _, _⟩ := h; ⟨fun i => e.degreeCohomology_eq_bot_of_like (z i), .equiv (e.nonempty_cohomology_part_equiv 0 g).some, .of_equiv (e.nonempty_cohomology_part_equiv 0 g).some⟩

theorem regularFrom (e : E.Like F) (r : E.RegularFrom h g) : F.RegularFrom h g := fun n => e.fine (r n)
theorem isSheaf (e : E.Like F) (h : E.IsSheaf) : F.IsSheaf := let ⟨h, g, a, r⟩ := h; ⟨h, g, a, e.regularFrom r⟩
end Like

theorem like_coker (h : X.ShortExact u.hom v.hom) : (coker u).Like G := by
  have z : u.mod.hom.range ≤ (v ≫ G.toH).hom.ker := by rintro _ ⟨m, rfl⟩; exact toH_eq_zero.2 (h.comp m)
  have i := X.isoOn_toH G .univ
  refine .trans ?_ G.like_H.symm
  refine like_of_isoOn (desc (v ≫ G.toH) z) (.mk ((exactOn_iff_injOn z).1 (i.inj.exactOn_comp.2 (h.exactOn (f := u.mod) (g := v.mod) _))) ?_)
  exact .of_comp (f := u.mod.hom.range.mkQ) (i.surj.comp (h.surjOn (f := u.mod) (g := v.mod) _))

namespace Short
theorem of_exact (u : E ⟶ F) (v : F ⟶ G) (i : Injective u.hom) (e : Exact u.hom v.hom) (s : Surjective v.hom) : E.Short F G :=
  ⟨_, _, _, u, v, ⟨i, e, s⟩, .refl _, .refl _, .refl _⟩

theorem congr (s : E.Short F G) (a : E.Like E') (b : F.Like F') (c : G.Like G') : E'.Short F' G' :=
  let ⟨_, _, _, u, v, s, x, y, z⟩ := s; ⟨_, _, _, u, v, s, a.symm.trans x, b.symm.trans y, c.symm.trans z⟩

theorem of_shortExact (u : E ⟶ F) (v : F ⟶ G) (h : X.ShortExact u.hom v.hom) : E.Short F G :=
  (of_exact (fromImage u) (toCoker u) Subtype.val_injective (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)).congr
    (like_of_isoOn (toImage u) (.mk (.of_comp (g := u.mod.hom.range.subtype) (h.injOn (f := u.mod) (g := v.mod) _))
      (.of_surjective (Mod.toImage_surjective u.mod)))).symm (.refl _) (like_coker h)

theorem of_on (u : E ⟶ F) (v : F ⟶ G) (i : X.InjOn .univ u.hom) (e : X.ExactOn .univ u.hom v.hom) (s : X.SurjOn .univ v.hom) : E.Short F G :=
  of_shortExact u v (.of_on (f := u.mod) (g := v.mod) i e s)

theorem of_ray (u : E ⟶ F) (v : F ⟶ G) (hh : X.Ample h) (e : ∀ n : ℕ, Injective (u.part (g + n • h)) ∧
    Exact (u.part (g + n • h)) (v.part (g + n • h)) ∧ Surjective (v.part (g + n • h))) : E.Short F G := by
  refine of_shortExact u v ⟨fun _ z => null_submodule.1 (null_ker_of_ray u hh fun n => (e n).1) z,
    torsion_of_ray (g := g) (u ≫ v) hh fun n m hm => congrArg Part.val ((e n).2.1.apply_apply_eq_zero ⟨m, hm⟩), fun m z a ha => ?_,
    null_quotient.1 (null_coker_of_ray v hh fun n => (e n).2.2)⟩
  refine (torsion_of_ray (g := g) (fromKer v ≫ toCoker u) hh (fun n m hm => ?_) ⟨m, z⟩ a ha).imp fun _ => (Submodule.Quotient.mk_eq_zero _).1
  exact (Submodule.Quotient.mk_eq_zero _).2 (mem_range_part.1 (((e n).2.1 ⟨m.1, hm⟩).1 (Part.ext m.2)))

theorem exists_exact (s : E.Short F G) : ∃ (u : E.H 0 ⟶ F.H 0) (v : F.H 0 ⟶ G.H 0), Injective u.hom ∧ Exact u.hom v.hom ∧ X.SurjOn .univ v.hom := by
  obtain ⟨E', F', G', u, v, s, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := s
  have t := ShortExact.of_exact (X := X) s.inj s.exact s.surj
  refine ⟨a.hom ≫ mapH u 0 ≫ b.inv, b.hom ≫ mapH v 0 ≫ c.inv, ((bijective_iso b.symm).1.comp t.injective).comp (bijective_iso a).1, ?_, ?_⟩
  · refine (bijective_iso a).2.comp_exact_iff_exact.2 ?_
    exact (LinearEquiv.conj_exact_iff_exact (X.mapH 0 u.hom) (c.inv.hom ∘ₗ X.mapH 0 v.hom) (Mod.equiv ((forget X Λ).mapIso b.symm))).2
      ((bijective_iso c.symm).1.comp_exact_iff_exact.2 (t.exact₂ 0))
  · exact ((SurjOn.of_surjective (bijective_iso c.symm).2).comp (f := X.mapH 0 v.hom)
      (.of_comp (f := X.toH F') ((X.isoOn_toH G' _).surj.comp (.of_surjective s.surj)))).comp (.of_surjective (bijective_iso b).2)

theorem exists_shortExact (s : E.Short F G) : ∃ (u : E.H 0 ⟶ F.H 0) (v : F.H 0 ⟶ G.H 0), X.ShortExact u.hom v.hom :=
  let ⟨u, v, i, e, s⟩ := s.exists_exact; ⟨u, v, .of_on (f := u.mod) (g := v.mod) (.of_injective i) (.of_exact e) s⟩

theorem twist (s : E.Short F G) (g : X.G) : (E.twist g).Short (F.twist g) (G.twist g) :=
  let ⟨_, _, _, u, v, s, a, b, c⟩ := s; ⟨_, _, _, twistMap u g, twistMap v g, ⟨s.1, s.2, s.3⟩, a.twist g, b.twist g, c.twist g⟩

end Short

theorem Like.syzygy {n : ℕ} (e : E.Like F) (h : E.Syzygy n) : F.Syzygy n := by
  cases n with
  | zero => exact e.isSheaf h
  | succ n => exact let ⟨L, Q, s, h⟩ := h; ⟨L, Q, s.congr e (.refl _) (.refl _), h⟩

theorem short_prod (E F : X.Rep Λ) : E.Short (E.prod F) F :=
  .of_exact (E.inl F) (E.snd F) LinearMap.inl_injective Exact.inl_snd LinearMap.snd_surjective

theorem short_ker (v : F ⟶ G) (s : X.SurjOn .univ v.hom) : (ker v).Short F G :=
  .of_shortExact (fromKer v) v (.ker ((Mod.surjOn_univ v.mod).1 s))

theorem short_coker (u : E ⟶ F) (i : X.InjOn .univ u.hom) : E.Short F (coker u) :=
  .of_shortExact u (toCoker u) (.coker ((Mod.injOn_univ u.mod).1 i))

theorem null_ker_id (E : X.Rep Λ) : X.Null (ker (𝟙 E)) := (Mod.injOn_univ (𝟙 E.toMod)).1 (.of_injective injective_id)

theorem Like.short (e : F.Like G) (n : X.Null E) : E.Short F G :=
  (short_ker (𝟙 F) (.of_surjective surjective_id)).congr (like_of_nulls F.null_ker_id n) (.refl _) e

variable {B : Type*} [AddCommGroup B] {P : X.Rep Λ → Prop} {μ : X.Rep Λ → B}

theorem AdditiveOn.of (like : ∀ E F : X.Rep Λ, E.Like F → P E → P F ∧ μ E = μ F)
    (add : ∀ (E F G : X.Rep Λ) (u : E ⟶ F) (v : F ⟶ G), Tor.Short u.mod v.mod → P E → P F → P G → μ F = μ E + μ G) : AdditiveOn P μ := by
  rintro E F G ⟨_, _, _, u, v, s, a, b, c⟩ x y z
  rw [(like _ _ a x).2, (like _ _ b y).2, (like _ _ c z).2]
  exact add _ _ _ u v s (like _ _ a x).1 (like _ _ b y).1 (like _ _ c z).1

theorem pi_induction {ι : Type} [Fintype ι] [DecidableEq ι] (L : ι → X.Rep Λ) (P : Finset ι → X.Rep Λ → Prop) (null : ∀ E : X.Rep Λ, X.Null E → P ∅ E)
    (step : ∀ s, ∀ i ∉ s, ∀ E F : X.Rep Λ, E.Short F (L i) → P s E → P (insert i s) F) : P .univ (pi L) := by
  suffices ∀ (s : Finset ι) (E : X.Rep Λ) (u : E ⟶ pi L), Injective u.hom → (∀ m, (∃ e, u e = m) ↔ ∀ i ∉ s, m i = 0) → P s E from
    this _ _ (𝟙 _) injective_id (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro E u i h
    have : Subsingleton E := subsingleton_of_forall_eq 0 fun e => (map_eq_zero_iff _ i).1 (funext fun j => (h _).1 ⟨e, rfl⟩ j (by simp))
    exact null _ .of_subsingleton
  | insert j s n ih =>
    intro E u i h
    refine step s j n _ _ (short_ker (u ≫ piProj L j) (.of_surjective fun m => ?_)) (ih _ (fromKer _ ≫ u) (i.comp Subtype.val_injective) fun m => ⟨?_, fun z => ?_⟩)
    · exact ((h (Pi.single j m)).2 (by simp +contextual)).imp fun _ e => (congrFun e j).trans (by simp)
    · rintro ⟨e, rfl⟩ l hl
      obtain rfl | d := eq_or_ne l j
      exacts [e.2, (h _).1 ⟨e.1, rfl⟩ l (by simp [d, hl])]
    · obtain ⟨e, rfl⟩ := (h m).2 fun l hl => z l fun a => hl (by simp [a])
      exact ⟨⟨e, z j n⟩, rfl⟩

end RamanujanBound.Variety.Rep
