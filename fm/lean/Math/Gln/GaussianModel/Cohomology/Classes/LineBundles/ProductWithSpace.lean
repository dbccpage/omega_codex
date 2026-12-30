import Gln.GaussianModel.Cohomology.Classes.Sheaf.Main
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Acyclic

noncomputable section
namespace GaussianCohomology.ClassSpace.Line
open RamanujanBound Variety Rep Function TensorProduct CategoryTheory

variable {k : Type} [Field k] {X Y : Variety k} {L M N : X.Mod} (Λ : Type) [Ring Λ] [Algebra k Λ] (V : Type) [AddCommGroup V] [Module k V] {g : X.G}

theorem null_copies (h : X.Null M) : X.Null (M.copies V) := fun x =>
  x.inductionOn (fun m v => map_mem_torsion ((AlgebraTensorModule.mk k X.A M V).flip v) (h m)) fun _ _ => add_mem

theorem exact_copies {u : L ⟶ M} {v : M ⟶ N} (e : Exact u.hom v.hom) : Exact (Mod.copiesMap u (.id (M := V))).hom (Mod.copiesMap v .id).hom :=
  Module.Flat.rTensor_exact V (f := u.hom.restrictScalars k) (g := v.hom.restrictScalars k) e

theorem isoOn_copies {u : M ⟶ N} (h : X.IsoOn .univ u.hom) : X.IsoOn .univ (Mod.copiesMap u (.id (M := V))).hom := by
  rw [Mod.isoOn_univ] at h ⊢
  refine ⟨null_submodule.2 fun x z => ?_, null_quotient.2 fun x a ha => ?_⟩
  · obtain ⟨y, rfl⟩ := (exact_copies V (u := M.incl u.hom.ker) u.hom.exact_subtype_ker_map x).1 z
    exact map_mem_torsion _ (null_copies (M := Mod.ker u) V h.1 y)
  · refine (null_copies (M := Mod.coker u) V h.2 (Mod.copiesMap (N.toQuot u.hom.range) .id x) a ha).imp fun n e => ?_
    exact (exact_copies V (v := N.toQuot u.hom.range) u.hom.exact_map_mkQ_range _).1 ((LinearMap.map_smul ..).trans e)

variable (M) in
theorem exists_isSum : ∃ (ι : Type) (u : ι → (M ⟶ M.copies V)) (p : ι → (M.copies V ⟶ M)), X.IsSum (fun j => (u j).hom) fun j => (p j).hom := by
  let b := Module.Free.chooseBasis k V
  refine ⟨_, fun j => ⟨(AlgebraTensorModule.mk k X.A M V).flip (b j), fun h => Mod.tmul_mem_times h _⟩,
    fun j => ⟨(AlgebraTensorModule.rid k X.A M).toLinearMap ∘ₗ AlgebraTensorModule.map .id (b.coord j), fun h =>
      Mod.times_induction h (fun _ h _ => Submodule.smul_mem _ _ h) fun _ _ a b => by rw [map_add]; exact add_mem a b⟩, by simp, fun x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | add x y a b => filter_upwards [a, b] with t a b; simp only [map_add, Finset.sum_add_distrib, a, b]
  | tmul m v =>
    filter_upwards [Filter.eventually_ge_atTop (b.repr v).support] with t l
    conv_rhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply_of_mem_supported k (s := t) l, tmul_sum]
    simp

theorem good_copies (h : M.Good g) : (M.copies V).Good g := let ⟨_, _, _, s⟩ := exists_isSum M V; s.good.2 fun _ => h

theorem acyclic_copies {f : Map Y X} (h : f.Acyclic .univ M) : f.Acyclic .univ (M.copies V) :=
  let ⟨_, u, p, s⟩ := exists_isSum M V; f.acyclic_of_retract (fun _ => h) (fun j => (p j).hom) (fun j => (u j).hom) s.sum

variable (f : Map Y X) [f.Linear]

theorem exists_semilinear {N : Y.Mod} (u : M →ₛₗ[f.ring] N) (h : ∀ g, ∀ m ∈ M.deg g, u m ∈ N.deg (f.deg g)) :
    ∃ w : M.copies V →ₛₗ[f.ring] N.copies V, (∀ m v, w (m ⊗ₜ v) = u m ⊗ₜ v) ∧ ∀ g, ∀ m ∈ (M.copies V).deg g, w m ∈ (N.copies V).deg (f.deg g) := by
  let w : M →ₗ[k] N := ⟨u.toAddHom, fun c m => show u (c • m) = c • u m by
    rw [← algebraMap_smul X.A, map_smulₛₗ, Map.Linear.commutes]; exact algebraMap_smul ..⟩
  have s (a : X.A) (x : M ⊗[k] V) : w.rTensor V (a • x) = f.ring a • w.rTensor V x :=
    x.inductionOn (fun m v => congrArg (· ⊗ₜ[k] v) (u.map_smulₛₗ a m)) fun _ _ a b => by simp only [smul_add, map_add, a, b]
  exact ⟨⟨(w.rTensor V).toAddHom, s⟩, fun _ _ => rfl, fun g x hx =>
    Mod.times_induction hx (fun m hm => Mod.tmul_mem_times (h g m hm)) fun _ _ a b => by rw [map_add]; exact add_mem a b⟩

variable [Module Λ V] [IsScalarTower k Λ V]

variable (M) in
theorem like_pull_times : ((M.times Λ V).pull f).Like ((f.pull M).times Λ V) := by
  obtain ⟨w, e, h⟩ := exists_semilinear V f (N := f.pull M) (f.toPull M) fun _ _ => f.toPull_mem
  let φ : V →ₗ[k] f.Pull M →ₗ[Y.A] f.Pull (M ⊗[k] V) :=
    ⟨⟨fun v => f.pullLin ((AlgebraTensorModule.mk k X.A M V).flip v), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp; exact f.toPull_smul (M := M.copies V) ..⟩
  have ext {T : Type} [AddCommGroup T] [Module Y.A T] (a b : f.Pull (M ⊗[k] V) →ₗ[Y.A] T)
      (h : ∀ m v, a (f.toPull _ (m ⊗ₜ v)) = b (f.toPull _ (m ⊗ₜ v))) : ∀ x, a x = b x := LinearMap.congr_fun <| by
    ext1 x; exact x.inductionOn h fun _ _ a b => by simp only [map_add, a, b]
  have c (r : Λ) := ext (f.descLin w ∘ₗ f.pullLin (M.actTimes Λ V r)) ((f.pull M).actTimes Λ V r ∘ₗ f.descLin w) fun m v => by
    simp only [LinearMap.comp_apply, Map.pullLin_toPull, Map.descLin_toPull, Mod.actTimes_tmul, e]; rfl
  have i : f.descLin w ∘ₗ AlgebraTensorModule.lift φ.flip = .id := by ext; simp [φ, e]
  exact like_of_bijective ⟨f.pullDesc _ _ w h, c⟩ (bijective_iff_has_inverse.2
    ⟨AlgebraTensorModule.lift φ.flip, ext (AlgebraTensorModule.lift φ.flip ∘ₗ f.descLin w) .id (by simp [φ, e]), LinearMap.congr_fun i⟩)

theorem like_push_times [X.Projective] (N : Y.Mod) : ((f.push N).times Λ V).Like ((N.times Λ V).push f) := by
  obtain ⟨w, e, h⟩ := exists_semilinear V f (f.fromPush N) fun _ _ => f.fromPush_mem
  obtain ⟨u, hu⟩ := f.exists_pushLift (N.copies V) _ w h
  have c (r : Λ) : ((f.push N).times Λ V).op r ≫ u = u ≫ f.pushMap ((N.times Λ V).op r) := f.push_ext fun x => by
    refine (hu _).trans (.trans ?_ ((f.fromPush_pushMap ((N.times Λ V).op r) (u x)).trans (congrArg _ (hu x))).symm)
    exact x.inductionOn (fun m v => by rw [e]; exact e m (r • v)) fun _ _ a b => by simp only [map_add, a, b]
  let v : (f.push N).times Λ V ⟶ (N.times Λ V).push f := ⟨u, fun r m => congr($(c r).hom m)⟩
  have b (g) : Bijective (v.part g) := by
    rw [← EquivLike.bijective_comp ((f.push N).timesPart Λ V g), ← EquivLike.comp_bijective _ ((N.times Λ V).pushPart f g)]
    convert (AlgebraTensorModule.congr (.refl Λ V) (f.pushLinearEquiv N g) ≪≫ₗ N.timesPart Λ V _).bijective
    refine funext fun x => x.inductionOn (fun v m => Rep.Part.ext ((hu _).trans (e m.1 v))) fun _ _ a b => ?_
    simp only [comp_apply, map_add] at a b ⊢; rw [a, b]
  exact like_of_ray (g := 0) v X.ample_pol fun _ => b _

variable {Λ} in
theorem like_push_H [X.Projective] {E : Y.Rep Λ} (h : E.Regular (f.deg X.pol) 0) : (E.push f).Like ((E.H 0).push f) := by
  refine like_of_ray (g := 0) (Rep.pushMap E.toH f) X.ample_pol fun n => ?_
  rw [← EquivLike.comp_bijective _ ((E.H 0).pushPart f _)]
  convert (bijective_toCohomology_part (E := E) (g := f.deg (0 + n • X.pol)) (by simpa using h n)).comp (E.pushPart f _).bijective using 1
  exact funext fun m => Rep.Part.ext (f.fromPush_pushMap E.toMod.toH m.1)

end GaussianCohomology.ClassSpace.Line
