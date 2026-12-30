import Gln.GaussianModel.Cohomology.Classes.Pushforward
import Gln.GaussianModel.Cohomology.Classes.Pullback
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Defs
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps

namespace GaussianCohomology.Identify
open RamanujanBound Variety Function Filter CategoryTheory

variable {k : Type} [Field k] {X Y : Variety k} {f : Map Y X} {M N : Y.Mod}

theorem of_ray {h : X.G} (hX : X.Polarises h) (hY : Y.Polarises (f.deg h))
    (b : ∀ᶠ n : ℕ in atTop, Set.BijOn f.ring (X.deg (n • h)) (Y.deg (n • f.deg h))) : f.Identifies := by
  obtain ⟨m, gen, pos⟩ := (hX.ample.generated.and (eventually_gt_atTop 0)).exists
  obtain ⟨n, b⟩ := eventually_atTop.1 b
  replace b (j : ℕ) : Set.BijOn f.ring (X.deg (n • h + j • h)) (Y.deg (f.deg (n • h + j • h))) := by simpa [add_smul] using b (n + j) (by omega)
  have val (a : X.A) : f.pullStructureSheafIso.hom (f.fromPush (f.pull X.O) (f.unit X.O a)) = f.ring a :=
    (congrArg f.pullStructureSheafIso.hom.hom (f.fromPush_pushLift ..)).trans (f.pullStructureSheafIso_toPull a)
  refine ⟨(Ideal.map_mono (generated_iff.1 gen)).trans ((Ideal.map_radical_le _).trans (Ideal.radical_le_radical_iff.2 ?_)), ⟨h, hY.ample⟩,
    (Mod.isoOn_univ _).2 ⟨Mod.null_of_ray (M := .ker (f.unit X.O)) (g := n • h) hX.ample fun j => eq_bot_iff.2 fun a ha => Subtype.ext ?_,
      Mod.null_of_ray (M := .coker (f.unit X.O)) (g := n • h) hX.ample fun j => Mod.quot_deg_eq_bot fun x hx => ?_⟩⟩
  · exact Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun a ha => hY.irrelevant pos (by simpa using f.map_mem ha))
  · refine (b j).injOn ha (zero_mem _) ((val a.1).symm.trans ?_)
    rw [LinearMap.mem_ker.1 a.2]; simp
  · obtain ⟨a, ha, e⟩ := (b j).surjOn (f.pullStructureSheafIso.hom.map_mem (f.fromPush_mem hx))
    exact ⟨a, f.push_eq ((f.unit X.O).map_mem ha) hx ((Mod.equiv f.pullStructureSheafIso).injective ((val a).trans e))⟩

theorem unit_natural (f : Map Y X) {M N : X.Mod} (u : M ⟶ N) : (f.pushMap (f.pullMap u)).hom ∘ₗ (f.unit M).hom = (f.unit N).hom ∘ₗ u.hom :=
  congrArg Variety.Mod.Hom.hom (f.adjunction.unit.naturality u).symm

variable (e : f.Identifies)
include e

theorem isoOn_unit (M : X.Mod) : X.IsoOn .univ (f.unit M).hom := by
  have iso {A B : X.Mod} (i : A ≅ B) : X.IsoOn .univ i.hom.hom := .of_bijective (Mod.equiv i).bijective
  have comp {A B C : X.Mod} {u : A ⟶ B} {v : B ⟶ C} (a : X.IsoOn .univ u.hom) (b : X.IsoOn .univ v.hom) : X.IsoOn .univ (u ≫ v).hom := b.comp a
  obtain ⟨u, i, one⟩ : ∃ u : X.O ⟶ f.push Y.O, X.IsoOn .univ u.hom ∧ f.fromPush Y.O (u 1) = 1 :=
    ⟨_, comp e.iso (iso (f.pushCongr f.pullStructureSheafIso)), (f.fromPush_pushMap f.pullStructureSheafIso.hom _).trans
      ((congrArg f.pullStructureSheafIso.hom.hom (f.fromPush_pushLift ..)).trans ((f.pullStructureSheafIso_toPull 1).trans (map_one _)))⟩
  rw [show f.unit M = M.tensorRid.symm.hom ≫ Mod.tensorMap (𝟙 M) u ≫ f.projection Y.O M ≫ (f.pushCongr (f.pull M).tensorRid).hom from
    f.push_ext fun m => (f.fromPush_pushLift ..).trans <| .symm <| (f.fromPush_pushMap (f.pull M).tensorRid.hom _).trans <|
      (congrArg (f.pull M).tensorRid.hom.hom (f.fromPush_projection Y.O M m (u 1))).trans (by rw [one]; exact one_smul Y.A (f.toPull M m))]
  exact comp (iso _) (comp (i.lTensor M) (comp (.of_bijective (f.projection_bijective ..)) (iso _)))

theorem exists_section (y : Y.Point) {d : Y.G} {m : M} (hm : m ∈ M.deg d) : ∃ t ∉ y.ideal, ∃ g, ∃ x ∈ (f.push M).deg g, f.fromPush M x = t • m := by
  obtain ⟨h, hh⟩ := e.ample
  obtain ⟨n, t, ht, out⟩ := (hh y (-d)).exists
  exact ⟨t, out, n • h, (f.bijOn_fromPush M _).surjOn (M.smul_mem' ht hm (by simp))⟩

theorem injOn_of_push (u : M ⟶ N) (i : X.InjOn .univ (f.pushMap u).hom) : Y.InjOn .univ u.hom := Mod.injOn_of_deg u fun y _ d m hm z => by
  obtain ⟨t, out, g, x, hx, q⟩ := exists_section e y hm
  obtain ⟨s, n, z⟩ := (Mod.injOn_iff _).1 i (f.pt y) trivial x (f.push_eq ((f.pushMap u).map_mem hx) (zero_mem _) (by simp [q, z]))
  exact ⟨_, y.isPrime.mul_notMem (mt (f.mem_pt s.mem).2 n) out, by simpa [q, mul_smul] using congrArg (f.fromPush M) z⟩

theorem surjOn_of_push (u : M ⟶ N) (i : X.SurjOn .univ (f.pushMap u).hom) : Y.SurjOn .univ u.hom := Mod.surjOn_of_deg u fun y _ d m hm => by
  obtain ⟨t, out, g, x, hx, q⟩ := exists_section e y hm
  obtain ⟨s, n, w, z⟩ := (Mod.surjOn_iff _).1 i (f.pt y) trivial x
  exact ⟨_, y.isPrime.mul_notMem (mt (f.mem_pt s.mem).2 n) out, f.fromPush M w, by simpa [q, mul_smul] using congrArg (f.fromPush N) z⟩

theorem isoOn_counit (N : Y.Mod) : Y.IsoOn .univ (f.counit N).hom := by
  have one : (f.pushMap (f.counit N)).hom ∘ₗ (f.unit (f.push N)).hom = .id := congrArg Variety.Mod.Hom.hom (f.adjunction.right_triangle_components N)
  have i : X.IsoOn .univ (f.pushMap (f.counit N)).hom :=
    .of_comp_right (f := (f.unit (f.push N)).hom) (by rw [one]; exact .of_bijective bijective_id) (isoOn_unit e _).surj
  exact .mk (injOn_of_push e _ i.inj) (surjOn_of_push e _ i.surj)

theorem flatOn : f.FlatOn .univ := fun M N u i =>
  injOn_of_push e (f.pullMap u) ((injOn_congr (isoOn_unit e M) (isoOn_unit e N).inj (unit_natural f u)).1 (.of_injective i))

theorem acyclic (V : X.Mod) : f.Acyclic .univ V := RightExact.acyclic_of_injOn (T := f.rightExact) (U := .univ) (flatOn e) V

theorem finiteTor : f.FiniteTor := ⟨0, fun | V, i + 1, _ => (acyclic e V).null i⟩

variable [X.Projective] [Y.Projective] [f.Linear] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R]

theorem push_pull (x : ClassSpace X R) : ClassSpace.push f (ClassSpace.pull f x) = x := by
  have := finiteTor e
  refine congr($(ClassSpace.ext_sheaf (S := ClassSpace.push f ∘L ClassSpace.pull f) (T := .id ℝ (ClassSpace X R)) fun E s => ?_) x)
  rw [ContinuousLinearMap.comp_apply, ClassSpace.pull_cl f s (acyclic e _), ClassSpace.push_cl_of_le f e.irr_le (s.pull f (acyclic e _))]
  exact (Rep.like_of_isoOn (E := E) (F := (E.pull f).push f) ⟨f.unit E.toMod, fun r m => (LinearMap.congr_fun (unit_natural f (E.op r)) m).symm⟩
    (isoOn_unit e _)).cl.symm

theorem pull_push (y : ClassSpace Y R) : ClassSpace.pull f (ClassSpace.push f y) = y := by
  have := finiteTor e
  refine congr($(ClassSpace.ext_sheaf (S := ClassSpace.pull f ∘L ClassSpace.push f) (T := .id ℝ (ClassSpace Y R)) fun E s => ?_) y)
  rw [ContinuousLinearMap.comp_apply, ClassSpace.push_cl_of_le f e.irr_le s, ClassSpace.pull_cl f (ClassSpace.isSheaf_push_of_le f e.irr_le s) (acyclic e _)]
  exact (Rep.like_of_isoOn (E := (E.push f).pull f) (F := E)
    ⟨f.counit E.toMod, fun r => LinearMap.congr_fun (congrArg Variety.Mod.Hom.hom (f.adjunction.counit.naturality (E.op r)))⟩ (isoOn_counit e _)).cl

end GaussianCohomology.Identify
