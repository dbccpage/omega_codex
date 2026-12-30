import Gln.GaussianModel.ArthurParameters.Chow.DivisorsCommute
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HigherDirectImages
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FibreDimension

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
open CategoryTheory RamanujanBound.Variety.Mod Divisor
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Variety k} [X.Projective] [Y.Projective] (f : Map Y X) [f.Linear] {S : Set Y.Point} {T : Set X.Point}
  {y : Y.Point} {U V W : Y.Mod} {d : ℕ} {z z' : Cycle Y}

def direct : Cycle Y →ₗ[ℂ] Cycle X := Finsupp.linearCombination ℂ fun y => cycle X y.dim (f.push (y.sheaf.H 0))

theorem direct_eq (y : Y.Point) : direct f (.single y 1) = cycle X y.dim (f.push (y.sheaf.H 0)) := by simp [direct]

theorem push_H_on (o : V.IsCoherentSupportedIn S) (m : MapsTo f.pt S T) (i) : (f.push (V.H i)).IsCoherentSupportedIn T :=
  ⟨o.1.push_H f i, (o.1.supp_push_H f i).trans (m.mono_left o.2).image_subset⟩

theorem mapsTo_upTo : MapsTo f.pt (upTo d) (upTo d) := fun y => (f.dim_pt_le y).trans
theorem mapsTo_Ici : MapsTo f.pt (Ici y) (Ici (f.pt y)) := fun _ => f.pt_mono

theorem coker_push {u : U ⟶ V} {v : V ⟶ W} (E : Y.ShortExact u.hom v.hom) (o : W.IsCoherentSupportedIn (upTo d)) (low : (f.push (U.H 1)).IsCoherentSupportedIn {x | x.dim < d}) :
    (coker (f.pushMap (Mod.mapH u 0))).IsCoherentSupportedIn (upTo d) ∧ cycle X d (coker (f.pushMap (Mod.mapH u 0))) = cycle X d (f.push (W.H 0)) := by
  suffices ∀ {A B C D : X.Mod} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D), Exact a.hom b.hom → Exact b.hom c.hom → C.IsCoherentSupportedIn (upTo d) → D.IsCoherentSupportedIn {x | x.dim < d} →
      (coker a).IsCoherentSupportedIn (upTo d) ∧ cycle X d (coker a) = cycle X d C from
    this _ (f.pushMap (Mod.mapH v 0)) (f.pushMap (E.delta 0)) (f.pushMap_exact (E.exact₂ 0)) (f.pushMap_exact (E.exact₃ 0)) (push_H_on f o (mapsTo_upTo f) 0) low
  intro A B C D a b c p q o low
  let j : coker a ⟶ C := desc b _ p.linearMap_ker_eq.ge
  have inj : Injective j.hom := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ p.linearMap_ker_eq.symm)
  have e := (isAdditive_cycle d).image_add_image o j c (.of_exact fun m => (q m).trans ((Submodule.mkQ_surjective a.hom.range).exists (p := (j · = m))).symm)
  rw [(isAdditive_cycle d).image_of_injOn (o.of_injective j inj) j (.of_injective inj), cycle_eq_zero (low.sub c.hom.range), add_zero] at e
  exact ⟨o.of_injective j inj, e⟩

theorem cycle_push (o : V.IsCoherentSupportedIn (upTo d)) : cycle X d (f.push (V.H 0)) = direct f (cycle Y d V) := by
  have low {V : Y.Mod} (o : V.IsCoherentSupportedIn {y | y.dim < d}) := cycle_eq_zero (d := d) (push_H_on f o (fun y => (f.dim_pt_le y).trans_lt) 0)
  refine additive_eq_cycle (l := fun V => cycle X d (f.push (V.H 0))) ⟨fun n => low (.of_null n), fun {U V W} u v o i e s => ?_⟩ isUpperSet_upTo le_rfl _
    (fun y _ e => by rw [direct_eq, e]) (fun y _ lt => low (y.over.on.mono fun _ l => (Point.dim_anti l).trans_lt lt)) o
  have E := ShortExact.of_exact (X := Y) (f := u.hom) (g := v.hom) i e s
  have a := o.of_injective u i
  rw [← (coker_push f E (o.of_surjective v s) ⟨a.1.push_H f 1, fun x m => not_le.1 fun le =>
    a.1.notMem_supp_push_of_dim f (fun y h _ => Nat.lt_succ_of_le ((a.2 h).trans le)) m⟩).2]
  exact (isAdditive_cycle d).ext (push_H_on f o (mapsTo_upTo f) 0) (isExt_coker _ (f.pushMap_injective (u := Mod.mapH u 0) E.injective))

theorem direct_single (y : Y.Point) : ∃ n : ℕ, (n ≠ 0 ↔ (f.pt y).dim = y.dim) ∧ direct f (.single y 1) = (n : ℂ) • .single (f.pt y) 1 := by
  have o := push_H_on f y.over.on (mapsTo_Ici f) 0
  rw [direct_eq]
  obtain e | lt := (f.dim_pt_le y).eq_or_lt
  swap
  · exact ⟨0, by simp [lt.ne], by simpa using cycle_eq_zero (o.mono fun _ l => (Point.dim_anti l).trans_lt lt)⟩
  have o' := o.mono (isUpperSet_upTo.Ici_subset e.le)
  refine ⟨(f.pt y).mult (f.push (y.sheaf.H 0)), iff_of_true (Point.mult_pos o.1 (fun _ m => not_lt_of_ge (o.2 m)) (by_contra fun no => ?_)).ne' e, ?_⟩
  · obtain ⟨s, n, z⟩ := (Mod.notMem_supp _).1 no (f.toPush (y.sheaf.H 0) 0 ⟨y.sheaf.toH (Submodule.mkQ _ 1), y.sheaf.toH.map_mem ⟨1, by simpa using Y.one_mem, rfl⟩⟩)
    have z := congrArg (f.fromPush _) z
    rw [map_smulₛₗ, f.fromPush_toPush, map_zero (f.fromPush _), ← map_smul] at z
    obtain ⟨a, no, z⟩ := y.killed_of_smul (mt (f.mem_pt s.mem).2 n) (y.torsion_le_killed (toH_eq_zero.1 z))
    exact no (mul_one a ▸ (Submodule.Quotient.mk_eq_zero y.ideal).1 z)
  rw [Finsupp.smul_single_one]
  refine Finsupp.eq_single_iff.2 ⟨fun x m => ?_, by simp [cycle_apply o', e]⟩
  obtain ⟨a, b⟩ := cycle_on o' m
  simp [Point.eq_of_dim_le (o.2 a) (by omega)]

theorem direct_on (m : MapsTo f.pt S T) (o : z ∈ on S) : direct f z ∈ on T := on_mem _ o fun y h =>
  have ⟨_, _, e⟩ := direct_single f y; e ▸ Submodule.smul_mem _ _ (single_on (m h) 1)

theorem cycle_congr {M N : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] (e : M ≃ₗ[X.A] N) : cycle X d M = cycle X d N := by
  simp only [cycle, Point.mult_congr e]

theorem exists_twist (e : y.dim = d + 1) : ∃ V : Y.Mod, V.IsCoherentSupportedIn (Ici y) ∧ cycle Y (d + 1) V = .single y 1 ∧ ∀ s : Y.Form, s.val ∉ y.ideal → letI u := f.pushMap (Mod.mapH (V.mul s) 0)
    Injective u.hom ∧ (coker u).IsCoherentSupportedIn (upTo d) ∧ cycle X d (coker u) = direct f (div y s) := by
  obtain ⟨h, amp⟩ := Y.exists_ample
  obtain ⟨n, null⟩ := (amp.eventually_null_push f y.over.on.1 0).exists
  generalize 0 + n • h = g at null
  refine ⟨_, y.over.on.twist g, cycle_sheaf e, fun s no => ?_⟩
  have E : Y.ShortExact ((y.sheaf.twist g).mul s).hom (toQuot _ ((y.sheaf.twist g).mul s).hom.range).hom :=
    .of_exact (smul_injective no) (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)
  have o := (coker_on_Ioi (y.over.on.twist g) no).mono (Ioi_subset e.le)
  obtain ⟨a, b⟩ := coker_push f E o (.of_null (null 0))
  exact ⟨f.pushMap_injective E.injective, a, by rw [b, cycle_push f o, div_eq_cycle e]; rfl⟩

theorem direct_rat (m : MapsTo f.pt S T) (r : z ≡ z' [SMOD rat S]) : direct f z ≡ direct f z' [SMOD rat T] := map_rat _ r fun y h s t a b deg => by
  rcases e : y.dim with _ | d
  · simp [div_of_isMax (Point.dim_eq_zero.1 e)]
  obtain ⟨V, o, -, H⟩ := exists_twist f e
  have le := (f.dim_pt_le y).trans e.le
  obtain ⟨L, add, val⟩ := exists_class T d (isUpperSet_upTo.Ici_subset le) fun x l e => Point.eq_of_dim_le l (le.trans e.ge) ▸ m h
  have key {s : Y.Form} (a : s.val ∉ y.ideal) : L (f.push ((V.twist s.deg).H 0)) = L (f.push (V.H 0)) + (rat T).mkQ (direct f (div y s)) := by
    obtain ⟨i, c, e⟩ := H s a
    rw [← e, ← val _ c]
    exact add.ext (push_H_on f (o.twist _) (mapsTo_Ici f) 0) (isExt_coker _ i)
  exact add_left_cancel ((key a).symm.trans (deg ▸ key b))

theorem direct_div {s : X.Form} (n : s.val ∉ (f.pt y).ideal) : direct f (div y (f.form s)) = (ofForm s).meet (direct f (.single y 1)) := by
  rcases e : y.dim with _ | d
  · obtain ⟨_, -, h⟩ := direct_single f y
    have c := Point.dim_eq_zero.1 e
    rw [h, map_smul, meet_ofForm n, div_of_isMax c, div_of_isMax (f.isMax_pt c), map_zero, smul_zero]
  obtain ⟨V, o, cyc, H⟩ := exists_twist f e
  obtain ⟨i, -, eq⟩ := H (f.form s) (mt (f.mem_pt s.mem).2 n)
  have le := (f.dim_pt_le y).trans e.le
  obtain ⟨j, hj⟩ : ∃ j : f.push (V.H 0) ≃ₗ[X.A] f.push ((V.twist (f.form s).deg).H 0),
      j.1 ∘ₗ ((f.push (V.H 0)).mul s).hom = (f.pushMap (Mod.mapH (V.mul (f.form s)) 0)).hom := by
    have bij (g) : BijOn (f.fromPush (V.H 0)) (((f.push (V.H 0)).twist s.deg).deg g) (((V.twist (f.form s).deg).H 0).deg (f.deg g)) := by
      simpa using f.bijOn_fromPush (V.H 0) (g + s.deg)
    let j := f.isoPushOf ((V.twist (f.form s).deg).H 0) ((f.push (V.H 0)).twist s.deg) (f.fromPush (V.H 0)) bij
    have : (f.push (V.H 0)).mul s ≫ j.hom = f.pushMap (Mod.mapH (V.mul (f.form s)) 0) := f.push_ext fun m =>
      (f.fromPush_isoPushOf ((V.twist (f.form s).deg).H 0) ((f.push (V.H 0)).twist s.deg) _ bij _).trans ((map_smulₛₗ (f.fromPush (V.H 0)) s.val m).trans 
        ((f.fromPush_pushMap (Mod.mapH (V.mul (f.form s)) 0) m).trans (mapH_lsmul (f.ring s.val) (f.fromPush (V.H 0) m))).symm)
    exact ⟨.ofLinear j.hom.hom j.inv.hom congr($(j.inv_hom_id).hom) congr($(j.hom_inv_id).hom), congr(($this).hom)⟩
  have := Submodule.Quotient.equiv ((f.push (V.H 0)).mul s).hom.range _ j ((LinearMap.range_comp ..).symm.trans (congrArg LinearMap.range hj))
  rw [← eq, ← cyc, ← cycle_push f (o.mono (isUpperSet_upTo.Ici_subset e.le))]
  refine (cycle_congr this).symm.trans ((herbrand_of_injective (V := f.push (V.H 0)) (s := s) (isAdditive_cycle d)
    (Function.Injective.of_comp (f := j.1) (by rwa [← LinearMap.coe_comp, hj]))).symm.trans ?_)
  refine additive_eq_cycle (S := Ici (f.pt y)) (isAdditive_herbrand (isAdditive_cycle d) fun x m => Ioi_subset le
    (show f.pt y < x from lt_of_le_of_ne m.1 fun e => n (e ▸ m.2))) (isUpperSet_Ici _) (isUpperSet_upTo.Ici_subset le) _ (fun x l e => ?_)
    (fun x _ lt => (herbrand_of_on (isAdditive_cycle d) (sheaf_on isUpperSet_upTo (Nat.le_of_lt_succ lt))).trans (sub_self _)) (push_H_on f o (mapsTo_Ici f) 0)
  obtain rfl := Point.eq_of_dim_le l (le.trans e.ge)
  rw [herbrand_of_injective (V := (f.pt y).sheaf) (s := s) (isAdditive_cycle d) (smul_injective n), meet_ofForm n, div_eq_cycle e]

theorem direct_meet {D : Divisor X} (m : MapsTo f.pt S D.dom) (t : ∀ y ∈ S, f.pt y ∈ D.zeros → f.pt y ∈ T) (o : z ∈ on S) :
    direct f ((D.comap f).meet z) ≡ D.meet (direct f z) [SMOD rat T] := on_smod (direct f ∘ₗ (D.comap f).meet) (D.meet ∘ₗ direct f) o fun y s => by
  obtain ⟨r, p, h, e⟩ := exists_meet (m s)
  obtain ⟨n, -, q⟩ := direct_single f y
  convert direct_rat f (mapsTo_preimage _ T) (h.comap.meet fun z => t y s (by simpa using z)) using 1
  simp only [LinearMap.comp_apply, map_sub, direct_div f h.num, direct_div f h.den, q, map_smul, e, meet_ofForm h.num, meet_ofForm h.den, smul_sub]

end ArthurParameters.Chow
