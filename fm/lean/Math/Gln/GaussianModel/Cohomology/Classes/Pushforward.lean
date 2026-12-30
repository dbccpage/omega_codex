import Gln.GaussianModel.Cohomology.Classes.Basic
import Gln.GaussianModel.Cohomology.Classes.DirectImageSheaves

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Function Filter CategoryTheory

variable {k : Type} [Field k] {W X Y : Variety k} {R : Type} [Ring R] [Algebra k R] (f : Map Y X) [f.Linear] {E : Y.Rep R} {g h : X.G}

theorem _root_.RamanujanBound.Variety.Rep.RegularFrom.push (r : E.RegularFrom (f.deg h) (f.deg g)) (hh : X.Polarises h) (hg : X.Generated h) :
    ((E.H 0).push f).Regular h g ∧ ((E.H 0).push f).RegularFrom h g := Direct.regularFrom f hh hg r

theorem isSheaf_push (hh : X.Polarises h) (r : E.RegularFrom (f.deg h) (f.deg g)) : ((E.H 0).push f).IsSheaf :=
  let ⟨n, gen, pos⟩ := (hh.ample.generated.and (eventually_ne_atTop 0)).exists
  (Direct.regularFrom (g := g) f (hh.nsmul pos) gen (by simpa using r.nsmul n)).2.isSheaf (hh.ample.nsmul pos)

variable [W.Projective] [X.Projective] [Y.Projective]

theorem isSheaf_push_of_le [RegularRing R] (l : X.irr.map f.ring ≤ Y.irr.radical) (s : E.IsSheaf) : (E.push f).IsSheaf :=
  (like_of_isoOn (Rep.pushMap E.toH f) (Direct.isoOn f l _ (Y.isoOn_toH E _))).symm.isSheaf
    (isSheaf_push f X.polarises_pol (Direct.exists_regularFrom f l s).choose_spec)

variable [Norm R] [Neumann R]

omit [Y.Projective] in
theorem additive_direct (hh : X.Polarises h) (g : X.G) :
    AdditiveOn (fun E : Y.Rep R => E.IsSheaf ∧ E.RegularFrom (f.deg h) (f.deg g)) fun E => ((E.H 0).push f).cl := fun _ _ _ s x _ z =>
  (Direct.short f s hh.ample x.2).cl (isSheaf_push f hh x.2) (isSheaf_push f hh z.2)

omit [Y.Projective] in
theorem dimH_direct (r : E.RegularFrom (f.deg X.pol) (f.deg 0)) (n : ℕ) :
    ((E.H 0).push f).Fine (n • X.pol) ∧ ((E.H 0).push f).dimH 0 (n • X.pol) = E.dimH 0 (f.deg (n • X.pol)) := by
  obtain ⟨a, b⟩ := r.push f X.polarises_pol X.generated_pol
  rw [← zero_add (n • X.pol)]
  exact ⟨b n, (dimH_of_good (a n)).trans (realModuleDim_congr ((E.H 0).pushPart f _))⟩

theorem exists_norm_direct_le : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : Y.Rep R),
    E.IsSheaf → E.RegularFrom (f.deg X.pol) (f.deg 0) → ‖((E.H 0).push f).cl‖ ≤ C * E.size := by
  obtain ⟨C, h0, b⟩ := Rep.exists_sum_le X.width fun n => f.deg (n • X.pol)
  refine ⟨C, h0, fun R _ _ _ _ E s r => (norm_cl_le (r.push f X.polarises_pol X.generated_pol).2).trans (le_trans ?_ (b R E s))⟩
  exact Finset.sum_le_sum fun n _ => ((dimH_direct f r n).1.total.trans (dimH_direct f r n).2).trans_le (E.dimH_le_total ..)

theorem push_cl_pol (s : E.IsSheaf) (r : E.RegularFrom (f.deg X.pol) (f.deg 0)) : push f E.cl = ((E.H 0).push f).cl := by
  obtain ⟨C, -, b⟩ := exists_norm_direct_le f
  have := exists_lift_regular (g' := 0) (.inl (X.generated_pol.comap f)) (additive_direct (R := R) f X.polarises_pol 0) Y.ample_pol
    fun E r s => b R E (s.isSheaf Y.ample_pol) r
  rw [map_zero] at this r
  rw [push, dite_eq_left ‹f.Linear›, lift_cl this ⟨s, r⟩]

theorem push_cl (s : E.IsSheaf) (hh : X.Polarises h) (r : E.RegularFrom (f.deg h) (f.deg g)) : push f E.cl = ((E.H 0).push f).cl :=
  let ⟨n, gen, pos⟩ := (hh.ample.generated.and (eventually_ne_atTop 0)).exists
  (additive_direct f (hh.nsmul pos) g).eq (additive_apply (push f)) (.inl (gen.comap f)) (.inl (X.generated_pol.comap f))
    (fun _ s _ => push_cl_pol f s) s (by simpa using r.nsmul n)

theorem push_cl_of_le (l : X.irr.map f.ring ≤ Y.irr.radical) (s : E.IsSheaf) : push f E.cl = (E.push f).cl :=
  (push_cl f s X.polarises_pol (Direct.exists_regularFrom f l s).choose_spec).trans
    (like_of_isoOn (Rep.pushMap E.toH f) (Direct.isoOn f l _ (Y.isoOn_toH E _))).cl.symm

theorem exists_norm_push_le : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (y : ClassSpace Y R), ‖push f y‖ ≤ C * ‖y‖ := by
  obtain ⟨C, c0, b⟩ := exists_norm_direct_le f
  obtain ⟨n, reg⟩ := (eventually_regularFrom Y.ample_pol Y.ample_pol (.inl (X.generated_pol.comap f)) 0 (f.deg 0)).exists
  obtain ⟨D, d0, le⟩ := exists_norm_le.{1} Y.ample_pol (0 + -(n • Y.pol)) 0
  refine ⟨D * C, by positivity, fun R _ _ _ _ => le R _ _ C c0 fun E s r => ?_⟩
  have r : E.RegularFrom (f.deg X.pol) (f.deg 0) := by simpa using reg R _ (regularFrom_twist.2 r)
  rw [push_cl_pol f s r]
  exact b R E s r

@[simp] theorem push_id (x : ClassSpace X R) : push (.id X) x = x :=
  congr($(ext_sheaf (S := push (.id X)) (T := .id ℝ (ClassSpace X R)) fun E s => (push_cl_of_le (.id X) ((Ideal.map_id _).trans_le Ideal.le_radical) s).trans
    (Direct.like_push (.id X) E E (LinearMap.id (R := X.A)) (fun _ _ => rfl) fun _ => Set.bijOn_id _).cl.symm) x)

@[simp] theorem push_push (f' : Map W Y) [f'.Linear] (x : ClassSpace W R) : push f (push f' x) = push (f.comp f') x := by
  have comp (E : W.Rep R) : ((E.push f').push f).Like (E.push (f.comp f')) :=
    have : RingHomCompTriple f.ring f'.ring (f.comp f').ring := ⟨rfl⟩
    Direct.like_push (f.comp f') ((E.push f').push f) E ((f'.fromPush E.toMod).comp (f.fromPush _))
      (fun r m => (congrArg (f'.fromPush E.toMod) ((E.push f').fromPush_act f r m)).trans (E.fromPush_act f' r _))
      fun g => (f'.bijOn_fromPush _ _).comp (f.bijOn_fromPush _ g)
  have good (D : Y.Rep R) (r : ∀ n : ℕ, D.Regular Y.pol (n • f.deg X.pol) ∧ D.RegularFrom Y.pol (n • f.deg X.pol)) : push f D.cl = (D.push f).cl :=
    (push_cl_pol f ((r 0).2.isSheaf Y.ample_pol) fun n => (r n).2.fine.cast (by simp)).trans
      (Direct.like_ray (g := 0) f D.toH X.ample_pol fun n => bijective_toCohomology_part (by simpa using (r n).1.good)).cl.symm
  have key (E : W.Rep R) (s : E.IsSheaf) (r : ∀ m : ℕ, E.RegularFrom (f'.deg Y.pol) (m • f'.deg (f.deg X.pol))) :
      push f (push f' E.cl) = push (f.comp f') E.cl := by
    rw [push_cl_pol f' s ((r 0).cast (by simp)), push_cl_pol (f.comp f') s fun n => (r n).fine.cast (by simp), ← (comp _).cl]
    exact good _ fun n => Direct.regularFrom f' Y.polarises_pol Y.generated_pol ((r n).cast (by simp))
  exact congr($(ext_twist (R := R) (S := push f ∘L push f') (T := push (f.comp f')) W.ample_pol 0 fun E s =>
    (Direct.eventually_cone s.isSheaf (Y.generated_pol.comap f') ((X.generated_pol.comap f).comap f')).mono fun _ => key _ (s.isSheaf.twist _)) x)

theorem push_twist (g : X.G) (y : ClassSpace Y R) : push f (twist (f.deg g) y) = twist g (push f y) := by
  have naive (E : Y.Rep R) : ((E.push f).twist g).Like ((E.twist (f.deg g)).push f) :=
    Direct.like_push f ((E.push f).twist g) (E.twist (f.deg g)) (f.fromPush E.toMod) (E.fromPush_act f) fun h => by
      simpa only [map_add] using f.bijOn_fromPush E.toMod (h + g)
  have good (E : Y.Rep R) (g : X.G) (s : E.IsSheaf) (r : E.Regular (f.deg X.pol) (f.deg g)) : push f E.cl = (E.push f).cl :=
    (push_cl f s X.polarises_pol fun n => s.fine (r n).higher).trans
      (Direct.like_ray (g := g) f E.toH X.ample_pol fun n => bijective_toCohomology_part (by simpa using r n)).cl.symm
  have key (E : Y.Rep R) (s : E.IsSheaf) (r : E.Regular (f.deg X.pol) (f.deg g)) : push f (twist (f.deg g) E.cl) = twist g (push f E.cl) := by
    rw [good E g s r, twist_cl, twist_cl, (naive E).cl]
    exact good _ 0 (s.twist _) fun n => (Mod.good_twist (M := E.toMod)).2 (by simpa [add_comm] using r n)
  refine congr($(ext_regular (R := R) (S := push f ∘L twist (f.deg g)) (T := twist g ∘L push f) (.inl (X.generated_pol.comap f)) (f.deg g) 0 fun E s r => ?_) y)
  rw [E.like_H.cl]
  exact key _ (E.like_H.isSheaf s) fun n => (r n).good

@[simp] theorem chi_push (y : ClassSpace Y R) : chi (push f y) = chi y := by
  refine congr($(ext_regular (R := R) (S := chi ∘L push f) (T := chi) (.inl (X.generated_pol.comap f)) (f.deg 0) 0 fun E s r => ?_) y)
  have e := dimH_direct f r 0
  rw [zero_smul] at e
  rw [ContinuousLinearMap.comp_apply, push_cl_pol f s r, chi_cl (isSheaf_push f X.polarises_pol r), chi_cl s, e.1.chi, e.2, ← r.fine.chi, map_zero]

end GaussianCohomology.ClassSpace
