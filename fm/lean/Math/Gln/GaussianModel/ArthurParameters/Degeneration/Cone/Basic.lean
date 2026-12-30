import Gln.GaussianModel.ArthurParameters.Degeneration.Cone.Defs
import Gln.GaussianModel.ArthurParameters.Degeneration.Stack.Pullback
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Defs
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Basic

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety RightExact Covering Filter
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {y : X.Point} {V W : X.Mod}

theorem euler_null (n : X.Null V) : V.euler 0 = 0 := (isAdditive_euler .univ 0).null n

theorem le_pt_cut (w : (X.cut y.ideal).Point) : y ≤ (X.cutMap y.ideal).pt w :=
  (X.cutMap y.ideal).le_pt.2 ((Ideal.map_quotient_self y.ideal).trans_le bot_le)

theorem finOn_cut (s : X.SmoothAlong y.ideal) (o : V.IsCoherentSupportedIn .univ) : FinOn .univ ((X.cutMap y.ideal).tor V) :=
  ⟨(X.cutMap y.ideal).on_tor o, (eventually_gt_atTop X.dim).mono fun _ l =>
    Tor.null_of_disjoint (disjoint_tor (T := (X.cutMap y.ideal).rightExact) (s.regular.projDimLE V) (fun w _ => le_pt_cut w) l)⟩

theorem isAdditive_chi (s : X.SmoothAlong y.ideal) : IsAdditive .univ (chi y) where
  null n := altSum_eq_zero fun i => euler_null (null_of_null n i)
  exact u v o i e su := altSum_tor_add (u := u) (v := v) ⟨i, e, su⟩ (isAdditive_euler .univ 0) (finOn_cut s (o.of_injective u i))
    (finOn_cut s (o.of_surjective v su))

theorem chi_eq_zero (h : ∀ x, y ≤ x → x ∉ X.supp V) : chi y V = 0 := altSum_eq_zero fun i =>
  euler_null ((Mod.null_iff _).2 (Set.eq_empty_of_forall_notMem fun w m => h _ (le_pt_cut w) ((X.cutMap y.ideal).rightExact.supp_tor V i m)))

theorem chi_of_flat (h : X.FlatOn (.Ici y) V) : chi y V = ((X.cutMap y.ideal).pull V).euler 0 :=
  altSum_eq_first fun i => euler_null ((acyclic_of_flatOn (T := (X.cutMap y.ideal).rightExact) h fun w _ => le_pt_cut w).null i)

theorem against_of {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ} [C.Smooth] {ρ : Representation ℂ Γ M}
    {c : X.Point → M} {m : M} (z : y ∈ C.Z) (o : V.IsCoherentSupportedIn (C.dom ρ c)) (e : ∀ x ∈ X.supp V, y ≤ x → ρ (C.move y x) (c x) = m) :
    C.against ρ y (C.of ρ c V) = chi y V • m := by
  let f := C.hom (X.cutMap y.ideal)
  have fin := f.finOn_tor o
  have g : f.pt (generic _) = y := by simp [f]
  rw [against, LinearMap.comp_apply, f.pull_of o, map_altSum _ (fin.zero (isAdditive_of ..))]
  refine .trans (altSum_congr fun i => ?_) (map_altSum (zmultiplesHom M m) (fin.zero (isAdditive_euler .univ 0))).symm
  refine (compatible_move (f.mem_Z.2 (g.symm ▸ z)) fun w _ => generic_le w).degree_of (fin.each i) fun w s => ?_
  rw [comap_move, g]
  exact e _ (f.rightExact.supp_tor V i s) (le_pt_cut w)

namespace Cone
variable {T : Cone k} {y : T.stack.Point} {V : T.stack.Mod} (h : ∀ l, T.π l ∈ y.ideal)

theorem isAdditive_chi (y : T.B.Point) : IsAdditive .univ (chi y) := Cut.isAdditive_chi fun x _ => T.smooth x (by simp)

include h

theorem degree_of (o : T.stack.Coherent V) : T.degree y (KGroup.of _ V) = chi (T.point y) (T.forget.pull V) := by
  have a := (isAdditive_chi (T.point y)).map (Int.castAddHom ℂ)
  refine KGroup.IsRule.lift_of ⟨⟨fun n => a.null (n.pull _), fun u v o i e s => a.exact (T.forget.pullMap u) (T.forget.pullMap v)
    ⟨o.1.pull _, Set.subset_univ _⟩ (T.forget.pullLin_injective (RingHom.Flat.id T.B.A) i) (T.forget.pullLin_exact e s)
    (T.forget.pullLin_surjective s)⟩, fun {V} _ d => ?_⟩ o
  refine Int.cast_eq_zero.2 (chi_eq_zero fun x l m => Set.disjoint_left.1 d (fun z => ?_) (T.forget.supp_pull_subset V m))
  obtain ⟨i, n⟩ := T.proper x ((T.forget.mem_pt T.θ.mem).1 z)
  exact n (l (h i))

theorem degree_twist (n : ℤ) (t : T.K) : T.degree y (KGroup.twist ((0, n) : T.B.G × ℤ) t) = T.degree y t := by
  refine LinearMap.congr_fun (f := T.degree y ∘ₗ KGroup.twist _) (KGroup.hom_ext fun V o => ?_) t
  have a := isAdditive_chi (T.point y)
  have o' : (T.forget.pull V).IsCoherentSupportedIn .univ := ⟨o.pull _, Set.subset_univ _⟩
  rw [LinearMap.comp_apply, KGroup.twist_of o, degree_of h o, degree_of (V := V.twist _) h o,
    ← (Mod.Like.of_iso (T.forget.pullTwist V _).symm).apply_eq a (o'.twist _)]
  exact congrArg _ (a.twist_zero o')

end Cone
end ArthurParameters.Cut
