import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Tor
import Gln.GaussianModel.Cohomology.Classes.Divisor

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Function Filter

variable {k : Type} [Field k] {W X Y X' Y' : Variety k} [W.Projective] [X.Projective] [Y.Projective] [X'.Projective] [Y'.Projective]
  {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R]

theorem pull_push {f : Map Y X} {g : Map X' X} {f' : Map Y' X'} {g' : Map Y' Y} [f.Linear] [g.Linear] [f'.Linear] [g'.Linear] [g.FiniteTor]
    (c : f.Cartesian g f' g') (i : f.Independent g) (y : ClassSpace Y R) : pull g (push f y) = push f' (pull g' y) := by
  have := c.finiteTor i
  have ample : Y'.Ample (g'.deg Y.pol + f'.deg X'.pol) := fun y d => by
    obtain ⟨a, b, rfl⟩ := c.deg_surj d
    filter_upwards [Y.ample_pol (g'.pt y) a, X'.ample_pol (f'.pt y) b] with n p q
    simpa [add_add_add_comm] using add_mem (g'.mem_cone p) (f'.mem_cone q)
  have key (E : Y.Rep R) (s : E.IsSheaf) (a : g'.Acyclic .univ E.toMod) (r : E.Regular (f.deg X.pol) 0) {b : X'.G}
      (r' : (E.pull g').RegularFrom (f'.deg X'.pol) (f'.deg b)) : pull g (push f E.cl) = push f' (pull g' E.cl) := by
    have reg : E.RegularFrom (f.deg X.pol) (f.deg 0) := fun n => (s.fine (r n).higher).cast (by simp)
    have e := Direct.like_ray (g := 0) f E.toH X.ample_pol fun n => bijective_toCohomology_part (by simpa using r n)
    rw [push_cl_pol f s reg, ← e.cl, pull_cl g (e.symm.isSheaf (isSheaf_push f X.polarises_pol reg)) (c.acyclic_push i X.ample_pol a r),
      pull_cl g' s a, push_cl f' (s.pull g' a) X'.polarises_pol r',
      ← (like_of_isoOn (Rep.pushMap (E.pull g').toH f') (c.isoOn_pushMap_toCohomology i X.ample_pol a r)).cl]
    exact (like_of_bijective (E := (E.push f).pull g) (F := (E.pull g').push f')
      ⟨c.exchange E.toMod, fun r m => (LinearMap.congr_fun (c.exchange_natural (u := E.op r)) m).symm⟩ (c.exchange_bijective _)).cl
  obtain ⟨d, syz⟩ := (eventually_syzygy g' 0).exists
  refine DFunLike.congr_fun (ext_twist (R := R) (S := pull g ∘L push f) (T := push f' ∘L pull g') Y.ample_pol d fun E s => ?_) y
  filter_upwards [s.isSheaf.eventually_ray Y.ample_pol (.inl (X.generated_pol.comap f)) 0,
    (syz R E s).2.isSheaf.eventually_ray ample (.inl (X'.generated_pol.comap f')) 0] with n r r'
  replace r := regularFrom_twist.2 r
  replace r' : ((E.twist (n • Y.pol)).pull g').RegularFrom (f'.deg X'.pol) (f'.deg (n • X'.pol)) :=
    (like_of_mod (E := (E.twist (n • Y.pol)).pull g') (F := (E.pull g').twist (g'.deg (n • Y.pol))) (g'.pullTwist E.toMod _) fun _ => rfl).symm.regularFrom
      (regularFrom_twist.2 (r'.cast (by simp [add_comm])))
  replace s := s.twist (n • Y.pol)
  generalize E.twist (n • Y.pol) = F at r r' s
  rw [F.like_H.cl]
  exact key _ (F.like_H.isSheaf s.isSheaf) (syz R _ (F.like_H.syzygy s)).1 (fun n => (r n).good) ((F.like_H.pull g').regularFrom r')

theorem pull_push_fst (g : Map X' X) [g.Linear] [g.FiniteTor] (z : ClassSpace (X.prod Y) R) :
    pull g (push (X.fst Y) z) = push (X'.fst Y) (pull (g.prodMap (.id Y)) z) :=
  pull_push (g.cartesian_fst Y).flip ((Map.flatOn_of_ring (flat_fst X Y)).independent g).symm z

theorem pull_push_snd (g : Map Y' Y) [g.Linear] [g.FiniteTor] (z : ClassSpace (X.prod Y) R) :
    pull g (push (X.snd Y) z) = push (X.snd Y') (pull ((Map.id X).prodMap g) z) :=
  pull_push (g.cartesian_snd X).flip ((Map.flatOn_of_ring (flat_snd X Y)).independent g).symm z

theorem pull_fst_push (g : Map X' X) [g.Linear] (x : ClassSpace X' R) : pull (X.fst Y) (push g x) = push (g.prodMap (.id Y)) (pull (X'.fst Y) x) :=
  pull_push (g.cartesian_fst Y) ((Map.flatOn_of_ring (flat_fst X Y)).independent g) x

theorem pull_snd_push (g : Map Y' Y) [g.Linear] (y : ClassSpace Y' R) : pull (X.snd Y) (push g y) = push ((Map.id X).prodMap g) (pull (X.snd Y') y) :=
  pull_push (g.cartesian_snd X) ((Map.flatOn_of_ring (flat_snd X Y)).independent g) y

theorem pull_right_push_left (f : Map X' X) (g : Map Y' Y) [f.Linear] [g.Linear] [g.FiniteTor] (z : ClassSpace (X'.prod Y) R) :
    pull ((Map.id X).prodMap g) (push (f.prodMap (.id Y)) z) = push (f.prodMap (.id Y')) (pull ((Map.id X').prodMap g) z) :=
  pull_push (f.square_prodMap g).1 (f.square_prodMap g).2 z

theorem pull_left_push_right (f : Map X' X) (g : Map Y' Y) [f.Linear] [g.Linear] [f.FiniteTor] (z : ClassSpace (X.prod Y') R) :
    pull (f.prodMap (.id Y)) (push ((Map.id X).prodMap g) z) = push ((Map.id X').prodMap g) (pull (f.prodMap (.id Y')) z) :=
  pull_push (f.square_prodMap g).1.flip (f.square_prodMap g).2.symm z

theorem pull_diagonal_push [X.IsSmooth] (f : Map Y X) [f.Linear] (z : ClassSpace (X.prod Y) R) :
    pull ((Map.id X).pair (.id X)) (push ((Map.id X).prodMap f) z) = push f (pull (f.pair (.id Y)) z) :=
  pull_push ((Map.id X).square_graph f).1 ((Map.id X).square_graph f).2 z

theorem pull_graph_push [X.IsSmooth] (f : Map Y X) (e : Map W Y) [f.Linear] [e.Linear] (z : ClassSpace (X.prod W) R) :
    pull (f.pair (.id Y)) (push ((Map.id X).prodMap e) z) = push e (pull ((f.comp e).pair (.id W)) z) :=
  pull_push (f.square_graph e).1 (f.square_graph e).2 z

theorem pull_push_of_disjoint (f : Map Y X) (g : Map X' X) [f.Linear] [g.Linear] [g.FiniteTor] (h : ∀ x y, g.pt x ≠ f.pt y) (y : ClassSpace Y R) :
    pull g (push f y) = 0 :=
  DFunLike.congr_fun (ext_regular (R := R) (S := pull g ∘L push f) (T := 0) (.inl (X.generated_pol.comap f)) (f.deg 0) 0 fun E s r =>
    (congrArg (pull g) (push_cl_pol f s r)).trans (pull_cl_eq_zero g fun x m => let ⟨y, e⟩ := f.supp_push_sections E.toMod m; h x y e.symm)) y

variable {f : Map Y X} [f.Linear]

theorem push_eq_pull {g : Map X Y} [g.Linear] (h : f.comp g = .id X) (h' : g.comp f = .id Y) (y : ClassSpace Y R) : push f y = pull g y := by
  have c : f.Cartesian (.id X) (.id X) g := (Map.cuts_of_inverse (e := .id X) rfl rfl).cartesian (by simpa using Map.cuts_of_inverse h' h) h
  simpa using pull_push c ((Map.flatOn_of_ring (f := .id X) (.id _)).independent f) y

omit [f.Linear] in
theorem _root_.RamanujanBound.Variety.Map.Identifies.of_ray {h : X.G} (hX : X.Polarises h) (hY : Y.Polarises (f.deg h))
    (b : ∀ᶠ n : ℕ in atTop, Set.BijOn f.ring (X.deg (n • h)) (Y.deg (n • f.deg h))) : f.Identifies := Identify.of_ray hX hY b

omit [f.Linear] in
theorem _root_.RamanujanBound.Variety.Map.Identifies.finiteTor (e : f.Identifies) : f.FiniteTor := Identify.finiteTor e
theorem _root_.RamanujanBound.Variety.Map.Identifies.push_pull (e : f.Identifies) (x : ClassSpace X R) : ClassSpace.push f (ClassSpace.pull f x) = x := Identify.push_pull e x
theorem _root_.RamanujanBound.Variety.Map.Identifies.pull_push (e : f.Identifies) (y : ClassSpace Y R) : ClassSpace.pull f (ClassSpace.push f y) = y := Identify.pull_push e y

theorem push_pull_divisor {s : X.Form} (c : f.Cuts (.span {s.val})) (r : X.RegularSeq X.A [s.val]) (x : ClassSpace X R) :
    push f (pull f x) = x - twist (-s.deg) x := Divisor.push_pull_divisor c r x

theorem pull_push_divisor {s : X.Form} (c : f.Cuts (.span {s.val})) (r : X.RegularSeq X.A [s.val]) (y : ClassSpace Y R) :
    pull f (push f y) = y - twist (-f.deg s.deg) y := Divisor.pull_push_divisor c r y

theorem push_pull_regularSeq {l : List X.Form} (c : f.Cuts (.ofList (l.map Form.val))) (r : X.RegularSeq X.A (l.map Form.val)) (x : ClassSpace X R) :
    push f (pull f x) = l.foldr (fun s x => x - twist (-s.deg) x) x := Divisor.push_pull_regularSeq c r x


end GaussianCohomology.ClassSpace
