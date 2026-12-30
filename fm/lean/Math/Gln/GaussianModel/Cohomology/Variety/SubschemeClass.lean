import Gln.GaussianModel.Cohomology.Variety.Immersion
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Ordinary
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Point
import Gln.GaussianModel.Cohomology.Classes.Product.Ring
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.PullbackPushforward
import Gln.GaussianModel.Cohomology.Motive.ProductMaps

noncomputable section
namespace RamanujanBound.Variety

variable {k : Type} [Field k] {X Y : Variety k}

theorem Map.ker_toPushO (f : Map Y X) : f.toPushO.hom.ker = f.imageIdeal := by
  have e {g a} (m : a ∈ X.deg g) : a ∈ f.toPushO.hom.ker ↔ a ∈ f.imageIdeal := by
    rw [f.mem_imageIdeal m, ← fromPush_toPushO, LinearMap.mem_ker]
    exact ⟨fun z => by rw [z, map_zero], fun z => f.push_eq (f.toPushO.map_mem m) (zero_mem _) (z.trans (map_zero _).symm)⟩
  have homog (M N : X.Mod) (u : M ⟶ N) : M.Homog u.hom.ker := inferInstance
  have := homog _ _ f.toPushO
  exact le_antisymm (X.O.le_of_homog fun _ _ m => (e m).1) (le_of_forms fun s => (e s.mem).2)

instance Map.immersion_cutMap (I : Ideal X.A) [X.Homog I] : (X.cutMap I).IsClosedImmersion :=
  .of_forms _ fun x _ _ ⟨a, m, e⟩ => ⟨1, x.ideal.one_notMem, a, by rw [Form.deg_one, zero_add]; exact m, by rw [Form.val_one, map_one, one_mul]; exact e⟩

theorem Map.imageIdeal_cutMap (I : Ideal X.A) [X.Homog I] : (X.cutMap I).imageIdeal = I := (congrArg X.core Ideal.mk_ker).trans core_eq

def Coords.fromPoint (v : X.Coords k) : Map (point k) X := ⟨v.eval.toRingHom, 0, fun _ => trivial,
  le_top.trans <| ((Ideal.eq_bot_or_top (X.irr.map v.eval.toRingHom)).resolve_left fun z => v.relevant ((Ideal.map_eq_bot_iff_le_ker _).1 z)).ge.trans Ideal.le_radical⟩

instance (v : X.Coords k) : v.fromPoint.Linear := ⟨v.eval.commutes⟩

instance [X.Projective] (v : X.Coords k) : v.fromPoint.IsClosedImmersion := by
  have : v.fromPoint.Affine := ⟨fun _ _ => Ideal.le_radical (I := (point k).irr) trivial⟩
  refine .of_forms _ fun x g (b : k) _ => ?_
  obtain ⟨h, hh⟩ := X.exists_ample
  obtain ⟨n, ⟨s, hs, p⟩, a, ha, q⟩ := ((hh x 0).and (hh v.pt g)).exists
  rw [v.mem_pt ha] at q
  exact ⟨⟨_, s, hs⟩, p, (v.eval s * b / v.eval a) • a, Submodule.smul_mem _ _ (by simpa [add_comm] using ha),
    show v.eval ((v.eval s * b / v.eval a) • a) = v.eval s * b by simp [q]⟩

end RamanujanBound.Variety

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety GaussianFoundations.Laurent

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective]

section
variable (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R]

theorem push_immersion_one (f : Map Y X) [f.Linear] [I : f.IsClosedImmersion] : push f 1 = ord R (X.O.quot f.imageIdeal) := by
  have o : X.O.IsCoherentSupportedIn .univ := .of_finite (Set.subset_univ _)
  rw [← ord_O, push_ord_of_le f I.affine.out .of_finite]
  exact add_left_cancel (((isAdditive_ord R).sub_add_quot o f.imageIdeal).trans ((isAdditive_ord R).of_exactOn o (X.O.incl f.imageIdeal) f.toPushO
    (.of_injective Subtype.val_injective) (.of_exact (LinearMap.exact_iff.2 (f.ker_toPushO.trans (Submodule.range_subtype _).symm))) I.surjOn)).symm

theorem push_cutMap_one (I : Ideal X.A) [X.Homog I] : push (X.cutMap I) 1 = ord R (X.O.quot I) :=
  (push_immersion_one R _).trans (by simp only [Map.imageIdeal_cutMap])

end

variable {R : Type} [OpField R] [Algebra k R] [X.IsSmooth]

theorem push_diagonal_rational (v : X.Coords k) : push ((Map.id X).pair (.id X)) (ord R v.pt.sheaf) = ord R v.pt.sheaf ⊠ ord R v.pt.sheaf := by
  have one : push ((Map.id (point k)).pair (.id _)) (1 : ClassSpace _ R) = 1 := by
    rw [push_eq_pull (g := (point k).fst _) (Map.prod_ext ((Map.eq_toPoint _).trans (Map.eq_toPoint _).symm) ((Map.eq_toPoint _).trans (Map.eq_toPoint _).symm))
      (Map.fst_pair ..), pull_one]
  rw [show ord R v.pt.sheaf = push v.fromPoint 1 from (push_immersion_one R v.fromPoint).symm, cross_eq_mul, pull_fst_push, mul_comm, ← push_pull_mul]
  simp only [pull_one, mul_one, pull_pull, Map.snd_pair, Maps.id_comp]
  rw [pull_snd_push, pull_one, ← one]
  simp

end GaussianCohomology.ClassSpace
