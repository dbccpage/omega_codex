import Gln.GaussianModel.Cohomology.Classes.LineBundles.VectorBundleAction
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Chern
import Gln.GaussianModel.Cohomology.Classes.Product.Ring
import Gln.GaussianModel.Cohomology.Classes.Product.NaiveProduct
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Function Line GaussianFoundations.Laurent

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] {V W : X.Mod}
  {S N : Type} [Ring S] [Algebra k S] [Norm S] [Neumann S] [Ring N] [Algebra k N] [Norm N] [Neumann N]

theorem map_times (φ : R →ₐ[k] S) (b : X.Bundle V) (x : ClassSpace X R) : map φ (times V x) = times V (map φ x) := by
  refine DFunLike.congr_fun (ext_sheaf (S := map φ ∘L times V) (T := times V ∘L map φ) fun E s => ?_) x
  simp only [ContinuousLinearMap.comp_apply]
  rw [times_cl b s, ((E.isMap φ).tensor V).cl (s.tensor b), (E.isMap φ).cl s, times_cl b (s.map φ)]

theorem box_bundle (P : Pairing k S R N) (b : X.Bundle V) (y : ClassSpace Y S) :
    box P y (ord R V) = map P.left (times ((Y.snd X).pull V) (pull (Y.fst X) y)) := by
  obtain ⟨d, h⟩ := (eventually_syzygy (Y.fst X) 0).exists
  have := b.finite
  refine DFunLike.congr_fun (ext_syzygy (S := (box P).flip (ord R V)) (T := map P.left ∘L times _ ∘L pull (Y.fst X)) d fun E s => ?_) y
  obtain ⟨a, e : IsSheaf _⟩ := h S E s
  simp only [ContinuousLinearMap.comp_apply]
  rw [pull_cl _ s.isSheaf a, times_cl (b.pull _) e, (isMap _ P.left).cl (e.tensor (b.pull _))]
  exact (box_cl P s.isSheaf (isSheaf_times R .of_finite)).trans
    ((P.product_congr (.refl _) (Line.like_pull_times V R R (Y.snd X))).trans (P.like_product_times ..)).cl

variable [X.IsSmooth]

theorem cap_ord (P : Pairing k R S N) (f : Map Y X) [f.Linear] (b : X.Bundle V) (y : ClassSpace Y S) :
    cap P f (ord R V) y = times (f.pull V) (map P.right y) := by
  have e : (((X.snd Y).pair (X.fst Y)).comp (f.pair (.id Y))) = (Map.id Y).pair f :=
    Map.prod_ext (show ((Y.fst X).comp ((X.snd Y).pair (X.fst Y))).comp (f.pair (.id Y)) = _ by rw [Map.fst_pair, Map.snd_pair, Map.fst_pair])
      (show ((Y.snd X).comp ((X.snd Y).pair (X.fst Y))).comp (f.pair (.id Y)) = _ by rw [Map.snd_pair, Map.fst_pair, Map.snd_pair])
  rw [cap_def, show box P (ord R V) y = _ from (box_comm P.symm y _).symm, pull_pull, e, box_bundle _ b, ← map_pull, pull_times _ _ (b.pull _),
    pull_pull, Map.fst_pair, pull_id, ← map_times _ (b.pull f)]
  let i := (Y.snd X).pullComp V ((Map.id Y).pair f) (Map.snd_pair ..)
  exact congrArg _ (times_of_isoOn y i.hom (.of_bijective (Mod.equiv i).bijective)).symm

variable {R : Type} [OpField R] [Algebra k R]

theorem act_ord (f : Map Y X) [f.Linear] (b : X.Bundle V) (y : ClassSpace Y R) : act f (ord R V) y = times (f.pull V) y := by
  rw [cap_ord _ f b, map_sites_right]

theorem times_eq_mul (b : X.Bundle V) (x : ClassSpace X R) : times V x = ord R V * x := by
  rw [← times_of_isoOn x (Map.pullId V).hom (.of_bijective (Mod.equiv (Map.pullId V)).bijective), ← act_ord _ b, act_eq_mul, pull_id]

theorem ord_mul_bundle (c : X.Coherent W) (b : X.Bundle V) : ord R W * ord R V = ord R (W.tensor V) := by
  rw [mul_comm, ← times_eq_mul b, times_ord b c]

theorem ord_mul_ord (c : X.Coherent V) (c' : X.Coherent W) : ord R V * ord R W = Variety.altSum (ord R) (V.tor W) := by
  have pd (M : X.Mod) : X.ProjDimLE .univ M X.dim := ((SmoothAlong.regular (IsSmooth.out (X := X))).projDimLE M).mono (fun _ _ => bot_le (α := Ideal X.A)) le_rfl
  refine eq_altSum ((isAdditive_ord R).map (AddMonoidHom.mulRight (ord R W))) (isAdditive_ord R) W.rightExact
    (fun M c => ⟨fun i => ⟨Mod.coherent_tor c c' i, Set.subset_univ _⟩,
      (Filter.eventually_gt_atTop X.dim).mono fun _ => RightExact.null_tor (Set.subset_univ _) (pd M)⟩)
    (fun d M => X.ProjDimLE .univ M d) (fun _ => projDimLE_of_projective) (fun M m p => ?_)
    (fun u s p => projDimLE_of_projective.ker p (.of_surjective s)) pd c
  rw [projDimLE_zero_iff] at p
  exact ⟨(RightExact.acyclic_of_flatOn p (Set.mapsTo_univ ..)).null, (mul_comm ..).trans ((ord_mul_bundle c' ⟨m, p⟩).trans (ord_congr (W.tensorComm M)))⟩

theorem mul_chern (g : X.G) (x y : ClassSpace X R) : x * chern g y = chern g (x * y) := comm_chern (mulL X R x) (mul_twist g x) y
theorem chern_mul (g : X.G) (x y : ClassSpace X R) : chern g x * y = chern g (x * y) := by rw [mul_comm, mul_chern, mul_comm]

end GaussianCohomology.ClassSpace
