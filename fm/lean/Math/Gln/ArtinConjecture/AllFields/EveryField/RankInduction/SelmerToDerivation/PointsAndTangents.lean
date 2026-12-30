import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SelmerToDerivation.BlockAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingOverField.DerivationCocycles
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.SelmerToDerivation
open ArtinSoluble Gal Gal.Det ArtinAllFieldsProofs.TwoBlockLinking ArtinAllFieldsProofs.PointsAsAlgebraElements
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {n c k : ℕ} {B K : Type} [CommRing B] [Field K] [Algebra O K]

def Inv (e : El n B) : Prop := ∀ i, IsUnit (e.y i i)

theorem Inv.of_mem [IsLocalRing B] {e : El n B} (h : ∀ a : ElementCoordinate n, a.val e ∈ IsLocalRing.maximalIdeal B) : Inv e := fun i =>
  IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _ (by simpa [ElementCoordinate.val] using neg_mem (h (.y i i)))

theorem inv_x (g) : Inv ((uS O D.K n).x g) := .of_mem fun a => Summands₂.universalSolution_coord_mem (.x g a)
theorem inv_j (v) : Inv ((uS O D.K n).j v) := .of_mem fun a => Summands₂.universalSolution_coord_mem (.j v a)
theorem inv_c (v g) : Inv ((uS O D.K n).c v g) := .of_mem fun a => Summands₂.universalSolution_coord_mem (.loc (.c v g a))

section
variable {R : Type} [CommRing R] {e : El n R} (h : Inv e) (f : R →+* B)
include h
theorem Inv.tail (j) : IsUnit (tail j ((toMatrixAlgebraElement e).map f).y) := IsUnit.prod_iff.2 fun i _ => (h i).map f
theorem Inv.eq : toEl (toMatrixAlgebraElement e) = e := toEl_ofEl_of_isUnit_tail (h.tail (.id _))
theorem Inv.map : toEl ((toMatrixAlgebraElement e).map f) = e.map f := by rw [toEl_map_comm, h.eq]
theorem Inv.ext {a} (q : e.map f = toEl a) : (toMatrixAlgebraElement e).map f = a := (eq_of_toEl_eq_of_isUnit_tail (h.tail f) ((h.map f).trans q).symm).symm
theorem Inv.unit (f : R →+* K) : IsUnit ((toMatrixAlgebraElement e).map f) := ArtinAllFieldsProofs.SelmerBlockMultiplicativity.isUnit_of_diag fun i => ((h i).map f).ne_zero
end

section
variable (f : 𝒰 O D.K n → B)
def lx (g : D.K.G) : MatrixVectorAlgebra n B := (toMatrixAlgebraElement ((uS O D.K n).x g)).map f
def lj (v : WildPrime D.K) : MatrixVectorAlgebra n B := (toMatrixAlgebraElement ((uS O D.K n).j v)).map f
def lc (v : WildPrime D.K) (g : Dec v.1) : MatrixVectorAlgebra n B := (toMatrixAlgebraElement ((uS O D.K n).c v g)).map f

variable (S) in
def Sep : Prop := ∀ v : TamePrime D.K, v.1 ∈ S.primes → Function.Injective fun i => (lx f (frob v.1)).y i i
end

theorem tau_off {v : TamePrime D.K} (h : v.1 ∉ S.primes) : tau v.1 ∈ inertiaOff D.K.G S.set := ⟨_, mt S.mem_primes.2 h, (isTau_tau v.2).1.1.1⟩

variable (S) in
structure IsSolutionAtZero (f : 𝒰 O D.K n →+* B) : Prop where
  sols : ∀ r ∈ sols O n S, f r = 0
  t : ∀ j, f ((uS O D.K n).t j) = 0

namespace IsSolutionAtZero
variable {f : 𝒰 O D.K n →+* B} (h : IsSolutionAtZero S f)
include h

theorem t_eq : ((uS O D.K n).map f).t = 0 := funext h.t

theorem x_mul (a b) : ((uS O D.K n).map f).x (a * b) = groupLaw₂ 0 (((uS O D.K n).map f).x a) (((uS O D.K n).map f).x b) := by
  rw [(frame_equations_of_vanishing S f h.1).2.1, h.t_eq]

theorem alg (g) : lx f g = algOf ((uS O D.K n).map f).x g := (inv_x g).ext f (toElement_algebraOf (frame_equations_of_vanishing S f h.1).1 h.x_mul g).symm

theorem one : lx f 1 = 1 := (h.alg 1).trans (algOf_one_of (frame_equations_of_vanishing S f h.1).1)
theorem mul (a b) : lx f (a * b) = lx f a * lx f b := by simpa only [h.alg] using algOf_mul (frame_equations_of_vanishing S f h.1).1 h.x_mul a b
theorem unr {g} (m : g ∈ inertiaOff D.K.G S.set) : lx f g = 1 := (h.alg g).trans (algOf_one_of ((frame_equations_of_vanishing S f h.1).2.2.1 g m))

theorem chart (v : TamePrime D.K) : (lx f (tau v.1)).y = 1 + orderPolyShift 0 (f ∘ (uS O D.K n).η v) (lx f (frob v.1)).y := by
  rw [← h.t_eq]; exact (frame_equations_of_vanishing S f h.1).2.2.2.1 v

theorem η {v : TamePrime D.K} (o : v.1 ∉ S.primes) (i) : f ((uS O D.K n).η v i) = 0 := congrFun ((frame_equations_of_vanishing S f h.1).2.2.2.2.1 v o) i

theorem diag (v : TamePrime D.K) (i) :
    f (1 + (poly ((uS O D.K n).η v)).eval (((uS O D.K n).x (frob v.1)).y i i - 1)) = f (((uS O D.K n).x (tau v.1)).y i i) := by
  refine .trans ?_ (congrFun₂ (h.chart v) i i).symm
  rw [Matrix.add_apply, orderPolyShift_diag, map_add, ← Polynomial.eval_map_apply, Summands₂.map_poly, map_sub, map_one, Matrix.one_apply_eq]
  rfl

theorem frame (v : WildPrime D.K) (g : Dec v.1) : lx f g * lj f v = lj f v * lc f v g := by
  refine eq_of_toEl_eq_of_isUnit_tail (fun j => ?_) ?_
  · rw [MatrixVectorAlgebra.mul_y, tail_mul]; exact ((inv_j v).tail f j).mul ((inv_c v g).tail f j)
  rw [toEl_mul_eq_gmul, toEl_mul_eq_gmul, lx, lj, lc, (inv_x _).map, (inv_j _).map, (inv_c _ _).map, ← h.t_eq]
  exact (frame_equations_of_vanishing S f h.1).2.2.2.2.2 v g

variable (le : c + k ≤ n)
include le

theorem sub : IsSolutionAtZero S (f.comp (subMap O D.K n c k).toRingHom) where
  sols r m := (sup_le h.1 (Ideal.span_le.2 (Set.image_subset_iff.2 fun j _ => h.t j)) : RankInduction₂.sols O n S ⊔ tIdeal O D n (ends c k) ≤ RingHom.ker f) (sols_le_summand le m)
  t j := (congrArg f ((congrArg (·.t j) (map_subMap (O := O) (D := D) le)).trans (Summands₂.blockParameter_eq le _ j))).trans (h.t _)

theorem ofEl_map_subMap {a b} (u : Inv a) (u' : Inv b) (e : a.map (subMap O D.K n c k) = submatrixElement c k (uS O D.K n).t b) (m : ∀ i : ElementCoordinate n, i.val b ∈ IsLocalRing.maximalIdeal _) :
    (toMatrixAlgebraElement a).map (f ∘ subMap O D.K n c k) = bl le ((toMatrixAlgebraElement b).map f) := by
  refine u.ext (f.comp (subMap O D.K n c k).toRingHom) ((congrArg (El.map f) e).trans ?_)
  rw [← submatrixElement_toEl le (u'.tail f), u'.map]
  refine El.ext rfl (funext fun j => ?_)
  obtain ⟨x, q⟩ := Summands₂.isUnit_mn (t := (uS O D.K n).t) m (j := c + k)
  rw [El.map_e, Function.comp, Summands₂.submatrixElement_e, Summands₂.submatrixElement_e, Summands₂.blockParameter_eq le, Summands₂.blockParameter_eq le, map_mul, ← show f ∘ (uS O D.K n).t = 0 from h.t_eq, El.map_y, ← Summands₂.map_orderMinor, ← q,
    Ring.inverse_unit]
  exact congrArg _ (Ring.inverse_unit (Units.map f.toMonoidHom x)).symm

theorem sub_x (g) : lx (f ∘ subMap O D.K n c k) g = bl le (lx f g) :=
  h.ofEl_map_subMap le (inv_x g) (inv_x g) (congrArg (·.x g) (map_subMap (O := O) (D := D) le) :) fun a => Summands₂.universalSolution_coord_mem (.x g a)
theorem sub_j (v) : lj (f ∘ subMap O D.K n c k) v = bl le (lj f v) :=
  h.ofEl_map_subMap le (inv_j v) (inv_j v) (congrArg (·.j v) (map_subMap (O := O) (D := D) le) :) fun a => Summands₂.universalSolution_coord_mem (.j v a)
theorem sub_c (v g) : lc (f ∘ subMap O D.K n c k) v g = bl le (lc f v g) :=
  h.ofEl_map_subMap le (inv_c v g) (inv_c v g) (congrArg (·.c v g) (map_subMap (O := O) (D := D) le) :) fun a => Summands₂.universalSolution_coord_mem (.loc (.c v g a))

theorem sep (s : Sep S f) : Sep S (f ∘ subMap O D.K n c k) := fun v m => by
  rw [h.sub_x le]; exact (s v m).comp (Summands₂.sh_inj le)
end IsSolutionAtZero

variable (S) in
abbrev LocallyFixedTangents (f : 𝒰 O D.K n →ₐ[O] K) := Tan f (sols O n S ∪ Set.range (toLoc O D.K n))

theorem sub_loc (le : c + k ≤ n) (r) : subMap O D.K n c k (toLoc O D.K k r) ∈ Set.range (toLoc O D.K n) := by
  have : IsLocalHom (toLoc O D.K n).toRingHom := ⟨fun _ => IsUnit.of_map (toLoc O D.K n) _⟩
  have e : ((uL O D.K n).sub c k).map (toLoc O D.K n) = ((uS O D.K n).sub c k).toLoc := by
    change _ = (uS O D.K n).toLoc.sub c k
    rw [← map_toLoc]
    exact Loc.ext rfl rfl (Summands₂.map_blockParameter (toLoc O D.K n).toRingHom _) (funext₂ fun v g => Summands₂.map_submatrixElement (toLoc O D.K n).toRingHom _)
  have m := Loc.map_hom (O := O) (P := (uL O D.K n).sub c k) fun a u => Summands₂.sub_mem (Summands₂.universalSolution_coord_mem (O := O) (D := D)) le (.loc a) (by
    change IsUnit (((uS O D.K n).sub c k).toLoc.co a)
    rw [← e]
    exact (congrArg IsUnit (Summands₂.co_map (toLoc O D.K n) ⟨(uL O D.K n).sub c k, 1, 0, 1⟩ (.loc a))).mpr (u.map _))
  suffices (toLoc O D.K n).comp (((uL O D.K n).sub c k).hom O) = (subMap O D.K n c k).comp (toLoc O D.K k) from ⟨_, DFunLike.congr_fun this r⟩
  refine (Loc.hom_map _).symm.trans (.trans (congrArg _ ?_) (Loc.hom_map _))
  change ((uL O D.K k).map (((uL O D.K n).sub c k).hom O)).map (toLoc O D.K n) = ((uL O D.K k).map (toLoc O D.K k)).map (subMap O D.K n c k)
  rw [m, e, map_toLoc, ← map_subMap le]
  rfl

namespace IsSolutionAtZero
variable {f : 𝒰 O D.K n →ₐ[O] K} (h : IsSolutionAtZero S f.toRingHom) {d : 𝒰 O D.K n →ₗ[O] K} (hd : d ∈ LocallyFixedTangents S f)
include h hd

theorem lift : IsSolutionAtZero S (Summands₂.dv hd).lift := by
  have z {r} (a : f r = 0) (b : d r = 0) : (Summands₂.dv hd).lift r = 0 := by simp [Summands₂.DerivationAlong.lift, Summands₂.dv, a, b]
  exact ⟨fun r m => z (h.1 r m) (hd.2 r (.inl m)), fun j => z (h.t j) (hd.2 _ (.inr ⟨_, toLoc_X (.t j)⟩))⟩

theorem tangentCocycle_mul_eq (g) : tangentCocycle ((uS O D.K n).map f) ((uS O D.K n).map d) g * lx f g = lx d g := by
  rw [tangentCocycle, tanAlg, ← show lx f g = solAlg ((uS O D.K n).map f) g from h.alg g,
    ← show (lx f g).du (lx d g) = solAlg (dualSolution ((uS O D.K n).map f) ((uS O D.K n).map d)) g from (h.lift hd).alg g, MatrixVectorAlgebra.du_map_snd]
  exact Ring.inverse_mul_cancel_right _ _ ((inv_x g).unit f.toRingHom)

theorem tan_frame (v : WildPrime D.K) (g : Dec v.1) : lx d g * lj f v + lx f g * lj d v = lj d v * lc f v g := by
  have z : lc d v g = 0 := by
    have : IsLocalHom (toLoc O D.K n).toRingHom := ⟨fun _ => IsUnit.of_map (toLoc O D.K n) _⟩
    rw [lc, ← show ((uL O D.K n).c v g).map (toLoc O D.K n).toRingHom = (uS O D.K n).c v g from
      (congrArg (·.c v g) (map_toLoc (O := O) (F := D.K) (n := n)) :), ofEl_map_localHom]
    ext <;> exact hd.2 _ (.inr ⟨_, rfl⟩)
  have : (lx f g).du (lx d g) * (lj f v).du (lj d v) = (lj f v).du (lj d v) * (lc f v g).du (lc d v g) := (h.lift hd).frame v g
  rw [MatrixVectorAlgebra.dualElement_mul, MatrixVectorAlgebra.dualElement_mul, z, mul_zero, add_zero] at this
  exact (dualElement_inj this).2

theorem tan_sub (le : c + k ≤ n) : d ∘ₗ (subMap O D.K n c k).toLinearMap ∈ LocallyFixedTangents S (f.comp (subMap O D.K n c k)) := by
  refine ⟨fun a b => by simp [hd.1], ?_⟩
  rintro r (m | ⟨r, rfl⟩)
  · simpa [Summands₂.DerivationAlong.lift, Summands₂.dv] using congrArg TrivSqZeroExt.snd (((h.lift hd).sub le).1 r m)
  · exact hd.2 _ (.inr (sub_loc le r))

variable (s : Sep S f) {ψ : D.K.G → K} (unr : ∀ g ∈ inertiaOff D.K.G S.set, ψ g = 0) (wild : ∀ (v : WildPrime D.K) (g : Dec v.1), ψ g = 0)
include s unr wild

theorem eq_tw (x : ∀ g, lx d g = ψ g • lx f g) (j : ∀ v, lj d v = 0) : (uS O D.K n).map d = ((uS O D.K n).map f).tw ψ := by
  have z (r) : d (toLoc O D.K n r) = 0 := hd.2 _ (.inr ⟨_, rfl⟩)
  have l : ((uS O D.K n).map d).toLoc = (((uS O D.K n).map f).tw ψ).toLoc := by
    refine (congrArg (Loc.map d) (map_toLoc (O := O) (F := D.K) (n := n))).symm.trans ((congrArg (Loc.map · (uL O D.K n)) (funext z)).trans ?_)
    ext <;> simp [Sol.tw, Par.tw, scalarTwistElement, wild, z]
  refine Sol.ext (congrArg (·.w) l) (congrArg (·.δ) l) (congrArg (·.t) l) (congrArg (·.c) l) (funext fun g => ?_) (funext₂ fun v i => ?_) (funext fun v => ?_)
  · have := toEl_map_eq_scalarTwistElement (Summands₂.dv hd) (x g)
    rwa [(inv_x g).eq] at this
  · by_cases m : v.1 ∈ S.primes
    · refine chart_eq (Summands₂.dv hd) (y := fun i => ((uS O D.K n).x (frob v.1)).y i i) (η := (uS O D.K n).η v) (s v m) (fun i => ⟨congrArg (·.y i i) (x _)⟩) (fun i => ⟨?_⟩) i
      have e (r) : ((Summands₂.dv hd).lift r).snd = (Summands₂.dv hd).d r := zero_add _
      rw [← e, (h.lift hd).diag, e, diag (f := (Summands₂.dv hd).f) h]
      exact congrArg (·.y i i) (x _)
    have a (i) : f ((uS O D.K n).η v i) = 0 := h.η m i
    simpa [Summands₂.DerivationAlong.lift, Summands₂.dv, Sol.tw, twChart, unr _ (tau_off m), poly, a] using congrArg TrivSqZeroExt.snd ((h.lift hd).η m i)
  have := toEl_map_eq_scalarTwistElement (Summands₂.dv hd) ((j v).trans (zero_smul K _).symm)
  rw [(inv_j v).eq] at this
  exact this.trans (by ext <;> simp [scalarTwistElement, Sol.tw])

theorem sub_tw (le : c + k ≤ n) {e} (he : e ∈ LocallyFixedTangents S (f.comp (subMap O D.K n c k))) (x : ∀ g, bl le (lx d g) = lx e g + ψ g • bl le (lx f g))
    (j : ∀ v, bl le (lj d v) = lj e v) :
    (uS O D.K k).map (fun r => d (subMap O D.K n c k r) - e r) = ((uS O D.K k).map (f.comp (subMap O D.K n c k))).tw ψ := by
  refine eq_tw (f := f.comp (subMap O D.K n c k)) (h.sub le) (sub_mem (h.tan_sub hd le) he) (h.sep le s) unr wild (fun g => ?_) fun v => ?_
  · have : (lx (f ∘ subMap O D.K n c k) g).du (lx (d ∘ subMap O D.K n c k) g) = _ := ((h.lift hd).sub_x le g).trans (block_du_comm le (lx f g) (lx d g))
    change lx (d ∘ subMap O D.K n c k) g - lx e g = ψ g • lx (f ∘ subMap O D.K n c k) g
    rw [(dualElement_inj this).1, (dualElement_inj this).2, x, add_sub_cancel_left]
  have : (lj (f ∘ subMap O D.K n c k) v).du (lj (d ∘ subMap O D.K n c k) v) = _ := ((h.lift hd).sub_j le v).trans (block_du_comm le (lj f v) (lj d v))
  exact sub_eq_zero.2 ((dualElement_inj this).2.trans (j v))
end IsSolutionAtZero

end ArtinAllFields.EF.RankInduction₂.SelmerToDerivation
