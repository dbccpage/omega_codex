import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Lattice.NonnegativeSolutions
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Lattice.MaximumPrinciple
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
namespace L
open Br
variable {B : Br} (hd : BasedRingDeepChamberStatement) {io : WeightLattice n → B.E}
variable (io) in
def Gd (r : B.A) (f : WeightLaurentPolynomials n) : Prop := ∀ᶠ a in deep n, r * B.b (io a) = shA (fun a => B.b (io a)) a f
theorem Gd.add {r f r' f'} (a : Gd io r f) (c : Gd io r' f') : Gd io (r + r') (f + f') := (a.and c).mono fun _ x => by rw [add_mul, map_add, x.1, x.2]
theorem Gd.smul {r f} (a : Gd io r f) (k : ℤ) : Gd io (k • r) (k • f) := a.mono fun _ x => by rw [smul_mul_assoc, map_zsmul, x]
theorem Gd.one : Gd io 1 1 := .of_forall fun _ => by rw [one_mul, shiftAction_one]
include hd
theorem Gd.ap {r f} (a : Gd io r f) (g) : ∀ᶠ a in deep n, r * shA (fun a => B.b (io a)) a g = shA (fun a => B.b (io a)) a (g * f) :=
  (hd.congr a g).mono fun a x => by rw [shiftAction_mul, ← x]; exact map_shiftAction _ (AddMonoidHom.mulLeft r) a g
theorem Gd.mul {r f r' f'} (a : Gd io r f) (c : Gd io r' f') : Gd io (r * r') (f * f') := (c.and (a.ap hd f')).mono fun _ x => by rw [mul_assoc, x.1, x.2, mul_comm]
theorem Gd.pow {r f} (a : Gd io r f) (k : ℕ) : Gd io (r ^ k) (f ^ k) := k.rec (by simpa using Gd.one) fun k q => by rw [pow_succ, pow_succ]; exact q.mul hd a
variable (ij : ∃ Ω ∈ deep n, Set.InjOn io Ω)
include ij
theorem co_sh (f ν) : ∀ᶠ a in deep n, B.b.repr (shA (fun a => B.b (io a)) a f) (io (a + ν)) = f.coeff ν := by
  obtain ⟨Ω, m, i⟩ := ij
  refine ((hd.all m f.coeff.support).and (hd.sh m ν)).mono fun a x => ?_
  rw [← B.b.coord_apply, map_shiftAction, shiftAction_congr (G := fun c => co (a + ν) (tm c)) fun μ y => by simp [coeff_monomial_weight, Finsupp.single_apply, i.eq_iff (x.1 μ y) x.2], shiftAction_addHom_monomial, mul_comm, co_ap, coeff_mul_monomial_weight, add_sub_cancel_left]
theorem sh_inj {f g} {l : Filter (WeightLattice n)} [l.NeBot] (u : l ≤ deep n) (c) (e : ∀ᶠ a in l, shA (fun a => B.b (io a)) (a + c) f = shA (fun a => B.b (io a)) (a + c) g) : f = g := by
  ext ν
  obtain ⟨a, x, y, z⟩ := (e.and (u (hd.sh ((co_sh hd ij f ν).and (co_sh hd ij g ν)) c))).exists
  rw [← y, x, z]
theorem Gd.uq {r f g} (a : Gd io r f) (c : Gd io r g) : f = g := have := (hd n).1; sh_inj hd ij le_rfl 0 ((a.and c).mono fun _ x => by rw [add_zero, ← x.1, x.2])
theorem Gd.blk {r P v} (a : Gd io r P) (x : Gd io (B.x + B.s B.x) (∑ i, (tm (e1 i) + tm (-e1 i)))) (p : 0 ≤ B.b.repr v) (q : 0 ≤ B.b.repr (r - v)) : ∃ f, Gd io v f := by
  let C : WeightLattice n → WeightLaurentPolynomials n := fun a => ∑ ν ∈ P.coeff.support, B.b.repr (v * B.b (io a)) (io (a + ν)) • tm ν
  have le : ∀ a w, 0 ≤ B.b.repr (v * B.b (io a)) w ∧ B.b.repr (v * B.b (io a)) w ≤ B.b.repr (r * B.b (io a)) w := fun a w =>
    ⟨B.pos_mul p (B.pos_b _) w, by simpa [sub_mul] using B.pos_mul q (B.pos_b (io a)) w⟩
  have e : ∀ᶠ a in deep n, v * B.b (io a) = shA (fun a => B.b (io a)) a (C a) := by
    obtain ⟨Ω, m, i⟩ := ij
    refine (a.and (hd.all m P.coeff.support)).mono fun a x => ?_
    simp only [C, map_sum, map_zsmul, shiftAction_monomial]
    rw [← Finset.sum_image (f := fun w => B.b.repr (v * B.b (io a)) w • B.b w) (g := fun ν => io (a + ν)) fun ν y μ z e => add_left_cancel (i (x.2 ν y) (x.2 μ z) e)]
    refine (B.a_sum _).trans (Finset.sum_subset (fun w y => by_contra fun z => Finsupp.mem_support_iff.1 y ((le a w).1.antisymm' ((le a w).2.trans_eq ?_))) fun w _ z => by rw [Finsupp.notMem_support_iff.1 z, zero_smul])
    rw [x.1, ← B.b.coord_apply, map_shiftAction]
    exact Finset.sum_eq_zero fun ν y => by simp [show io (a + ν) ≠ w from fun t => z (Finset.mem_image.2 ⟨ν, y, t⟩)]
  let S : Set (WeightLaurentPolynomials n) := (fun c : P.coeff.support → ℤ => ∑ ν, c ν • tm ν.1) '' Set.Icc 0 fun ν => P.coeff ν
  have fi : S.Finite := (Set.finite_Icc _ _).image _
  have m : ∀ᶠ a in deep n, C a ∈ S := (a.and ((eventually_all_finset P.coeff.support).2 fun ν _ => co_sh hd ij P ν)).mono fun a x =>
    ⟨fun ν => B.b.repr (v * B.b (io a)) (io (a + ν)), ⟨fun ν => (le a _).1, fun ν => (le a _).2.trans_eq (by rw [x.1, x.2 ν ν.2])⟩, Finset.sum_coe_sort P.coeff.support fun ν => B.b.repr (v * B.b (io a)) (io (a + ν)) • tm ν⟩
  obtain ⟨f, t⟩ := (hd n).2.2.2 C (eventually_all.2 fun i => mem_iff_ultrafilter.2 fun U u => by
    choose G g h using fun ν => (U.eventually_exists_mem_iff (P := fun f a => C (a + ν) = f) fi).1 (u ((hd.sh m ν).mono fun a x => ⟨_, x, rfl⟩))
    have k : ∀ ν, ∀ᶠ a in U, v * B.b (io (a + ν)) = shA (fun a => B.b (io a)) (a + ν) (G ν) := fun ν => ((h ν).and (u (hd.sh e ν))).mono fun a x => x.1 ▸ x.2
    have := lattice_maximum_principle (fi.subset (Set.range_subset_iff.2 g)) (fun c => sh_inj hd ij u c (by
      filter_upwards [k c, eventually_all.2 fun i => (k (c + e1 i)).and (k (c - e1 i)), u (hd.sh x c), u (hd.sh (x.ap hd (G c)) c)] with a k1 k2 k3 k4
      rw [mul_comm, ← k4, ← k1, mul_left_comm, k3]
      simp only [map_sum, map_add, shiftAction_monomial, shiftAction_monomial_mul, Finset.mul_sum, mul_add, add_assoc, ← sub_eq_add_neg, add_sub_assoc, k2])) (e1 i) 0
    exact ((h (e1 i)).and (h 0)).mono fun a x => by rw [x.1, this, ← x.2, add_zero])
  exact ⟨f, (e.and t).mono fun a x => x.2 ▸ x.1⟩
omit hd ij in
theorem _root_.UnramifiedPlaces.BasedRingRigidity.psi (hd : BasedRingDeepChamberStatement) : BasedRingPsiStatement := fun n B Φ io g h => by
  have := (hd n).1
  have ij : ∃ Ω ∈ deep n, Set.InjOn io Ω := ⟨_, h, fun a x c y e => toLex.injective (le_antisymm (y.2.1 a (by rw [← e, x.1]; simp)) (x.2.1 c (by rw [e, y.1]; simp)))⟩
  have x : Gd io B.x (es n 1) := h.mono fun a x => by simp [es1, x.2.2.1]
  have y : Gd io (B.s B.x) (bar (es n 1)) := h.mono fun a x => by simp [es1, x.2.2.2, sub_eq_add_neg]
  choose F f using B.ind (p := fun r => ∃ f, Gd io r f) (fun u => let ⟨a, c, e⟩ := le_gen u; ((x.pow hd a).mul hd (y.pow hd c)).blk hd ij (by simpa [es1, Finset.sum_add_distrib] using x.add y) (B.pos_b u) e)
    ⟨0, .of_forall (by simp)⟩ (fun _ _ ⟨_, a⟩ ⟨_, c⟩ => ⟨_, a.add c⟩) fun k _ ⟨_, a⟩ => ⟨_, a.smul k⟩
  have co : ∀ r ν, ∀ᶠ a in deep n, B.b.repr (r * B.b (io a)) (io (a + ν)) = (F r).coeff ν := fun r ν => ((f r).and (co_sh hd ij (F r) ν)).mono fun a x => x.1 ▸ x.2
  refine ⟨RingHom.mk' ⟨⟨F, (f 1).uq hd ij .one⟩, fun r r' => (f _).uq hd ij ((f r).mul hd (f r'))⟩ fun r r' => (f _).uq hd ij ((f r).add (f r')), ⟨(f _).uq hd ij x, fun r => ?_, fun u ν => ?_, fun r => ?_⟩, ij, f⟩
  · ext ν
    obtain ⟨a, u, v⟩ := ((co (B.s r) ν).and (hd.sh (co r (-ν)) ν)).exists
    exact u.symm.trans (((B.repr_mul_basis_reciprocity r _ _).symm.trans (by simpa using v)).trans (co_bar (F r) ν).symm)
  · obtain ⟨a, v⟩ := (co (B.b u) ν).exists
    exact (B.pos _ _ _).trans_eq v
  · have p : ∀ a, (0 : ℝ) < B.d (B.b (io a)) := fun a => Int.cast_pos.2 (B.dp _)
    have := tendsto_nhds_unique (tendsto_finsetSum (F r).coeff.support fun ν _ => (rat hd p (hm g h) ν).const_mul ((F r).coeff ν : ℝ)) ((tendsto_const_nhds (x := (B.d r : ℝ))).congr' ((f r).mono fun a x => by
      have := congrArg B.d x
      rw [map_mul, map_shiftAction, ← sh_eq, sh] at this
      simp only [← mul_div_assoc, ← Finset.sum_div, eq_div_iff (p a).ne']; exact_mod_cast this))
    show ev 1 (F r) = _
    rw [ev1, ← sh_eq, sh]; simp only [smul_eq_mul]; exact_mod_cast this
end L
end UnramifiedPlaces.BasedRingRigidity
