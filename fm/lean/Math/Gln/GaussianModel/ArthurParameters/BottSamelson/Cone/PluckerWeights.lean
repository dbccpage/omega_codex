import Gln.GaussianModel.ArthurParameters.BottSamelson.Defs
import Gln.GaussianModel.ArthurParameters.BottSamelson.Weight

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word Loop Filter
open scoped LaurentSeries
variable (w : List C.Node) (k : Type) [Field k] [Algebra k R] (j : ℕ) {b : n} {ξ : (ι → ℤ) × ℤ →+ ℤ}

structure Contracts (ξ : (ι → ℤ) × ℤ →+ ℤ) : Prop where
  root {a : C.AffRoot} : a.Pos → ξ (a.root.wt, a.level) < 0
  entry {a b j} : G.depth b a ≤ j ↔ ξ (G.wt a - G.wt b, j) ≤ 0

variable (C) in
def contraction (N : ℤ) : (ι → ℤ) × ℤ →+ ℤ := .mk' (fun p => -(N * p.2 + p.1 ⬝ᵥ C.reg)) fun _ _ => by simp; ring

theorem eventually_contracts : ∀ᶠ N in atTop, G.Contracts (contraction C N) := by
  have key (x : ℤ) : ∀ᶠ N in atTop, ∀ j, (0 < j → 0 < N * j + x) ∧ (j < 0 → N * j + x < 0) ∧ (j = 0 → N * j = 0) :=
    ((eventually_gt_atTop x).and (eventually_gt_atTop (-x))).mono fun N h j => ⟨fun _ => by nlinarith, fun _ => by nlinarith, by simp +contextual⟩
  filter_upwards [eventually_all.2 fun α : C.Root => key (α.wt ⬝ᵥ C.reg), eventually_all.2 fun p : n × n => key ((G.wt p.1 - G.wt p.2) ⬝ᵥ C.reg)] with N p q
  obtain ⟨M, h⟩ := AffRoot.exists_height C
  refine ⟨fun {a} pos => neg_neg_of_pos ?_, fun {a b j} => ?_⟩
  · exact pos.elim (p _ _).1 fun e => by simpa [e.1] using (h a).1 pos
  · have := q (a, b) j
    simp only [depth, contraction, AddMonoidHom.mk'_apply] at this ⊢; omega

def wedge (S : ∀ b, G.Rows w k j b) : StepCoordinateRing k := ∏ b, G.plucker w k j b (S b)

variable {w k j} in
def excess (S : G.Rows w k j b) : (ι → ℤ) × ℤ := (∑ i, (G.rowWt (S i) - G.rowWt i.1)).2

@[simp] theorem excess_top : G.excess (G.top b (G.width w k j)) = 0 := by simp [excess, top]

theorem wedge_mem_forms (S) : G.wedge w k j S ∈ forms k (G.tower w k).γ (∑ b, G.hodge w k j b + (0, ∑ b, G.excess (S b))) := by
  convert SetLike.prod_mem_graded (forms k (G.tower w k).γ) _ _ fun b (_ : b ∈ Finset.univ) => G.plucker_mem_forms w k j b (S b) using 2
  · rw [Finset.sum_add_distrib]
    exact congrArg _ (Prod.ext (by simp [Prod.fst_sum, rowWt]) (Prod.snd_sum ..).symm)
  · rfl

theorem wedge_mem (l : j ≤ w.length) (S) : G.wedge w k j S ∈ (G.model w k).A := Subalgebra.prod_mem _ fun b _ => (G.pluckerForm w k j b l (S b)).val.2

theorem exists_wedge (m : Gal R) (p : Ideal R) [h : p.IsPrime] : ∃ S, value m (G.wedge w k j S) ∉ p := by
  have this (b : n) : ∃ S, value m (G.plucker w k j b S) ∉ p := not_forall.1 fun all =>
    h.ne_top (top_unique ((G.span_plucker w k j b m).ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 all))))
  choose S no using this
  exact ⟨S, by simp [wedge, Ideal.IsPrime.prod_mem_iff, no]⟩

theorem isUnit_wedge {m : Gal R} (h : G.chamber w m j ∈ G.I (loop R)) : IsUnit (value m (G.wedge w k j fun _ => G.top _ _)) :=
  (G.birkhoff_iff w k j).1 ⟨1, one_mem _, by simpa⟩

@[simp] theorem chamber_one : G.chamber w (1 : Gal R) j = 1 := by induction j <;> simp [chamber, *]

theorem wedge_ne_zero : G.wedge w k j (fun _ => G.top _ _) ≠ 0 := fun e => by
  simpa [e] using G.isUnit_wedge w k j (m := (1 : Gal k)) (by simp)

theorem sum_hodge_eq_zero {i} (l : j ≤ i) : (∑ b, G.hodge w k j b).1 i = 0 := by
  let e : Degree ι →+ ℤ := .mk' (·.1 i) fun _ _ => rfl
  have : G.wedge w k j (fun _ => G.top _ _) ∈ forms k (fun j a => e ((G.tower w k).γ j a)) 0 := fun R _ _ χ m => by
    rw [χ.map_zero_eq_one, one_mul]
    refine ((G.tower w k).invariants j).prod_mem (fun b _ => G.plucker_mem w k j b le_rfl _) R _ _ (.of_eq fun x p => ?_)
    have p := p.trans_le l
    apply SL2.ext <;> simp [Word.scale, e, degrees, p.ne', (G.tower w k).slope_eq_zero p.le]
  have := (value_orbit (forms_comp e (G.wedge_mem_forms w k j _)) (univ k)).symm.trans (value_orbit this _)
  simpa [e] using (AddMonoidAlgebra.single_left_inj (by simpa using G.wedge_ne_zero w k j)).1 this

namespace Contracts
variable {G w k j} (h : G.Contracts ξ)
include h

theorem le_excess {S : G.Rows w k j b} (ne : G.plucker w k j b S ≠ 0) : ∑ i, max (ξ (G.wt (S i).1.1 - G.wt b, (S i).1.2)) 0 ≤ ξ (G.excess S) := by
  have inj : S.Injective := fun x y e => by_contra fun no => ne (det_zero_of_row_eq no (by ext; simp [e]))
  let f (p : n × ℤ) := ξ (G.wt p.1 - G.wt b, p.2)
  have a : ξ (G.excess S) = ∑ i, f (S i) - ∑ i : G.inside b (G.width w k j), f i := by
    rw [← Finset.sum_sub_distrib, excess, Prod.snd_sum, map_sum]
    simp [f, ← map_sub, rowWt]
  have c : ∑ i : G.inside b (G.width w k j), f i = ∑ p : window n (G.width w k j), min (f p) 0 := by
    rw [Finset.sum_coe_sort _ f, Finset.sum_coe_sort _ fun p => min (f p) 0, inside, Finset.sum_filter]
    simp only [h.entry, min_def, f]
  have d : ∑ i, -min (f (S i)) 0 ≤ ∑ p : window n (G.width w k j), -min (f p) 0 :=
    (Finset.sum_map _ ⟨S, inj⟩ fun p => -min (f p) 0).ge.trans (Finset.sum_le_univ_sum_of_nonneg (by simp))
  have : ∑ i, f (S i) = ∑ i, max (f (S i)) 0 + ∑ i, min (f (S i)) 0 := by simp [← Finset.sum_add_distrib]
  simp only [Finset.sum_neg_distrib] at d
  change ∑ i, max (f (S i)) 0 ≤ _
  omega

theorem dvd_wedge {S : ∀ b, G.Rows w k j b} (l : ξ (∑ b, G.excess (S b)) ≤ 0) : G.wedge w k j (fun _ => G.top _ _) ∣ G.wedge w k j S := by
  obtain e | ne := eq_or_ne (G.wedge w k j S) 0
  · simp [e]
  have le := (Finset.sum_le_sum fun b m => h.le_excess (Finset.prod_ne_zero_iff.1 ne b m)).trans ((map_sum ..).ge.trans l)
  refine Finset.prod_dvd_prod_of_dvd _ _ fun b m => ?_
  replace le := (Finset.single_le_sum (fun _ _ => by positivity) m).trans le
  let σ (i) : G.inside b (G.width w k j) := ⟨S b i, Finset.mem_filter.2 ⟨(S b i).2,
    h.entry.2 (le_of_max_le_left ((Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i)).trans le :))⟩⟩
  refine Dvd.intro_left ((1 : Matrix _ _ (StepCoordinateRing k)).submatrix σ id).det ((det_mul ..).symm.trans (congrArg det ?_))
  ext x y
  simp [mul_apply, one_apply]; rfl

theorem mem_I_iff {m : Gal R} : G.chamber w m j ∈ G.I (loop R) ↔ ∀ S : ∀ b, G.Rows w k j b, 0 < ξ (∑ b, G.excess (S b)) → value m (G.wedge w k j S) = 0 := by
  refine ⟨fun mem S pos => ?_, fun z => ?_⟩
  · have lim (S) := ((G.tower w k).value_limit (fun _ => false) (d := j) (f := G.wedge w k j S) (Subalgebra.prod_mem _ fun b _ => G.plucker_mem w k j b le_rfl _)
      (G.wedge_mem_forms w k j S) ξ (c := (0 : ℕ → k)) (by simp)).2
    simp only [show chart (fun _ => false) (0 : ℕ → k) = 1 from funext (by simp [chart]), map_add, Tower.weight_mk, left_eq_ite_iff] at lim
    have e := Classical.not_not.1 (mt (lim _) (G.isUnit_wedge w k j (m := (1 : Gal k)) (by simp)).ne_zero)
    simp only [excess_top, Finset.sum_const_zero, map_zero] at e
    have z := congrArg (Algebra.ofId k R) (lim S (by omega))
    rw [map_value, show Gal.map _ 1 = (1 : Gal R) from funext fun _ => map_one _, map_zero] at z
    choose c e using fun b => G.plucker_of_le k (m' := 1) (w := w) (j := j) (b := b) (m := m) (by simpa using (G.lattice_mul b 1 mem).le)
    simp only [wedge, map_prod] at z ⊢
    simp [e, Finset.prod_mul_distrib, z]
  have u : IsUnit (value m (G.wedge w k j fun _ => G.top _ _)) := by_contra fun no => by
    obtain ⟨p, _, mem⟩ := exists_max_ideal_of_mem_nonunits no
    obtain ⟨S, no⟩ := G.exists_wedge w k j m p
    exact no ((lt_or_ge 0 _).elim (fun l => z S l ▸ p.zero_mem) fun l => p.mem_of_dvd (map_dvd _ (h.dvd_wedge l)) mem)
  obtain ⟨p, B⟩ := (G.birkhoff_iff w k j).2 u
  rw [wedge, map_prod, IsUnit.prod_univ_iff] at u
  suffices p ∈ G.I (loop R) by simpa using mul_mem this B.plus
  refine G.mem_I_iff.2 ⟨B.minus.1, fun a b => mem_pow.2 fun i l => ?_⟩
  obtain deep | le := lt_or_ge i (-G.width w k j)
  · exact mem_pow.1 (B.bounded k a b) i deep
  let q : window n (G.width w k j) := ⟨(a, i), mem_window.2 ⟨le, by simp only [depth] at l ⊢; omega⟩⟩
  refine (u b).mul_left_eq_zero.1 ((B.coeff_mul_tau k b q).trans ?_)
  have := z (Function.update (fun _ => G.top _ _) b (G.swapRow w k j b q)) (by
    rw [Fintype.sum_eq_single b (by simp +contextual), Function.update_self, excess,
      Fintype.sum_eq_single ⟨(b, 0), by simp [inside, depth]⟩ fun x ne => by simp [swapRow, Function.update_of_ne ne, top]]
    simpa [swapRow, rowWt, q] using mt h.entry.2 l.not_ge)
  rwa [wedge, map_prod, Fintype.prod_eq_mul_prod_compl b, Function.update_self,
    IsUnit.mul_left_eq_zero (IsUnit.prod_iff.2 fun c ne => by rw [Function.update_of_ne (by simpa using ne)]; exact u c)] at this

end Contracts
end ArthurParameters.Chevalley
