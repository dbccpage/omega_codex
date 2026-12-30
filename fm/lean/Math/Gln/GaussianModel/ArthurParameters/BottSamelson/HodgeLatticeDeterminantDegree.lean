import Gln.GaussianModel.ArthurParameters.BottSamelson.Chart
import Gln.GaussianModel.ArthurParameters.BottSamelson.Defs

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word Loop
open scoped LaurentSeries
variable {w : List C.Node} {k : Type} [Field k] {j N : ℕ} (b : n) (v : C.AffWeyl) (s : C.Node)

def depthAt (a : n) : ℤ := G.wt a ⬝ᵥ v.shift + if 0 ≤ (v.lin⁻¹.wt (G.wt a) - G.wt b) ⬝ᵥ C.reg then 0 else 1

theorem lattice_affLift : G.lattice b (G.affLift (loop R) v) = above R (G.depthAt b v) := by
  have key (v : C.AffWeyl) {φ ψ x} (m : x ∈ above R φ) (h : ∀ a c, G.wt a = v.lin.wt (G.wt c) → ψ a ≤ G.wt a ⬝ᵥ v.shift + φ c) :
      act (G.affLift (loop R) v) x ∈ above R ψ := mem_above.2 fun a => sum_mem fun c _ => by
    simp only [affLift, Units.val_mul, coe_cochar, diagonal_mul]
    by_cases z : (G.lift v.lin : GL n R⸨X⸩) a c = 0
    · simp [z]
    exact Disc.mul_mem _ (Disc.mul_mem _ (Disc.zpow_mem _ _) (((G.mem_hyper _).1 (G.lift_mem_hyper (loop R) _)).2 a c) le_rfl) (mem_above.1 m c)
      (by simpa using h a c (G.wt_lift _ a c z))
  refine le_antisymm (fun x m => by simpa using key v (ψ := G.depthAt b v) m fun a c e => by simp [depthAt, depth, e]) fun x m => ?_
  rw [← G.lattice_mul b _ (inv_mem (G.affLift_inv _ v⁻¹)), inv_inv, _root_.mul_inv_rev, mul_inv_cancel_left, mem_lattice, inv_inv]
  exact key _ m fun a c e => by simp [depthAt, depth, e]

def lineDeg : ℤ := ∑ a, (G.depthAt b s.refl a - G.depth b a) * (G.wt a ⬝ᵥ s.aff.root.co)

theorem lineDeg_pos : 0 ≤ G.lineDeg b s ∧ (0 < G.wt b ⬝ᵥ s.aff.root.co → 0 < G.lineDeg b s) := by
  have sign : s.aff.level = 0 ∧ 0 < s.aff.root.wt ⬝ᵥ C.reg ∨ s.aff.level = 1 ∧ s.aff.root.wt ⬝ᵥ C.reg < 0 := by
    obtain i | ⟨θ, h⟩ := s; exacts [.inl ⟨rfl, C.A_reg_pos i⟩, .inr ⟨rfl, by simpa [Node.aff, Root.Pos] using h.pos⟩]
  have (a : _) : 0 ≤ (G.depthAt b s.refl a - G.depth b a) * (G.wt a ⬝ᵥ s.aff.root.co) := by
    obtain ⟨e, p⟩ | ⟨e, p⟩ := sign <;> simp [depthAt, depth, e, Root.refl_wt] <;> obtain l | l | l := lt_trichotomy (G.wt a ⬝ᵥ s.aff.root.co) 0 <;> split_ifs <;> nlinarith
  refine ⟨Finset.sum_nonneg fun a _ => this a, fun h => Finset.sum_pos' (fun a _ => this a) ⟨b, by simp, mul_pos ?_ h⟩⟩
  obtain ⟨e, p⟩ | ⟨e, p⟩ := sign <;> simp [depthAt, depth, e, Root.refl_wt] <;> split_ifs <;> nlinarith

theorem sum_lineDeg_pos : 0 < ∑ b, G.lineDeg b s := by
  obtain ⟨a, pos⟩ : ∃ a, 0 < G.wt a ⬝ᵥ s.aff.root.co := by
    by_contra! no; exact s.aff.root.co_ne_zero (neg_eq_zero.1 (G.eq_zero_of_nonneg (by simpa)))
  exact Finset.sum_pos' (fun b _ => (G.lineDeg_pos b s).1) ⟨a, by simp, (G.lineDeg_pos a s).2 pos⟩

namespace IsBasis
variable {G b}

theorem sum_rows {g V} (h : G.IsBasis (R := k) b g N V) {φ} (e : G.lattice b g = above k φ) {S : _ → window n N} (ne : (V.submatrix S id).det ≠ 0) :
    ∑ i, (G.wt (S i).1.1 - G.wt i.1.1) = ∑ a, (G.depth b a - φ a) • G.wt a := by
  have single {φ : n → ℤ} {a i} : Pi.single a (.single i 1) ∈ above k φ ↔ φ a ≤ i :=
    ⟨fun h => not_lt.1 fun l => by simpa using h a i l, fun h c j l => by by_cases e : c = a; exacts [by simp [e, ((e ▸ l).trans_le h).ne], by simp [e]]⟩
  have bound (a) : -N ≤ φ a ∧ φ a ≤ N + 1 :=
    ⟨single.1 (G.lattice_le b h.1 (e.ge (single.2 le_rfl))), single.1 (e.le (G.le_lattice b h.2 ((single (a := a)).2 le_rfl)))⟩
  have sum {φ : n → ℤ} (h : ∀ a, -N ≤ φ a ∧ φ a ≤ N + 1) : ∑ p ∈ window n N with φ p.1 ≤ p.2, G.wt p.1 = ∑ a, (N + 1 - φ a) • G.wt a := by
    rw [Finset.sum_finset_product _ .univ (fun a => .Icc (φ a) N) fun p => by have := h p.1; simp; omega]
    exact Finset.sum_congr rfl fun a _ => by simp [← natCast_zsmul, h a]
  have : ∑ i, G.wt (S i).1.1 = ∑ p ∈ window n N with φ p.1 ≤ p.2, G.wt p.1 := by
    refine Finset.sum_bij (fun i _ => S i) (fun i _ => Finset.mem_filter.2 ⟨(S i).2, not_lt.1 fun l => ne (det_eq_zero_of_row_eq_zero i fun c => ?_)⟩)
      (fun i _ j _ e => by_contra fun no => ne (det_zero_of_row_eq no (congrArg V (Subtype.ext e)))) (fun p m => ?_) fun _ _ => rfl
    · simpa [embed_apply, -mem_window] using e.le ((h.mem _).2 ⟨Pi.single c 1, rfl⟩) _ _ l
    rw [Finset.mem_filter] at m
    obtain ⟨c, f⟩ := (h.mem (Pi.single ⟨p, m.1⟩ 1)).1 (by simpa [e, embed, single] using m.2)
    by_contra! no
    obtain rfl : c = 0 := eq_zero_of_mulVec_eq_zero ne (funext fun i => (congr_fun f (S i)).trans (Pi.single_eq_of_ne (M := fun _ => k) (i := (⟨p, m.1⟩ : window n N)) (i' := S i) (fun e => no i (by simp) congr(($e).1)) _))
    simpa using f.symm
  rw [Finset.sum_sub_distrib, this, sum bound, Finset.sum_coe_sort (G.inside b N) fun p => G.wt p.1, inside, sum fun a => by unfold depth; omega, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by module

theorem exists_minor {g V} (h : G.IsBasis (R := k) b g N V) : ∃ S, (V.submatrix S id).det ≠ 0 := by
  obtain ⟨U, f⟩ := h.split
  have : (U * V).det = ∑ S : _ → window n N, (∏ i, U i (S i)) * (V.submatrix S id).det := by
    simp only [← det_mul_column]
    exact .trans (congrArg det (by ext; simp [mul_apply])) (detRowAlternating.map_sum fun i q => U i q • V q)
  by_contra! no; simp [f, no] at this

theorem degree_eq {V} (h : G.IsBasis b (G.chamber w (univ k) j) N V) (le : j ≤ w.length) {g}
    (mem : ∀ S : _ → window n N, (V.submatrix S id).det ∈ forms k (G.tower w k).γ (g + ∑ i, (G.rowWt (S i) - G.rowWt i.1))) :
    g.2 = 0 ∧ ∀ i (_ : i < w.length), 2 * g.1 i = if i < j then G.lineDeg b w[i] else 0 := by
  have wt (i d) : (G.tower w k).weight (· == i) d g = g.2 - if i < d then g.1 i • (slope w i).2 else 0 := by
    clear mem
    induction d generalizing g with
    | zero => simp [Tower.weight]
    | succ d ih =>
      obtain l | rfl | l := lt_trichotomy i d
      exacts [by simp [Tower.weight, ih, l, l.ne', l.le, degrees], by simp [Tower.weight, ih, degrees]; rfl, by simp [Tower.weight, ih, l.ne, l.not_gt, l.not_ge, degrees]]
  have lat (i) : G.lattice b (G.chamber w (chart (· == i) (0 : ℕ → k)) j) = above k (G.depthAt b (path w (· == i) j)) := by
    obtain ⟨_, rfl, z, f⟩ := G.chamber_chart w (· == i) (c := (0 : ℕ → k)) (H := ⊥) le (by simp)
    rw [f, G.lattice_mul b _ (G.affTorus_mem _ z), one_mul, lattice_affLift]
  have pa (i j) : path w (· == i) j = if i < j then w[i]?.elim 1 Node.refl else 1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [path, ih]; grind
  have zero : g.2 = 0 := by
    have B : G.Birkhoff (G.chamber w (chart (· == w.length) (0 : ℕ → k)) j) 1 :=
      ⟨one_mem _, by simp [← G.pos_eq_one _ (G.chamber_mem w _ j), G.retracts_chart w _ (c := (0 : ℕ → k)) (by simp) j le, pa, le.not_gt]⟩
    simpa [top, wt] using (G.tower w k).weight_eq_zero _ (h.minor_mem le _) (mem (G.top b N)) ((value_minor _ _).trans_ne ((h.at_gal _).isUnit_top B).ne_zero)
  refine ⟨zero, fun i l => ?_⟩
  obtain ⟨S, ne⟩ := (h.at_gal (chart (· == i) (0 : ℕ → k))).exists_minor
  have := congr(($((G.tower w k).weight_eq_zero _ (h.minor_mem le S) (mem S) ((value_minor _ _).trans_ne ne))).1)
  simp only [map_add, map_sum, map_sub, rowWt, Tower.weight_mk, Prod.fst_add, Prod.fst_sum, Prod.fst_sub, (h.at_gal _).sum_rows (lat i) ne, wt, zero, pa] at this
  replace := congr($this ⬝ᵥ w[i].aff.root.co)
  by_cases p : i < j
  · simp [p, l, slope, rootDeg, charDeg, sum_dotProduct, lineDeg, sub_mul] at this ⊢; linarith
  · simpa [p, l, slope, rootDeg, charDeg, depthAt, depth] using this
end IsBasis

theorem hodge_eq (le : j ≤ w.length) :
    (G.hodge w k j b).2 = 0 ∧ ∀ i (_ : i < w.length), 2 * (G.hodge w k j b).1 i = if i < j then G.lineDeg b w[i] else 0 :=
  (G.exists_basis w k j b).choose_spec.degree_eq le (G.plucker_mem_forms w k j b)

end ArthurParameters.Chevalley
