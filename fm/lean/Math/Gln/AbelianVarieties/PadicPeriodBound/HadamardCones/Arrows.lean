import Gln.AbelianVarieties.PadicPeriodBound.HadamardCones.FreeMeans

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace HadamardCones
open AbcFoundations HCone Hadamard HeightLimitLattices
universe u v w
variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]

variable {K K' A A' B B' : Set X} {x x' y y' z w c κ F : X} {σ τ ρ : X → X} {r : X → Y} {E : IsometryFamily X}

namespace Arr
theorem of_norm_sq_le_inner (i : Iso σ) (p : ip x y = 0) (f : σ y = y) (h : nrm x ^ 2 ≤ ip (x ⊞₂ y) (σ x)) : Arr σ x y := ⟨i, p, f, eq_of_sq (by
  rw [i.nrm_eq, i.box, f, coneInner_comm, nrm_box_sq]
  linarith [coneInner_box_superadditive (x ⊞₂ y) (σ x) y, inner_box_self₄ y x, coneInner_comm x y, coneInner_comm y (y ⊞₂ x), congrArg (ip · y) (box_comm x y)])⟩
theorem inner_eq_norm_sq (h : Arr σ x y) : ip (x ⊞₂ y) (σ x) = nrm x ^ 2 := by
  have := h.iso.cone_inner_map_map (x ⊞₂ y) x
  rwa [h.sum, coneInner_comm _ x, inner_box_self₄, h.perp, add_zero] at this
theorem eq (h : Arr σ x y) : σ x ⊞₂ y = x ⊞₂ y := by
  have := h.sum
  rwa [h.iso.box, h.fix] at this
theorem of_eq (i : Iso σ) (p : ip x y = 0) (f : σ y = y) (h : σ x ⊞₂ y = x ⊞₂ y) : Arr σ x y := ⟨i, p, f, by rw [i.box, f, h]⟩
theorem congr (h : Arr σ x y) (i : Iso τ) (e : τ x = σ x) (f : τ y = y) : Arr τ x y := of_eq i h.perp f (e ▸ h.eq)
theorem both (h : Arr σ x y) (k : Arr τ x y) (i : Iso ρ) (e : ∀ z, σ z = z → τ z = z → ρ z = z) : Arr ρ x y := ⟨i, h.perp, e _ h.fix k.fix, e _ h.sum k.sum⟩
theorem survive (h : Arr σ x y) (f : σ y' = y') (p : Perp {x} {y, y'} ∨ Perp {y'} {x, y}) : Arr σ x (y ⊞₂ y') := by
  have : x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' ∧ ip x (y ⊞₂ y') = 0 := by
    rcases p with p | p
    · exact ⟨p.assoc.1, p.assoc.2.1⟩
    · have q := (pair_comm x y ▸ p).assoc
      exact ⟨by rw [box_comm x, box_comm y, ← q.1, box_comm, box_comm y], by rw [coneInner_comm, box_comm, q.2.2.1, coneInner_comm, h.perp]⟩
  exact ⟨h.iso, this.2, by rw [h.iso.box, h.fix, f], by rw [this.1, h.iso.box, h.sum, f]⟩
theorem add (h : Arr σ x y) (k : Arr σ x' y') (p : Perp {x, x'} {y, y'}) : Arr σ (x ⊞₂ x') (y ⊞₂ y') := ⟨h.iso,
  p _ ((cone_convexHull _).box (sub_co _ (by simp)) (sub_co _ (by simp))) _ ((cone_convexHull _).box (sub_co _ (by simp)) (sub_co _ (by simp))),
  by rw [h.iso.box, h.fix, k.fix], by rw [← p.four.2, h.iso.box, h.sum, k.sum]⟩
theorem S1 (h : Arr σ x y) (k : Arr σ x' y) (o : ip x x' = 0) (a : 0 ≤ ip x' (σ x)) (b : 0 ≤ ip x (σ x')) (p : Perp {x, x'} {y}) :
    Arr σ (x ⊞₂ x') y := by
  have q := p.symm.assoc
  have q' := (pair_comm x x' ▸ p).symm.assoc
  refine of_norm_sq_le_inner h.iso ((coneInner_comm _ _).trans q.2.1) h.fix ?_
  have u := coneInner_box_superadditive (σ x) (x ⊞₂ y) x'
  have u' := coneInner_box_superadditive (σ x') (x' ⊞₂ y) x
  rw [coneInner_comm, h.inner_eq_norm_sq, box_comm x y, ← q.1, coneInner_comm, coneInner_comm (σ x)] at u
  rw [coneInner_comm, k.inner_eq_norm_sq, box_comm x' y, ← q'.1, box_comm x', coneInner_comm, coneInner_comm (σ x')] at u'
  rw [h.iso.box, nrm_box_sq, box_comm _ y]
  linarith [coneInner_box_superadditive (y ⊞₂ (x ⊞₂ x')) (σ x) (σ x')]
theorem arrow_mean_right_of_perp_orbit (h : ∀ z ∈ E.orb y, Arr σ x z) (p : Perp {x} (E.orb y)) : Arr σ x (E.av y) := have i := (h y IsometryFamily.Orb.refl).iso
  ⟨i, p _ (sub_co _ rfl) _ (E.average_mem_hull_orbit y), IsometryFamily.average_mem_of_closedConvex (K := {z | σ z = z}) (cc_eq i Iso.id) fun z a => (h z a).fix,
    (IsometryFamily.average_mem_of_closedConvex (p.cc (cc_eq i Iso.id)) fun z a => ⟨sub_co _ a, (h z a).sum⟩).2⟩
theorem arrow_mean_left_of_perp_orbit (h : ∀ z ∈ E.orb x, Arr σ z y) (p : Perp (E.orb x) {y}) : Arr σ (E.av x) y := by
  refine ⟨(h x IsometryFamily.Orb.refl).iso, p _ (E.average_mem_hull_orbit x) _ (sub_co _ rfl), (h x IsometryFamily.Orb.refl).fix, ?_⟩
  rw [box_comm]
  exact (IsometryFamily.average_mem_of_closedConvex (p.symm.cc (cc_eq (h x IsometryFamily.Orb.refl).iso Iso.id)) fun z a => ⟨sub_co _ a, by rw [box_comm]; exact (h z a).sum⟩).2
theorem move (h : Arr σ x y) (i : Iso τ) (k : ∀ z, σ (τ z) = τ (σ z)) : Arr σ (τ x) (τ y) :=
  ⟨h.iso, by rw [i.cone_inner_map_map, h.perp], by rw [k, h.fix], by rw [← i.box, k, h.sum]⟩
theorem average_right (h : Arr σ x y) (k : E.Comm σ) (f : x ∈ E.Fix) (p : Perp {x} (E.orb y)) : Arr σ x (E.av y) := arrow_mean_right_of_perp_orbit (IsometryFamily.orb_le (A := {z | Arr σ x z}) h fun τ a _ b => by simpa only [f τ a, mem_setOf_eq] using b.move (E.iso τ a) (k τ a)) p
theorem average_left (h : Arr σ x y) (k : E.Comm σ) (f : y ∈ E.Fix) (p : Perp (E.orb x) {y}) : Arr σ (E.av x) y := arrow_mean_left_of_perp_orbit (IsometryFamily.orb_le (A := {z | Arr σ z y}) h fun τ a _ b => by simpa only [f τ a, mem_setOf_eq] using b.move (E.iso τ a) (k τ a)) p
theorem drop (h : Arr σ x (y ⊞₂ w)) (k : E.Comm σ) (fr : E.Free w) (o : E.Pos w) (fx : x ∈ E.Fix) (fy : y ∈ E.Fix)
    (a : 0 ≤ ip w x) (b : 0 ≤ ip w y) : Arr σ x y := by
  have q := (fr.perp (B := {y, x}) (pair_subset fy fx) (by rintro _ (rfl | rfl); exacts [b, a])).assoc
  have s := k.fix h.iso h.sum
  rw [box_comm x, box_comm y, ← q.1, box_comm, fr.drop o (E.cone_fixedSet.box fy fx) q.2.1.ge, box_comm] at s
  exact ⟨h.iso, by rw [coneInner_comm, ← q.2.2.1, coneInner_comm, box_comm, h.perp], by simpa only [fr.drop o fy b] using k.fix h.iso h.fix, s⟩
theorem drop_all (h : Arr σ x w) (k : E.Comm σ) (fr : E.Free w) (o : E.Pos w) (fx : x ∈ E.Fix) : σ x = x := by
  have := k.fix h.iso h.sum
  rwa [fr.drop o fx (h.perp.ge.trans_eq (coneInner_comm _ _))] at this
theorem comp (h : Arr σ x y) (k : Arr τ y w) (sw : σ w = w) (tx : τ x = x) (i : Iso ρ) (e : ∀ z, σ z = z → τ z = z → ρ z = z)
    (m : E.Comm ρ) (fr : E.Free y) (o : E.Pos y) (fx : x ∈ E.Fix) (fw : w ∈ E.Fix) (p : ip x w = 0) : Arr ρ x w := by
  have P := fr.perp (B := {x, w}) (pair_subset fx fw) (by rintro _ (rfl | rfl); exacts [h.perp.ge.trans_eq (coneInner_comm _ _), k.perp.ge])
  have s := m.fix i (e (y ⊞₂ (x ⊞₂ w)) (by rw [P.assoc.1, h.iso.box, box_comm y, h.sum, sw])
    (by rw [box_comm x, (P.mono le_rfl (pair_comm w x).le).assoc.1, k.iso.box, k.sum, tx]))
  rw [box_comm, fr.drop o (E.cone_fixedSet.box fx fw) P.assoc.2.1.ge] at s
  exact ⟨i, p, e _ sw k.fix, s⟩
theorem red {σ' : Y → Y} (h : Arr σ x y) (s : Sh r) (i : Iso σ') (e : ∀ z, r (σ z) = σ' (r z)) (p : ip (r x) (r y) ≤ 0) :
    Arr σ' (r x) (r y) := ⟨i, p.antisymm (h.perp.ge.trans (s.inner_le_inner_map₂ x y)), by rw [← e, h.fix], by rw [← s.box (p.trans h.perp.ge), ← e, h.sum]⟩
theorem pull {σ' : Y → Y} (h : Arr σ' (r x) (r y)) (s : IsoOn K r) (k : IsClosedUnderAddSmul K) (i : Iso σ) (a : x ∈ K) (b : y ∈ K) (a' : σ x ∈ K)
    (f : σ y = y) (e : r (σ x) = σ' (r x)) : Arr σ x y := of_norm_sq_le_inner i (by rw [← s.cone_inner_map_map_of_mem k a b, h.perp]) f (by
  rw [← s.cone_inner_map_map_of_mem k (k.box a b) a', s.box a b, e, h.inner_eq_norm_sq, s.nrm_eq k a])
theorem O (h : Arr σ x' y) (e : x' ⊞₂ σ x' = x' ⊞₂ x) (p : Perp {x'} {x, y}) : nrm x' ^ 2 ≤ ip x y := by
  have a := coneInner_box_superadditive (x' ⊞₂ y) x' (σ x')
  rw [e, h.inner_eq_norm_sq, (p.mono (A' := {x', x'}) (B' := {y, x}) (by simp) (pair_comm _ _).le).four.1, coneInner_comm, inner_box_self₄, h.perp, coneInner_self] at a
  linarith [coneInner_comm x y]
end Arr
theorem O' (i : Iso σ) (f : σ (x ⊞₂ y) = x ⊞₂ y) (e : c ⊞₂ σ c = x' ⊞₂ y') (p : Perp {x, x', c} {y, y'}) :
    2 * ip x c ≤ ip x x' + ip y y' := by
  have a := coneInner_box_superadditive (x ⊞₂ y) c (σ c)
  have b := i.cone_inner_map_map (x ⊞₂ y) c
  have d := (p.symm.mono (A' := {y}) (B' := {x, c}) (by simp) (by simp [insert_subset_iff])).assoc.2.2.1
  rw [e, (p.mono (A' := {x, x'}) (by simp [insert_subset_iff]) le_rfl).four.1] at a
  rw [f] at b; rw [box_comm] at d; linarith
theorem inner_nonneg_of_fixed_box (i : Iso σ) (f : σ (y ⊞₂ y') = y ⊞₂ y') (p : Perp {y'} {y, c}) (a : 0 ≤ ip y (σ c)) (b : 0 ≤ ip y' (σ c)) :
    0 ≤ ip y c := by
  rw [← p.assoc.2.2.1, box_comm, ← i.cone_inner_map_map, f, coneInner_comm]
  linarith [coneInner_box_superadditive (σ c) y y', coneInner_comm y (σ c), coneInner_comm y' (σ c)]

end HadamardCones
