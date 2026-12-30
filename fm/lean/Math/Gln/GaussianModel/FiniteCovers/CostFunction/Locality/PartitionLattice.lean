import Gln.GaussianModel.FiniteCovers.CostFunction.CellwiseGates
import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.LatticeColength
import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.BoundedOrders

noncomputable section
namespace FiniteCoverTheory.Cost.Locality
open GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Rules GaussianFoundations.Motives Lin.Sub MeasureTheory Set Filter Plane.Band

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (B : P.Band) {ι κ : Type*} {f : Z → ι} {g : P.Gates}

def side (f : Z → ι) (i : ι) : Set Z := interior {z | f z ≠ i}

theorem isOpen_side (f : Z → ι) (i) : IsOpen (side f i) := isOpen_interior
theorem ne_of_mem_side {i z} (h : z ∈ side f i) : f z ≠ i := interior_subset (s := {z | f z ≠ i}) h
theorem disjoint_side (f : Z → ι) (i) : Disjoint (side f i) (cellOf f i) := disjoint_left.2 fun _ a b => ne_of_mem_side a (eq_of_mem_cellOf b)

theorem side_le {i j : ι} (n : i ≠ j) : B.cell (side f i) ≤ B.cell (cellOf f j) :=
  B.fibred.anti isOpen_interior isOpen_interior (interior_mono fun _ e k => n (k.symm.trans e))

theorem K_le_cell {U : Set Z} (o : IsOpen U) : B.K ≤ B.cell U := by simpa using B.fibred.anti o isOpen_univ (subset_univ U)

structure Tame (f : Z → ι) : Prop extends Stepwise f where
  isBundleCell (p : ι → Prop) : Bdl (B.cell (interior {z | p (f z)}))

def cellCrossingKernel (f : Z → ι) (i : ι) : L.Sheaf Unit := sheaf (B.cell (side f i)) ⊔ sheaf (B.cell (cellOf f i))

def lattice (s : Stepwise f) : L.Sheaf Unit := s.finite.toFinset.inf (cellCrossingKernel B f)

theorem rel_iff (s : Stepwise f) (e : g.1.FactorsThrough f) {x y} : (B.graph g).Rel x y ↔ ∀ z, y - (g.1 z).1.1 x ∈ B.cell (cellOf f (f z)) := by
  obtain ⟨τ, e⟩ := (Function.factorsThrough_iff _).1 e
  rw [rel_graph (s.isPartition _) (τ := τ) fun i _ z m _ => by rw [e, ← eq_of_mem_cellOf m]; rfl]
  simp [e]

theorem gate_apply_mem_cell_iff (g : P.Gates) (z U x) : (g.1 z).1.1 x ∈ B.cell U ↔ x ∈ B.cell U := by
  have k {τ : Aut L} (m : τ ∈ P.Gate) {x} (h : x ∈ B.cell U) : τ.1.1 x ∈ B.cell U := Plane.Gate.apply_mem m h
  exact ⟨fun h => by simpa [← Lin.Map.mul_apply] using k (inv_mem (g.2.2 z)) h, k (g.2.2 z)⟩

theorem mem_iff_of_rel (X : B.J) {x y} (r : (B.graph g).Rel x y) : x ∈ X.1 ↔ y ∈ (g • X).1 := by
  rw [val_smul, mem_relImage]
  refine ⟨fun m => ⟨x, m, r⟩, fun ⟨x', m, r'⟩ => ?_⟩
  have k := (rel_iff B g.2.1 .rfl).1 (r.sub r')
  simp only [sub_self, zero_sub, neg_mem_iff, gate_apply_mem_cell_iff] at k
  simpa using add_mem (X.ge ((B.fibred.splits (g.2.1.isPartition _)).inf_eq.le (x := x - x') (by simpa using k))) m

theorem sheaf_iff {R : L.Sub (Unit ⊕ Unit)} {X Y : L.Sub Unit} (r : Bdl R) (a : Bdl X) (b : Bdl Y) (h : ∀ x y, R.Rel x y → (x ∈ X ↔ y ∈ Y)) ⦃x y⦄
    (k : (sheaf R).Rel x y) : x ∈ sheaf X ↔ y ∈ sheaf Y := by
  have e : R ⊓ X.comap .fst = R ⊓ Y.comap .snd := rel_ext fun x y => by simpa using h x y
  have := congrArg (fun R => (sheaf R).Rel x y) e
  simpa [sheaf_inf r (Bdl.comap a), sheaf_inf r (Bdl.comap b), sheaf_comap, a, b, k] using this

namespace Tame
variable {B} (t : Tame B f)
include t

theorem comp (F : ι → κ) : Tame B fun z => F (f z) := ⟨t.1.comp F, fun p => t.isBundleCell (p <| F ·)⟩
theorem of_factors (e : g.1.FactorsThrough f) : Tame B g.1 := by obtain ⟨τ, e⟩ := (Function.factorsThrough_iff _).1 e; exact e ▸ t.comp τ
theorem bundle_cell (i) : Bdl (B.cell (cellOf f i)) := t.isBundleCell (· = i)
theorem bdl_cell_side (i) : Bdl (B.cell (side f i)) := t.isBundleCell (· ≠ i)

theorem sat_cellJunction_eq_top (i) : sat (cellCrossingKernel B f i) = ⊤ := by
  rw [cellCrossingKernel, Hom.map_sup, sat_sheaf (t.bundle_cell i), sat_sheaf (t.bdl_cell_side i)]
  exact B.fibred.apart isOpen_interior isOpen_interior (disjoint_side f i)

theorem sat_lattice : sat (lattice B t.1) = ⊤ := (finsetInf_le _ t.sat_cellJunction_eq_top).1

theorem mul_tail_eq_crossTail (i v a) : B.w * tail (cellCrossingKernel B f i) v a = P.c.crossTail ((cellOf f i).indicator B.ψ) ((side f i).indicator B.ψ) v a := by
  have n : 0 < B.w := Nat.cast_pos.1 (B.pos.trans B.lt)
  have p := (B.profile.onOpen (isOpen_cellOf f i)).profile; have q := (B.profile.onOpen (isOpen_side f i)).profile
  have l (U : Set Z) : U.indicator B.ψ ≤ B.ψ := indicator_le_self' fun z _ => B.profile.1 z
  have := P.mul_excessAt_eq_mass_sub_crossTail n q p ((mass_mono (p.sup q) B.profile.profile (sup_le (l _) (l _))).trans B.lt.le) v a
  rw [Graphs.excAt_eq (t.bdl_cell_side i) (t.bundle_cell i), Nat.card_unique, Nat.cast_one] at this
  rw [cellCrossingKernel]; linarith [P.mul_rk_K n p ((mass_mono p B.profile.profile (l _)).trans B.lt.le)]

theorem mul_locLen_eq_crossLen (i v) : B.w * locLen (cellCrossingKernel B f i) v = P.c.crossLen ((cellOf f i).indicator B.ψ) ((side f i).indicator B.ψ) v := by
  simp only [locLen_full (t.sat_cellJunction_eq_top i), ← integral_const_mul, t.mul_tail_eq_crossTail, Curve.crossLen]

theorem side_le_lattice (i) : sheaf (B.cell (side f i)) ≤ lattice B t.1 := Finset.le_inf fun j _ => by
  obtain rfl | n := eq_or_ne i j
  exacts [le_sup_left, le_sup_of_le_right (sheaf_mono (t.bundle_cell j) (side_le B n))]

theorem lattice_le {F : L.Sheaf Unit} (h : ∀ z, sheaf (B.cell (side f (f z))) ≤ F) : lattice B t.1 ≤ F := fun x m => by
  classical
  simp only [lattice, mem_finsetInf, cellCrossingKernel, Lin.Sub.mem_sup] at m
  choose! a ha b hb e using m
  rw [← sub_add_cancel x (∑ i ∈ t.1.finite.toFinset, a i)]
  refine add_mem (h 1 (sheaf_mono (t.bdl_cell_side _) (K_le_cell B (isOpen_side ..)) ?_)) (sum_mem fun i m => ?_)
  · rw [Plane.Band.K, ← (B.fibred.splits (t.1.isPartition _)).inf_eq, sheaf_finsetInf fun i _ => t.bundle_cell i, mem_finsetInf]
    intro j m
    rw [← Finset.add_sum_erase _ _ m, ← e j m, add_sub_add_left_eq_sub]
    exact sub_mem (hb j m) (sum_mem fun i k => sheaf_mono (t.bundle_cell j) (side_le B (Finset.ne_of_mem_erase k)) (ha i (Finset.mem_of_mem_erase k)))
  · obtain ⟨z, rfl⟩ := t.1.finite.mem_toFinset.1 m
    exact h z (ha _ m)

variable (e : g.1.FactorsThrough f)
include e

theorem bundle_graph : Bdl (B.graph g) := Bdl.finsetInf fun τ _ => Bdl.sup τ.2.1.1 (Bdl.prod Bdl.bot ((t.of_factors e).bundle_cell τ))

theorem bundle_smul₂ {X : B.J} (b : Bdl X.1) : Bdl (g • X).1 := val_smul g X ▸ Bdl.relImage (t.bundle_graph e) b

theorem sheaf_iff {X : B.J} (b : Bdl X.1) ⦃x y⦄ : (sheaf (B.graph g)).Rel x y → (x ∈ sheaf X.1 ↔ y ∈ sheaf (g • X).1) :=
  fun r => Locality.sheaf_iff (t.bundle_graph e) b (t.bundle_smul₂ e b) (fun _ _ => mem_iff_of_rel B X) r

theorem carries : Carries (sheaf (B.graph g)) (lattice B t.1) (lattice B t.1) := by
  have n (z) : Neutral (Aut.graph (g.1 z)) := (g.1 z).2.1
  have a (z) := Locality.sheaf_iff (n z).1 (t.bdl_cell_side (f z)) (t.bdl_cell_side (f z)) fun x y r => by rw [← Lin.Map.rel_graph.1 r, gate_apply_mem_cell_iff]
  have b (z) : sheaf (Aut.graph (g.1 z)) ⊓ (sheaf (B.cell (side f (f z)))).comap .fst ≤ sheaf (B.graph g) := by
    refine le_sheaf (t.bundle_graph e) (rel_le_iff.2 fun x y r => (rel_iff B t.1 e).2 fun z' => ?_)
    simp only [Hom.map_inf, Hom.map_comap, sat_sheaf (n z).1, sat_sheaf (t.bdl_cell_side _), rel_inf, Lin.Map.rel_graph, rel_comap_fst] at r
    obtain ⟨rfl, m⟩ := r
    by_cases k : f z = f z'
    · simp [e k]
    · exact sub_mem ((gate_apply_mem_cell_iff ..).2 (side_le B k m)) ((gate_apply_mem_cell_iff ..).2 (side_le B k m))
  simp only [rel_le_iff, rel_inf, rel_comap_fst] at b
  have l : lattice B t.1 ≤ (sheaf (B.graph g)).relPreimage (lattice B t.1) := t.lattice_le fun z x m => by
    obtain ⟨y, r⟩ := (mem_map_fst (R := sheaf (Aut.graph (g.1 z))) (x := x)).1 (by rw [← sheaf_map _ (n z)]; simp)
    exact mem_relPreimage.2 ⟨y, t.side_le_lattice _ ((a z r).1 m), b z x y ⟨r, m⟩⟩
  have r : lattice B t.1 ≤ (sheaf (B.graph g)).relImage (lattice B t.1) := t.lattice_le fun z y m => by
    have : (Aut.graph (g.1 z)).map .snd = ⊤ := (relImage_top _).symm.trans (Aut.smul_top (g.1 z))
    obtain ⟨x, r⟩ := (mem_map_snd (R := sheaf (Aut.graph (g.1 z))) (y := y)).1 (by rw [← sheaf_map _ (n z), this]; simp)
    exact mem_relImage.2 ⟨x, t.side_le_lattice _ ((a z r).2 m), b z x y ⟨r, (a z r).2 m⟩⟩
  have k := t.sheaf_iff e (X := ⊥) (by simpa [Plane.Band.cell] using t.isBundleCell fun _ => True)
  rw [Plane.Band.smul_bot] at k
  have low := (sheaf_mono (t.bdl_cell_side (f 1)) (K_le_cell B (isOpen_side ..))).trans (t.side_le_lattice _)
  refine ⟨fun x y h => ⟨fun m => ?_, fun m => ?_⟩, fun x m => (mem_relPreimage.1 (l m)).imp fun _ => And.right,
    fun x m => (mem_relImage.1 (r m)).imp fun _ => And.right⟩
  · obtain ⟨y', m, h'⟩ := mem_relPreimage.1 (l m)
    simpa using add_mem (low ((k (h.sub h')).1 (by simp))) m
  · obtain ⟨x', m, h'⟩ := mem_relImage.1 (r m)
    simpa using add_mem (low ((k (h.sub h')).2 (by simp))) m

end Tame
end FiniteCoverTheory.Cost.Locality
