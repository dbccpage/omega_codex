import Gln.GaussianModel.Cohomology.Complexes.Limit.Functoriality
import Gln.GaussianModel.Cohomology.Complexes.Limit.Family
import Gln.GaussianModel.Cohomology.Classes.Product.Ring
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Main
import Gln.GaussianModel.Cohomology.Field.Ultraproduct

noncomputable section
namespace GaussianCohomology
open Filter Topology Function RamanujanBound Variety GaussianFoundations GaussianFoundations.Laurent Cut.Limit

variable {k ι L : Type} [Field k] {R : ι → Type} [∀ i, OpField (R i)] [∀ i, Algebra k (R i)] [OpField L] [Algebra k L] {U : Ultrafilter ι}
  {π : (∀ i, R i) →ₐ[k] L} {X Y : Variety k} [X.Projective] [Y.Projective] {x x' : ∀ i, ClassSpace X (R i)} {y y' : ClassSpace X L} {h : X.G}

variable (U π) in
class IsFieldUltra : Prop extends IsUltra U π where
  copy (e : Site ↪ Site) (r : ∀ i, R i) : π (fun i => copyAlg k _ e (r i)) = copyAlg k L e (π r)

theorem IsFieldProd.isFieldUltra [Countable ι] (h : IsFieldProd U π.toRingHom) : IsFieldUltra U π where
  surjective := h.surjective
  tendsto := h.tendsto
  copy e r := by
    choose T _ c l using fun i => (OpField.lies (r i)).exists_countable
    obtain ⟨g, z⟩ := Site.exists_extend (Set.countable_iUnion c) e.injective.injOn
    replace l i := (l i).mono (Set.subset_iUnion T i)
    exact (congrArg π (funext fun i => copyAlong_eq (l i) z)).trans ((h.map_copy g r).trans (copyAlong_eq (h.lies l) z).symm)

instance [Countable ι] : IsFieldUltra U (FieldProd.lim k R U) := IsFieldProd.isFieldUltra (FieldProd.isFieldProd R U)
instance [Countable ι] : IsFieldUltra U (ultraMk k L U) := IsFieldProd.isFieldUltra (isFieldProd_ultraPower U)

namespace Cut.Limit
open ClassSpace

def Effective (h : X.G) (y : ClassSpace X L) (c : ℝ) : Prop := ∃ M : X.Rep L, M.RegularFrom h 0 ∧ M.size ≤ c ∧ M.cl = y

theorem Effective.add (p : X.Ample h) {c d : ℝ} : Effective h y c → Effective h y' d → Effective h (y + y') (c + d) := by
  rintro ⟨M, r, l, rfl⟩ ⟨N, s, m, rfl⟩
  exact ⟨_, fun n => (M.short_prod N).fine₂ (r n) (s n), ((M.short_prod N).size₂ (r.isSheaf p) (s.isSheaf p)).trans (add_le_add l m), cl_prod (r.isSheaf p) (s.isSheaf p)⟩

theorem exists_lim_effective (p : X.Ample h) : ∃ C ≥ (0 : ℝ), ∀ {ι L : Type} {R : ι → Type} [∀ i, OpField (R i)] [∀ i, Algebra k (R i)] [OpField L] [Algebra k L]
    (U : Ultrafilter ι) (π : (∀ i, R i) →ₐ[k] L) [IsUltra U π] {x : ∀ i, ClassSpace X (R i)} {c : ℝ}, (∀ i, Effective h (x i) c) → ∃ y, ClassSpace.Lim U π x y ∧ ‖y‖ ≤ C * c := by
  obtain ⟨b, far⟩ := (Rep.eventually_regularFrom p X.ample_pol (.inr X.ample_pol) 0 0).exists
  refine (exists_norm_cl_le X.ample_pol (b • X.pol)).imp fun C ⟨pos, le⟩ => ⟨pos, fun {ι L R _ _ _ _} U π _ x c e => ?_⟩
  choose M r l e using e
  have reg i := Reg.of_regularFrom ((far _ _ (r i)).cast (zero_add _))
  have s := reg_family reg fun n m => by
    obtain ⟨D, _, t⟩ := Rep.exists_total_le (n • X.pol)
    exact ⟨⌈D * c⌉₊, fun i => by grw [← Nat.le_ceil, ← l i, ← t _ _ ((r i).isSheaf p)]; exact (M i).dimH_le_total 0 _⟩
  have like i := (exists_proj (fun i => (M i).H 0) i).choose_spec.1.like.trans (M i).like_H.symm
  exact ⟨_, .of_sheaf s.isSheaf (fun i => (like i).cl.trans (e i)) rfl, (le _ _ (s.map π).regularFrom).trans
    (mul_le_mul_of_nonneg_left (le_of_tendsto' (Lim.tendsto_size U π s.isSheaf) fun i => (like i).size.trans_le (l i)) pos)⟩

variable (X) in
theorem exists_multiple : ∃ C ≥ (0 : ℝ), ∀ {R : Type} [OpField R] [Algebra k R] {E : X.Rep R}, E.Standard → ∀ a ≥ (0 : ℝ),
    Effective (X := (point k).prod X) ((point k).pol, X.pol) (a • (1 ⊠ E.cl)) (C * (a * E.size)) := by
  have p := (point k).ample_pol.prod X.ample_pol
  obtain ⟨n, C, _, le⟩ := (Rep.eventually_size_le p 0).exists
  obtain ⟨D, _, tot⟩ := Rep.exists_total_le (0 + n • X.pol)
  refine ⟨C * (point k).O.h 0 (0 + n • (point k).pol) * D, by positivity, fun {R _ _ E} r => ?_⟩
  have s := r.isSheaf X.ample_pol
  suffices ∀ a ∈ Set.Icc (0 : ℝ) 1, Effective (X := (point k).prod X) ((point k).pol, X.pol) (a • (1 ⊠ E.cl)) (C * (point k).O.h 0 (0 + n • (point k).pol) * D * (a * E.size)) by
    intro a l
    rw [← sub_add_cancel a ⌊a⌋₊]
    have m := this (a - ⌊a⌋₊) ⟨sub_nonneg.2 (Nat.floor_le l), by linarith [Nat.lt_floor_add_one a]⟩
    generalize a - ⌊a⌋₊ = b at m
    induction ⌊a⌋₊ with
    | zero => simpa only [Nat.cast_zero, add_zero] using m
    | succ j ih => simpa only [Nat.cast_succ, ← add_assoc, ← add_smul, ← mul_add, ← add_mul] using ih.add p (this 1 (by simp))
  intro a m
  obtain ⟨e, -, rfl⟩ := exists_idempotent R m.1 m.2
  have v : ((point k).O.times R (R ∙ e)).RegularFrom (point k).pol 0 := fun _ => Rep.fine_times _ .of_finite (good_point ..).higher
  have w := (Pairing.sites k R).regularFrom_box (point k).polarises_pol (point k).generated_pol X.polarises_pol X.generated_pol v r
  refine ⟨_, w, (le _ _ w).trans ?_, ?_⟩
  · erw [(Pairing.sites k R).dimH_box (point k).polarises_pol (point k).generated_pol X.polarises_pol X.generated_pol (v.add n) (r.add n)]
    grw [Rep.dimH_times _ .of_finite, realDim_span_singleton, E.dimH_le_total, tot _ _ s]; exact le_of_eq (by ring)
  · rw [← box_cl _ (v.isSheaf (point k).ample_pol) s, cl_times .of_finite, realDim_span_singleton, map_smul]; rfl

variable (X) in
theorem exists_difference : ∃ C ≥ (0 : ℝ), ∀ {R : Type} [OpField R] [Algebra k R] (x : ClassSpace X R), ∀ c > (0 : ℝ), ‖x‖ ≤ c → ∃ a b : ClassSpace ((point k).prod X) R,
    Effective (X := (point k).prod X) ((point k).pol, X.pol) a (C * c) ∧ Effective (X := (point k).prod X) ((point k).pol, X.pol) b (C * c) ∧
      ‖x - pull (X.toPoint.pair (.id X)) (a - b)‖ ≤ c / 2 := by
  obtain ⟨C, _, mul⟩ := exists_multiple X
  refine ⟨C * 2, by positivity, fun {R _ _} x c pos l => ?_⟩
  obtain ⟨f, s, near, le⟩ := exists_approx x (half_pos pos)
  have key (g : ℝ → ℝ) (h : ∀ a, 0 ≤ g a ∧ g a ≤ |a|) :
      Effective (X := (point k).prod X) ((point k).pol, X.pol) (∑ E ∈ f.support, g (f E) • (1 ⊠ E.cl)) (C * 2 * c) := by
    have := f.support.sum_induction (fun E => (g (f E) • (1 ⊠ E.cl), C * (g (f E) * E.size))) (fun p => Effective (X := (point k).prod X) ((point k).pol, X.pol) p.1 p.2)
      (fun _ _ => .add ((point k).ample_pol.prod X.ample_pol))
      (by simpa using mul (E := Rep.pi (Empty.elim : _ → X.Rep R)) (fun _ => Rep.fine_of_null (fun m => Subsingleton.elim 0 m ▸ zero_mem _) _) 0 le_rfl)
      fun E m => mul (s E m) _ (h _).1
    simp only [Prod.fst_sum, Prod.snd_sum, ← Finset.mul_sum] at this
    refine this.imp fun _ e => ⟨e.1, e.2.1.trans ?_, e.2.2⟩
    rw [mul_assoc]; gcongr
    exact ((Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_right (h _).2 E.size_nonneg).trans le.le).trans (by linarith)
  refine ⟨_, _, key (max · 0) (by simp [le_abs_self]), key (fun a => max (-a) 0) (by simp [neg_le_abs]), ?_⟩
  simpa only [← Finset.sum_sub_distrib, ← sub_smul, max_zero_sub_max_neg_zero_eq_self, map_sum, map_smul, ← cap_def, one_cap, map_sites_right, Finsupp.sum] using near.le

end Cut.Limit

namespace ClassSpace

theorem Lim.cross [IsFieldUltra U π] {x' : ∀ i, ClassSpace Y (R i)} {y'} (h : Lim U π x y) (h' : Lim U π x' y') : Lim U π (fun i => x i ⊠ x' i) (y ⊠ y') :=
  h.box h' (fun _ => .sites ..) (.sites ..) (IsFieldUltra.copy U _) (IsFieldUltra.copy U _)

protected theorem Lim.act [IsFieldUltra U π] [X.IsSmooth] {x' : ∀ i, ClassSpace Y (R i)} {y'} (h : Lim U π x y) (h' : Lim U π x' y') (f : Map Y X) [f.Linear] :
    Lim U π (fun i => act f (x i) (x' i)) (act f y y') := (h.cross h').pull (f.pair (.id Y))

protected theorem Lim.mul [IsFieldUltra U π] [X.IsSmooth] (h : Lim U π x y) (h' : Lim U π x' y') : Lim U π (fun i => x i * x' i) (y * y') := by
  simpa only [mul_def] using (h.cross h').pull ((Map.id X).pair (.id X))

variable (X) in
theorem exists_lim : ∃ C ≥ (0 : ℝ), ∀ {ι L : Type} {R : ι → Type} [∀ i, OpField (R i)] [∀ i, Algebra k (R i)] [OpField L] [Algebra k L] (U : Ultrafilter ι)
    (π : (∀ i, R i) →ₐ[k] L) [IsUltra U π] (x : ∀ i, ClassSpace X (R i)) (c : ℝ), (∀ i, ‖x i‖ ≤ c) → ∃ y, Lim U π x y ∧ ‖y‖ ≤ C * c := by
  obtain ⟨A, _, diff⟩ := exists_difference X
  obtain ⟨B, _, lim⟩ := exists_lim_effective ((point k).ample_pol.prod X.ample_pol)
  obtain ⟨C, _, le⟩ := exists_norm_pull_le (X.toPoint.pair (.id X))
  refine ⟨4 * (A * B * C), by positivity, fun {ι L R _ _ _ _} U π _ x c l => ?_⟩
  obtain rfl | pos := (have ⟨i⟩ := nonempty_of_neBot (U : Filter ι); (norm_nonneg _).trans (l i)).eq_or_lt
  · exact ⟨0, by simpa only [← fun i => norm_le_zero_iff.1 (l i)] using Lim.zero (U := U) (π := π) (X := X), by simp⟩
  have step (n : ℕ) (x : ∀ i, ClassSpace X (R i)) (l : ∀ i, ‖x i‖ ≤ c * 2⁻¹ ^ n) :
      ∃ z y, Lim U π z y ∧ ‖y‖ ≤ 2 * (A * B * C) * c * 2⁻¹ ^ n ∧ ∀ i, ‖x i - z i‖ ≤ c * 2⁻¹ ^ (n + 1) := by
    choose a b p q e using fun i => diff (x i) _ (by positivity) (l i)
    obtain ⟨u, p, m⟩ := lim U π p
    obtain ⟨v, q, m'⟩ := lim U π q
    exact ⟨_, _, (p.sub q).pull (X.toPoint.pair (.id X)), by grw [le, norm_sub_le, m, m']; exact le_of_eq (by ring), fun i => (e i).trans_eq (by ring)⟩
  choose! z y lim small rest using step
  let r (n : ℕ) : ∀ i, ClassSpace X (R i) := n.rec x fun n x i => x i - z n x i
  have b (n : ℕ) : ∀ i, ‖r n i‖ ≤ c * 2⁻¹ ^ n := n.rec (by simpa [r]) fun n => rest n _
  let s (n : ℕ) := ∑ m ∈ .range n, y m (r m)
  have d n : dist (s n) (s (n + 1)) ≤ 2 * (A * B * C) * c * 2⁻¹ ^ n := by rw [dist_eq_norm', Finset.sum_range_succ_sub_sum]; exact small n _ (b n)
  obtain ⟨w, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) d)
  have e n : ‖w - s n‖ ≤ 4 * (A * B * C) * c * 2⁻¹ ^ n := (dist_eq_norm' ..).symm.trans_le
    ((dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) d t n).trans_eq (by ring))
  refine ⟨w, .closed (max (4 * (A * B * C) * c) c) fun ε p => ?_, by simpa [s] using e 0⟩
  obtain ⟨n, m⟩ := exists_pow_lt_of_lt_one p (y := 2⁻¹) (by norm_num)
  refine ⟨fun i => x i - r n i, s n, ?_, by grw [e, m, ← le_max_left], .of_forall fun i => by grw [sub_sub_cancel, b, m, ← le_max_right]⟩
  convert Lim.sum (s := .range n) fun m _ => lim m _ (b m) with i
  exact (Finset.sum_range_sub' (r · i) n).symm.trans (Finset.sum_congr rfl fun _ _ => sub_sub_cancel ..)

end ClassSpace
end GaussianCohomology
