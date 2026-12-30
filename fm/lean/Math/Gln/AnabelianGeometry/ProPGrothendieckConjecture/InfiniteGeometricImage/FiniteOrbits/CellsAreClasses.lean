import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.DoubleCells
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.SubfieldBasis

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology Function
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Pointwise
theorem norm_sum_le_of_long_prime_pow_orbits {p : ℕ} [hp : Fact p.Prime] {α : Type} [DecidableEq α] {F : α → α} (inj : Injective F) {f : α → ℚ_[p]} {j n : ℕ} (A : Finset α)
    (hA : ∀ z ∈ A, F z ∈ A ∧ f (F z) = f z ∧ ‖f z‖ ≤ 1 ∧ F^[p ^ j] z = z ∧ F^[p ^ n] z ≠ z) : ‖∑ z ∈ A, f z‖ ≤ (p : ℝ)⁻¹ ^ n := by
  induction A using Finset.strongInduction with
  | H A ih =>
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, h0⟩
  · simp
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).1 (IsPeriodicPt.minimalPeriod_dvd (hA a h0).2.2.2.1)
  have ni : n ≤ i := by
    by_contra c
    exact (hA a h0).2.2.2.2 ((isPeriodicPt_minimalPeriod F a).trans_dvd (hi ▸ pow_dvd_pow p (by omega)))
  have hm : 0 < p ^ i := pow_pos hp.out.pos _
  have it : ∀ k, F^[k] a ∈ A ∧ f (F^[k] a) = f a := fun k => k.rec ⟨h0, rfl⟩ fun k o => by
    rw [iterate_succ_apply']; exact ⟨(hA _ o.1).1, (hA _ o.1).2.1.trans o.2⟩
  set O := (Finset.range (p ^ i)).image fun k => F^[k] a with hO
  have sub : O ⊆ A := fun z m => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m; exact (it k).1
  have sO : ∑ z ∈ O, f z = (p : ℚ_[p]) ^ i * f a := by
    rw [hO, Finset.sum_image fun k a k' b e => iterate_injOn_Iio_minimalPeriod (by simpa [hi] using a) (by simpa [hi] using b) e, Finset.sum_congr rfl fun k _ => (it k).2]
    simp
  rw [← Finset.sum_sdiff sub, sO]
  refine (Padic.nonarchimedean _ _).trans (max_le (ih _ (Finset.sdiff_ssubset sub ⟨a, Finset.mem_image.2 ⟨0, by simpa using hm, rfl⟩⟩) fun z m => ?_) ?_)
  · obtain ⟨m1, m2⟩ := Finset.mem_sdiff.1 m
    refine ⟨Finset.mem_sdiff.2 ⟨(hA z m1).1, fun o => m2 ?_⟩, (hA z m1).2⟩
    obtain ⟨k, -, e⟩ := Finset.mem_image.1 o
    have e2 : F^[k + p ^ i] a = F^[k] a := by rw [iterate_add_apply, ← hi, iterate_minimalPeriod]
    refine Finset.mem_image.2 ⟨(k + (p ^ i - 1)) % p ^ i, Finset.mem_range.2 (Nat.mod_lt _ hm), inj ?_⟩
    show F (F^[(k + (p ^ i - 1)) % p ^ i] a) = F z
    have e3 : (k + (p ^ i - 1)).succ = k + p ^ i := by omega
    rw [← e, ← e2, ← e3, iterate_succ_apply', ← iterate_mod_minimalPeriod_eq (n := k + (p ^ i - 1)), hi]
  · rw [norm_mul, norm_pow, Padic.norm_p]
    exact (mul_le_of_le_one_right (by positivity) (hA a h0).2.2.1).trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_le)) ni)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {x y : Y.Q} {V : Subgroup Y.Q}
theorem dc_eq_of_mem_dc (cr : IsOpenCharacteristicSubgroup V) {g z : Y.Q} (m : z ∈ DoubleCosetsMeeting x y ((V : Set Y.Q) * {g})) : DoubleCosetsMeeting x y ((V : Set Y.Q) * {z}) = DoubleCosetsMeeting x y (V * {g}) := by
  have key : ∀ {g z : Y.Q}, z ∈ DoubleCosetsMeeting x y ((V : Set Y.Q) * {g}) → DoubleCosetsMeeting x y ((V : Set Y.Q) * {z}) ⊆ DoubleCosetsMeeting x y (V * {g}) := fun {g z} m => by
    refine (?_ : _ ⊆ DoubleCosetsMeeting x y (DoubleCosetsMeeting x y ((V : Set Y.Q) * {g}))).trans doubleCosetsMeeting_idem.subset
    refine Set.mul_subset_mul_right (Set.mul_subset_mul_left ?_)
    rintro _ ⟨w, a, _, rfl, rfl⟩
    exact sk_sat cr le_rfl w a _ m
  refine subset_antisymm (key m) (key ?_)
  obtain ⟨w, a, o⟩ := (sk_v cr).1 m
  obtain ⟨c, b, g', hg, d, e, o2⟩ := sk_m.1 o
  obtain rfl : g' = g := hg
  refine (sk_v cr).2 ⟨c⁻¹ * w⁻¹ * c, (C.normal_of_Cr cr).conj_mem' _ (inv_mem a) c, sk_m.2 ⟨c⁻¹, inv_mem b, z, rfl, d⁻¹, inv_mem e, ?_⟩⟩
  rw [show z = w⁻¹ * (c * g' * d) by rw [o2]; group]; group
theorem auxiliary_assertion_holds : CellsAreClassesStatement := fun p _ Y I u v x y μ _ sm _ sq me S n cS dS uS nf => by
  classical
  have cp := fun k => (sk_sq sq k).1.1
  have cc := fun z : Y.Q => (Subgroup.isClosed_topologicalClosure (Subgroup.zpowers z)).isCompact
  set K := (fun t : Y.Q × Y.Q × Y.Q => t.1 * t.2.1 * t.2.2 * ((u ^ p ^ n) t.2.1)⁻¹) '' ((Cyc x : Set Y.Q) ×ˢ S ×ˢ (Cyc y : Set Y.Q)) with hK
  have kc : IsClosed K := (((cc x).prod (cS.1.isCompact.prod (cc y))).image (by have := cp (p ^ n); fun_prop)).isClosed
  have k1 : (1 : Y.Q) ∉ K := by
    rintro ⟨⟨c, g, d⟩, ⟨a, b, e⟩, o⟩
    exact nf g b (sk_m.2 ⟨c, a, g, rfl, d, e, mul_inv_eq_one.1 o⟩)
  obtain ⟨W, hW, sW⟩ := compact_open_separated_mul_left cS.1.isCompact cS.2 subset_rfl
  obtain ⟨V, cr, le⟩ := C.exists_Cr_subset_of_isOpen Y (W := interior W ∩ Kᶜ) (isOpen_interior.inter kc.isOpen_compl) ⟨mem_interior_iff_mem_nhds.2 hW, k1⟩
  set ce : Y.Q → Set Y.Q := fun g => DoubleCosetsMeeting x y (V * {g}) with hce
  have sf : ∀ g, g ∈ ce g := fun g => sk_le ⟨1, one_mem _, g, rfl, one_mul _⟩
  have cl : ∀ g, IsClopen (ce g) := fun g => sk_cl (sk_co cr.1 g)
  have cs : ∀ g ∈ S, ce g ⊆ S := fun g m => by
    rw [← dS]
    exact Set.mul_subset_mul_right (Set.mul_subset_mul_left ((Set.mul_subset_mul (fun w a => interior_subset (le a).1) (Set.singleton_subset_iff.2 m)).trans sW))
  have im : ∀ (k : ℕ) g, ⇑(u ^ k) '' ce g = ce ((u ^ k) g) := fun k g => by
    rw [hce]; simp only []
    rw [sk_im (sk_sq sq k), image_rightCoset_eq (stabilizes_of_isOpen_of_mapsTo cr.1 fun g m => cr.2 _ (cp k) g m)]
  have uS' : ∀ g ∈ S, u g ∈ S := fun g m => by rw [← uS]; exact ⟨g, m, rfl⟩
  obtain ⟨t, ht⟩ := cS.1.isCompact.elim_finite_subcover ce (fun g => (cl g).2) fun g _ => Set.mem_iUnion.2 ⟨g, sf g⟩
  have fin : (ce '' S).Finite := (t.finite_toSet.image ce).subset (by
    rintro _ ⟨g, m, rfl⟩
    obtain ⟨h, a, b⟩ := Set.mem_iUnion₂.1 (ht m)
    exact ⟨h, a, (dc_eq_of_mem_dc cr b).symm⟩)
  have mA : ∀ c ∈ fin.toFinset, ∃ g ∈ S, ce g = c := fun c m => fin.mem_toFinset.1 m
  have eS : S = ⋃ i ∈ fin.toFinset.attach, i.1 := Set.ext fun z => ⟨fun m => Set.mem_iUnion₂.2 ⟨⟨ce z, fin.mem_toFinset.2 ⟨z, m, rfl⟩⟩, Finset.mem_attach _ _, sf z⟩, fun m => by
    obtain ⟨⟨c, m⟩, -, o⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨g, a, rfl⟩ := mA c m
    exact cs g a o⟩
  have sum : μ S = ∑ c ∈ fin.toFinset, μ c := by
    conv_lhs => rw [eS]
    rw [measure_biUnion_clopen_eq_sum me.1 _ (A := fun i => i.1) (fun i => by obtain ⟨g, -, e⟩ := mA _ i.2; exact e ▸ cl g) fun i _ i' _ ne => Set.disjoint_left.2 fun z r s => ne (Subtype.ext ?_), Finset.sum_attach _ μ]
    obtain ⟨g, -, e⟩ := mA _ i.2
    obtain ⟨g', -, e'⟩ := mA _ i'.2
    have r' : z ∈ ce g := by rw [e]; exact r
    have s' : z ∈ ce g' := by rw [e']; exact s
    rw [← e, ← e']
    exact (dc_eq_of_mem_dc cr r').symm.trans (dc_eq_of_mem_dc cr s')
  have ev : ∀ c ∈ fin.toFinset, ∀ᶠ i in atTop, ⇑(u ^ p ^ i) '' c = c := fun c m => by
    obtain ⟨g, a, rfl⟩ := mA c m
    filter_upwards [(VirtuallySolubleAction.tendsto_aut_pow_apply (C.proP_surfaceGroup Y) Y.sf sm g).eventually_mem ((cl g).2.mem_nhds (sf g))] with i o
    rw [im]; exact dc_eq_of_mem_dc cr o
  obtain ⟨j, hj⟩ := ((eventually_all_finset _).2 ev).exists
  have it : ∀ (k : ℕ) (c : Set Y.Q), (fun c : Set Y.Q => u '' c)^[k] c = ⇑(u ^ k) '' c := fun k c => by
    induction k with
    | zero => simp
    | succ k o => rw [iterate_succ_apply', o, Set.image_image, pow_succ']; rfl
  rw [sum]
  refine norm_sum_le_of_long_prime_pow_orbits (F := fun c => u '' c) (j := j) (Set.image_injective.2 u.injective) _ fun c m => ?_
  obtain ⟨g, a, rfl⟩ := mA c m
  refine ⟨fin.mem_toFinset.2 ⟨u g, uS' g a, by simpa using (im 1 g).symm⟩, (me.2.2 _ (cl g)).2.2.1 u v sq, (me.2.2 _ (cl g)).2.2.2 doubleCosetsMeeting_idem, by rw [it]; exact hj _ m, fun e => ?_⟩
  rw [it, im] at e
  obtain ⟨w, a', o⟩ := (sk_v cr).1 (e ▸ sf ((u ^ p ^ n) g) : (u ^ p ^ n) g ∈ ce g)
  obtain ⟨c, b, g', hg, d, e', o2⟩ := sk_m.1 o
  obtain rfl : g' = g := hg
  exact (le a').2 ⟨(c, g', d), ⟨b, a, e'⟩, by simp [o2]⟩
end ProPGrothendieck.SO.FiniteOrbits₃
