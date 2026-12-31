import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {G E ι ι' : Type} [Group G] [Ring E] [MulSemiringAction G E] {H N K : Subgroup G} {x : E}
def IsCosetRepresentativeSystem₂ (H N : Subgroup G) (r : ι → G) : Prop := (∀ i, r i ∈ H) ∧ ∀ h ∈ H, ∃! i, (r i)⁻¹ * h ∈ N
def trc (H N : Subgroup G) (x : E) : E := ∑ᶠ q : H ⧸ N.subgroupOf H, (q.out : G) • x
theorem quotient_subgroupOf_eq_iff_inv_mul_mem {a b : H} : (a : H ⧸ N.subgroupOf H) = b ↔ (a : G)⁻¹ * b ∈ N := QuotientGroup.eq
theorem isCosetRepresentativeSystem_out (H N : Subgroup G) : IsCosetRepresentativeSystem₂ H N fun q : H ⧸ N.subgroupOf H => (q.out : G) := ⟨fun q => q.out.2, fun h hh =>
  ⟨(⟨h, hh⟩ : H), (quotient_subgroupOf_eq_iff_inv_mul_mem.1 (QuotientGroup.out_eq' ((⟨h, hh⟩ : H) : H ⧸ N.subgroupOf H)) :), fun q hq => (QuotientGroup.out_eq' q).symm.trans (quotient_subgroupOf_eq_iff_inv_mul_mem.2 hq)⟩⟩
theorem trc_eq_sum_smul_of_representatives [Fintype ι] {r : ι → G} (h : IsCosetRepresentativeSystem₂ H N r) (hx : ∀ s ∈ H ⊓ N, s • x = x) : trc H N x = ∑ i, r i • x := by
  let f : ι → H ⧸ N.subgroupOf H := fun i => (⟨r i, h.1 i⟩ : H)
  have hf : Function.Bijective f := ⟨fun i j e => (h.2 _ (h.1 j)).unique (y₁ := i) (quotient_subgroupOf_eq_iff_inv_mul_mem.1 e :) (by simp), fun q => by
    obtain ⟨i, hi, -⟩ := h.2 _ q.out.2
    exact ⟨i, ((quotient_subgroupOf_eq_iff_inv_mul_mem (a := ⟨r i, h.1 i⟩)).2 hi).trans (QuotientGroup.out_eq' q)⟩⟩
  rw [trc, ← finsum_eq_sum_of_fintype]
  refine (finsum_eq_of_bijective f hf fun i => ?_).symm
  have m : (r i)⁻¹ * ((f i).out : G) ∈ N := (quotient_subgroupOf_eq_iff_inv_mul_mem (a := ⟨r i, h.1 i⟩)).1 (QuotientGroup.out_eq' (f i)).symm
  conv_lhs => rw [← hx _ ⟨H.mul_mem (H.inv_mem (h.1 i)) (f i).out.2, m⟩]
  rw [← mul_smul, mul_inv_cancel_left]
theorem IsCosetRepresentativeSystem₂.left {r : ι → G} (h : IsCosetRepresentativeSystem₂ H N r) {g : G} (hg : g ∈ H) : IsCosetRepresentativeSystem₂ H N fun i => g * r i :=
  ⟨fun i => mul_mem hg (h.1 i), fun s hs => by simpa [mul_assoc] using h.2 _ (mul_mem (inv_mem hg) hs)⟩
theorem IsCosetRepresentativeSystem₂.conj {r : ι → G} (h : IsCosetRepresentativeSystem₂ H N r) {g : G} (a : ∀ s, g * s * g⁻¹ ∈ H ↔ s ∈ H) (b : ∀ s, g * s * g⁻¹ ∈ N ↔ s ∈ N) : IsCosetRepresentativeSystem₂ H N fun i => g * r i * g⁻¹ :=
  ⟨fun i => (a _).2 (h.1 i), fun s hs => by
    refine (existsUnique_congr fun i => ?_).1 (h.2 (g⁻¹ * s * g) ((a _).1 (by simpa [mul_assoc])))
    rw [← b]; simp [mul_assoc]⟩
theorem IsCosetRepresentativeSystem₂.inv {r : ι → G} (h : IsCosetRepresentativeSystem₂ H N r) (b : ∀ g ∈ H, ∀ s, g * s * g⁻¹ ∈ N ↔ s ∈ N) : IsCosetRepresentativeSystem₂ H N fun i => (r i)⁻¹ :=
  ⟨fun i => inv_mem (h.1 i), fun s hs => by
    refine (existsUnique_congr fun i => ?_).1 (h.2 s⁻¹ (inv_mem hs))
    rw [← inv_mem_iff, ← b _ (h.1 i)]; simp [mul_assoc]⟩
theorem IsCosetRepresentativeSystem₂.mul {r : ι → G} {r' : ι' → G} (h : IsCosetRepresentativeSystem₂ H K r) (h' : IsCosetRepresentativeSystem₂ (H ⊓ K) N r') (le : H ⊓ N ≤ K) : IsCosetRepresentativeSystem₂ H N fun q : ι × ι' => r q.1 * r' q.2 :=
  ⟨fun q => mul_mem (h.1 _) (h'.1 _).1, fun s hs => by
    obtain ⟨i, hi, ui⟩ := h.2 s hs
    obtain ⟨j, hj, uj⟩ := h'.2 _ ⟨H.mul_mem (H.inv_mem (h.1 i)) hs, hi⟩
    refine ⟨(i, j), by simpa [mul_assoc] using hj, fun q hq => ?_⟩
    have : q.1 = i := ui _ (by simpa [mul_assoc] using mul_mem (h'.1 q.2).2 (le ⟨H.mul_mem (H.inv_mem (mul_mem (h.1 q.1) (h'.1 q.2).1)) hs, hq⟩))
    exact Prod.ext this (uj _ (by simpa [mul_assoc, this] using hq))⟩
theorem finite_quotient_subgroupOf_of_le {H' N' : Subgroup G} [Finite (H ⧸ N.subgroupOf H)] (a : H' ≤ H) (b : H' ⊓ N ≤ N') : Finite (H' ⧸ N'.subgroupOf H') :=
  Finite.of_injective (fun q => ((⟨q.out, a q.out.2⟩ : H) : H ⧸ N.subgroupOf H)) fun q q' e =>
    (QuotientGroup.out_eq' q).symm.trans ((quotient_subgroupOf_eq_iff_inv_mul_mem.2 (b ⟨(q.out⁻¹ * q'.out).2, (quotient_subgroupOf_eq_iff_inv_mul_mem.1 e :)⟩)).trans (QuotientGroup.out_eq' q'))
variable [Finite (H ⧸ N.subgroupOf H)]
omit [Finite (H ⧸ N.subgroupOf H)] in
theorem trc_induction {P : E → Prop} (z : P 0) (a : ∀ x y, P x → P y → P (x + y)) (h : ∀ s ∈ H, P (s • x)) : P (trc H N x) := finsum_induction P z a fun q => h _ q.out.2
theorem smul_trc_eq_of_mem (hx : ∀ s ∈ H ⊓ N, s • x = x) {g : G} (hg : g ∈ H) : g • trc H N x = trc H N x := by
  have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  conv_rhs => rw [trc_eq_sum_smul_of_representatives ((isCosetRepresentativeSystem_out H N).left hg) hx]
  simp only [trc_eq_sum_smul_of_representatives (isCosetRepresentativeSystem_out H N) hx, Finset.smul_sum, mul_smul]
theorem smul_trc_eq_of_conj_iff (hx : ∀ s ∈ H ⊓ N, s • x = x) {g : G} (a : ∀ s, g * s * g⁻¹ ∈ H ↔ s ∈ H) (b : ∀ s, g * s * g⁻¹ ∈ N ↔ s ∈ N) (hg : g • x = x) : g • trc H N x = trc H N x := by
  have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  conv_rhs => rw [trc_eq_sum_smul_of_representatives ((isCosetRepresentativeSystem_out H N).conj a b) hx]
  simp only [trc_eq_sum_smul_of_representatives (isCosetRepresentativeSystem_out H N) hx, Finset.smul_sum, mul_smul, inv_smul_eq_iff.2 hg.symm]
theorem trc_trc_inf_eq (hx : ∀ s ∈ H ⊓ N, s • x = x) (le : H ⊓ N ≤ K) : trc H K (trc (H ⊓ K) N x) = trc H N x := by
  have := finite_quotient_subgroupOf_of_le (N := N) (le_refl H) le
  have := finite_quotient_subgroupOf_of_le (H := H) (N := N) (H' := H ⊓ K) inf_le_left inf_le_right
  have := Fintype.ofFinite (H ⧸ K.subgroupOf H)
  have := Fintype.ofFinite (↥(H ⊓ K) ⧸ N.subgroupOf (H ⊓ K))
  have h2 : ∀ s ∈ H ⊓ K ⊓ N, s • x = x := fun s hs => hx s ⟨hs.1.1, hs.2⟩
  rw [trc_eq_sum_smul_of_representatives ((isCosetRepresentativeSystem_out H K).mul (isCosetRepresentativeSystem_out _ N) le) hx, trc_eq_sum_smul_of_representatives (isCosetRepresentativeSystem_out H K) fun s hs => smul_trc_eq_of_mem h2 hs, trc_eq_sum_smul_of_representatives (isCosetRepresentativeSystem_out _ N) h2, Fintype.sum_prod_type]
  simp only [Finset.smul_sum, mul_smul]
theorem trc_eq_relIndex_smul (hx : ∀ s ∈ H, s • x = x) : trc H N x = N.relIndex H • x := by
  have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  rw [trc, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun q _ => hx _ q.out.2, Finset.sum_const, Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card, Finset.card_univ]
theorem trc_mul_left_of_fixed {y : E} (hy : ∀ s ∈ H, s • y = y) : trc H N (y * x) = y * trc H N x := by
  have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  simp only [trc, finsum_eq_sum_of_fintype, Finset.mul_sum, smul_mul']
  exact Finset.sum_congr rfl fun q _ => by rw [hy _ q.out.2]
theorem exists_fixed_trc_eq_trc (hx : ∀ s ∈ H ⊓ N, s • x = x) (b : ∀ g ∈ H, ∀ s, g * s * g⁻¹ ∈ N ↔ s ∈ N) {J : Subgroup G} (le : J ≤ H) {P : E → Prop} (z : P 0) (a : ∀ x y, P x → P y → P (x + y))
    (h : ∀ s ∈ H, P (s • x)) : ∃ y, P y ∧ (∀ s ∈ H ⊓ N, s • y = y) ∧ trc J N y = trc H N x := by
  let K : Subgroup G := { carrier := {s | ∃ j ∈ J, j⁻¹ * s ∈ N}, one_mem' := ⟨1, one_mem _, by simp⟩
                          mul_mem' := fun ⟨j, hj, m⟩ ⟨j', hj', m'⟩ => ⟨j * j', mul_mem hj hj', by simpa [mul_assoc] using mul_mem ((b _ (le (inv_mem hj')) _).2 m) m'⟩
                          inv_mem' := fun ⟨j, hj, m⟩ => ⟨j⁻¹, inv_mem hj, by simpa [mul_assoc] using (b _ (le hj) _).2 (inv_mem m)⟩ }
  have lk : H ⊓ N ≤ K := fun s hs => ⟨1, one_mem _, by simpa using hs.2⟩
  have := finite_quotient_subgroupOf_of_le (N := N) (le_refl H) lk
  have := finite_quotient_subgroupOf_of_le (H := H) (N := N) le inf_le_right
  have := Fintype.ofFinite (H ⧸ K.subgroupOf H)
  have := Fintype.ofFinite (J ⧸ N.subgroupOf J)
  have r2 : IsCosetRepresentativeSystem₂ (H ⊓ K) N fun q : J ⧸ N.subgroupOf J => (q.out : G) := ⟨fun q => ⟨le q.out.2, _, q.out.2, by simp⟩, fun s ⟨_, j, hj, m⟩ =>
    (existsUnique_congr fun q => by rw [← mul_mem_cancel_right m]; simp [mul_assoc]).1 ((isCosetRepresentativeSystem_out J N).2 j hj)⟩
  have fy : ∀ s ∈ H ⊓ N, s • ∑ q : H ⧸ K.subgroupOf H, (q.out : G)⁻¹ • x = ∑ q : H ⧸ K.subgroupOf H, (q.out : G)⁻¹ • x := fun s hs => by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul]
    exact hx _ ⟨H.mul_mem (H.mul_mem q.out.2 hs.1) (H.inv_mem q.out.2), (b _ q.out.2 _).2 hs.2⟩
  refine ⟨_, Finset.sum_induction _ P a z fun q _ => h _ (inv_mem q.out.2), fy, ?_⟩
  rw [trc_eq_sum_smul_of_representatives (((isCosetRepresentativeSystem_out H K).mul r2 lk).inv b) hx, trc_eq_sum_smul_of_representatives ((isCosetRepresentativeSystem_out J N).inv fun g hg => b g (le hg)) fun s hs => fy s ⟨le hs.1, hs.2⟩, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.smul_sum, mul_inv_rev, mul_smul]
theorem eq_sum_mul_trc_of_dual_pair [Fintype ι] {a b : ι → E} (h : ∀ s ∈ H, (s ∈ N → ∑ i, b i * s • a i = 1) ∧ (s ∉ N → ∑ i, b i * s • a i = 0)) (hx : ∀ s ∈ H ⊓ N, s • x = x) : x = ∑ i, b i * trc H N (a i * x) := by
  have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  obtain ⟨q, hq, u⟩ := (isCosetRepresentativeSystem_out H N).2 1 (one_mem _)
  simp only [mul_one, inv_mem_iff] at hq u
  simp only [trc, finsum_eq_sum_of_fintype, Finset.mul_sum, smul_mul', ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_eq_single q (fun q' _ n => by rw [← Finset.sum_mul, (h _ q'.out.2).2 fun m => n (u _ m), zero_mul]) (by simp), ← Finset.sum_mul, (h _ q.out.2).1 hq, one_mul,
    hx _ ⟨q.out.2, hq⟩]
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} {S : Set X.Ω}
theorem st_fin (h : c.IsFiniteStableSet S) {J : Type} [Group J] (i : J →* X.Au) (hi : ∀ s, i s ∈ c.G) : Finite (J ⧸ (X.PointwiseFixingSubgroup S).comap i) := by
  have := h.1.to_subtype
  refine Finite.of_injective (fun q (x : S) => (⟨i q.out x, h.2 _ (hi _) _ x.2⟩ : S)) fun q q' e => (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_comap.2 (mem_Fx_iff_forall_apply_eq.2 fun x hx => ?_))).trans (QuotientGroup.out_eq' q'))
  have : i q.out x = i q'.out x := congrArg Subtype.val (congrFun e ⟨x, hx⟩)
  rw [map_mul, map_inv, AlgEquiv.mul_apply, ← this]; simp
theorem st_conj (h : c.IsFiniteStableSet S) {g : X.Au} (hg : g ∈ c.G) (s : X.Au) : g * s * g⁻¹ ∈ X.PointwiseFixingSubgroup S ↔ s ∈ X.PointwiseFixingSubgroup S := by
  have k : ∀ g ∈ c.G, ∀ s ∈ X.PointwiseFixingSubgroup S, g * s * g⁻¹ ∈ X.PointwiseFixingSubgroup S := fun g hg s hs => mem_Fx_iff_forall_apply_eq.2 fun x hx => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 hs _ (h.2 _ (inv_mem hg) x hx)]; simp
  exact ⟨fun m => by simpa [mul_assoc] using k _ (inv_mem hg) _ m, k g hg s⟩
theorem h_le_g : c.H ≤ c.G := Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 (.inl ⟨0, rfl⟩))
theorem hg_iff {s : X.Au} : s ∈ c.GeometricTowerGroup ↔ s ∈ c.H ∧ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := ⟨fun h => ⟨Fx_le_Fx_of_subset (Set.union_subset_union_right _ (Set.range_comp_subset_range _ _)) h, Fx_le_Fx_of_subset Set.subset_union_right h⟩,
  fun h => mem_Fx_iff_forall_apply_eq.2 fun x hx => hx.elim (fun m => mem_Fx_iff_forall_apply_eq.1 h.1 x (.inl m)) (mem_Fx_iff_forall_apply_eq.1 h.2 x)⟩
theorem mem_chart_subfield_of_fixed (ht : ∀ m, c.τ m ∈ c.UnramifiedElements) (hS : S ⊆ c.UnramifiedElements) {f : X.Ω} (h : ∀ s ∈ c.GeometricTowerGroup ⊓ X.PointwiseFixingSubgroup S, s f = f) : f ∈ c.UnramifiedElements := fun V hV s hs e =>
  h s ⟨mem_Fx_iff_forall_apply_eq.2 fun x hx => hx.elim (fun ⟨m, e'⟩ => e' ▸ ht m V hV s hs e) fun m => mem_Fx_iff_forall_apply_eq.1 hs x (.inr m), mem_Fx_iff_forall_apply_eq.2 fun _ hx => hS hx V hV s hs e⟩
end
end ProPGrothendieck.SenTheoryCharts
