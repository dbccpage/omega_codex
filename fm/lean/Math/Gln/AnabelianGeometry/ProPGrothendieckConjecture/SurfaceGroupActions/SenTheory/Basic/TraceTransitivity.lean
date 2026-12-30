import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {G E : Type} [Group G] [Ring E] [MulSemiringAction G E]
def relativeGroupTrace (H N : Subgroup G) (x : E) : E := ∑ᶠ q : H ⧸ N.subgroupOf H, (q.out : G) • x
theorem traceOne_iff_fixed_and_trace_eq_one {H N : Subgroup G} {x : E} : T1 H N x ↔ (∀ s ∈ H ⊓ N, s • x = x) ∧ relativeGroupTrace H N x = 1 := Iff.rfl
def isCosetRepSystem (H N : Subgroup G) {ι : Type} (r : ι → G) : Prop := (∀ i, r i ∈ H) ∧ ∀ s ∈ H, ∃! i, (r i)⁻¹ * s ∈ N
variable {H N : Subgroup G} {x y : E}
theorem isCosetRepSystem_out (H N : Subgroup G) : isCosetRepSystem H N fun q : H ⧸ N.subgroupOf H => (q.out : G) := by
  refine ⟨fun q => q.out.2, fun s hs => ⟨(⟨s, hs⟩ : H), ?_, fun q hq => ?_⟩⟩
  · exact (QuotientGroup.eq (s := N.subgroupOf H) (b := ⟨s, hs⟩)).1 (QuotientGroup.out_eq' _)
  · rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.2 hq
theorem smul_eq_smul_of_inv_mul_mem (hx : ∀ s ∈ H ⊓ N, s • x = x) {a b : G} (ha : a ∈ H) (hb : b ∈ H) (h : a⁻¹ * b ∈ N) : a • x = b • x := by
  have := hx _ ⟨H.mul_mem (H.inv_mem ha) hb, h⟩
  rw [mul_smul, inv_smul_eq_iff] at this
  exact this.symm
theorem isCosetRepSystem_bijective {ι : Type} {r : ι → G} (hr : isCosetRepSystem H N r) : Function.Bijective fun i => ((⟨r i, hr.1 i⟩ : H) : H ⧸ N.subgroupOf H) := by
  refine ⟨fun i j h => ?_, fun q => ?_⟩
  · exact (hr.2 _ (hr.1 j)).unique ((QuotientGroup.eq (s := N.subgroupOf H)).1 h) (by simp)
  · obtain ⟨i, hi, -⟩ := hr.2 _ q.out.2
    exact ⟨i, by rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.2 hi⟩
theorem relativeGroupTrace_eq_finsum {ι : Type} {r : ι → G} (hr : isCosetRepSystem H N r) (hx : ∀ s ∈ H ⊓ N, s • x = x) : relativeGroupTrace H N x = ∑ᶠ i, r i • x :=
  (finsum_eq_of_bijective _ (isCosetRepSystem_bijective hr) fun i => smul_eq_smul_of_inv_mul_mem hx (hr.1 i) (Subtype.prop _)
    ((QuotientGroup.eq (s := N.subgroupOf H) (a := ⟨r i, hr.1 i⟩)).1 (QuotientGroup.out_eq' _).symm)).symm
theorem relativeGroupTrace_eq_sum {ι : Type} [Fintype ι] {r : ι → G} (hr : isCosetRepSystem H N r) (hx : ∀ s ∈ H ⊓ N, s • x = x) : relativeGroupTrace H N x = ∑ i, r i • x := by
  rw [relativeGroupTrace_eq_finsum hr hx, finsum_eq_sum_of_fintype]
theorem relativeGroupTrace_eq_finset_sum (Q : Finset G) (h1 : ∀ q ∈ Q, q ∈ H) (h2 : ∀ s ∈ H, ∃! q, q ∈ Q ∧ q⁻¹ * s ∈ N) (hx : ∀ s ∈ H ⊓ N, s • x = x) : relativeGroupTrace H N x = ∑ q ∈ Q, q • x := by
  rw [relativeGroupTrace_eq_sum (r := fun q : Q => q.1) ⟨fun q => h1 _ q.2, fun s hs => ?_⟩ hx, Finset.sum_coe_sort Q (· • x)]
  obtain ⟨q, hq, hu⟩ := h2 s hs
  exact ⟨⟨q, hq.1⟩, hq.2, fun q' h => Subtype.ext (hu _ ⟨q'.2, h⟩)⟩
theorem finiteIndex_of_isCosetRepSystem {ι : Type} [Finite ι] {r : ι → G} (hr : isCosetRepSystem H N r) : (N.subgroupOf H).FiniteIndex :=
  have := Finite.of_surjective _ (isCosetRepSystem_bijective hr).2
  Subgroup.finiteIndex_of_finite_quotient
theorem group_smul_finsum {ι : Type} (g : G) (f : ι → E) : g • ∑ᶠ i, f i = ∑ᶠ i, g • f i :=
  (DistribMulAction.toAddEquiv E g).map_finsum f
theorem isCosetRepSystem_comp {G' : Type} [Group G'] (i : G' →* G) {H' N' : Subgroup G'} (h1 : ∀ s ∈ H', i s ∈ H) (h2 : ∀ s ∈ H', i s ∈ N ↔ s ∈ N') (h3 : ∀ s ∈ H, ∃ j ∈ H', (i j)⁻¹ * s ∈ N)
    {ι : Type} {r : ι → G'} (hr : isCosetRepSystem H' N' r) : isCosetRepSystem H N (i ∘ r) := by
  refine ⟨fun k => h1 _ (hr.1 k), fun s hs => ?_⟩
  obtain ⟨j, hj, hs'⟩ := h3 s hs
  refine (existsUnique_congr fun k => ?_).1 (hr.2 j hj)
  rw [← h2 _ (mul_mem (inv_mem (hr.1 k)) hj), ← N.mul_mem_cancel_right hs']
  simp
theorem relativeGroupTrace_map {G' E' : Type} [Group G'] [Ring E'] [MulSemiringAction G' E'] (i : G' →* G) {H' N' : Subgroup G'} (h1 : ∀ s ∈ H', i s ∈ H) (h2 : ∀ s ∈ H', i s ∈ N ↔ s ∈ N')
    (h3 : ∀ s ∈ H, ∃ j ∈ H', (i j)⁻¹ * s ∈ N) (φ : E' →+ E) (hφ : Function.Injective φ) {z : E'} (e : ∀ s ∈ H', φ (s • z) = i s • φ z) (hx : ∀ s ∈ H ⊓ N, s • φ z = φ z) :
    relativeGroupTrace H N (φ z) = φ (relativeGroupTrace H' N' z) := by
  rw [relativeGroupTrace_eq_finsum (isCosetRepSystem_comp i h1 h2 h3 (isCosetRepSystem_out H' N')) hx, relativeGroupTrace, φ.map_finsum_of_injective hφ]
  exact finsum_congr fun q => (e _ q.out.2).symm
theorem relativeGroupTrace_map_comap {G' E' : Type} [Group G'] [Ring E'] [MulSemiringAction G' E'] (i : G' →* G) {H' N' : Subgroup G'} (h1 : ∀ s ∈ H', i s ∈ H) (h2 : ∀ s ∈ H', i s ∈ N ↔ s ∈ N')
    (h3 : ∀ s ∈ H, ∃ j ∈ H', (i j)⁻¹ * s ∈ N) (φ : E →+ E') (hφ : Function.Injective φ) (e : ∀ s ∈ H', φ (i s • x) = s • φ x) (hx : ∀ s ∈ H ⊓ N, s • x = x) :
    relativeGroupTrace H' N' (φ x) = φ (relativeGroupTrace H N x) := by
  rw [relativeGroupTrace_eq_finsum (isCosetRepSystem_comp i h1 h2 h3 (isCosetRepSystem_out H' N')) hx, relativeGroupTrace, φ.map_finsum_of_injective hφ]
  exact finsum_congr fun q => (e _ q.out.2).symm
theorem relativeGroupTrace_restrict {J K : Subgroup G} (h1 : J ≤ H) (h2 : ∀ s ∈ J, s ∈ N ↔ s ∈ K) (h3 : ∀ s ∈ H, ∃ j ∈ J, j⁻¹ * s ∈ N) (hx : ∀ s ∈ H ⊓ N, s • x = x) : relativeGroupTrace H N x = relativeGroupTrace J K x :=
  relativeGroupTrace_eq_finsum (isCosetRepSystem_comp (MonoidHom.id G) h1 h2 h3 (isCosetRepSystem_out J K)) hx
theorem relativeGroupTrace_congr {K : Subgroup G} (h : ∀ s ∈ H, s ∈ N ↔ s ∈ K) (x : E) : relativeGroupTrace H N x = relativeGroupTrace H K x := by
  have : N.subgroupOf H = K.subgroupOf H := Subgroup.ext fun s => h s s.2
  unfold relativeGroupTrace; rw [this]
theorem T1_congr {K : Subgroup G} (h : ∀ s ∈ H, s ∈ N ↔ s ∈ K) (hx : T1 H N x) : T1 H K x :=
  ⟨fun s hs => hx.1 s ⟨hs.1, (h s hs.1).2 hs.2⟩, (relativeGroupTrace_congr h x).symm.trans hx.2⟩
theorem traceOne_restrict {J : Subgroup G} (h1 : J ≤ H) (h3 : ∀ s ∈ H, ∃ j ∈ J, j⁻¹ * s ∈ N) (hx : T1 H N x) : T1 J N x :=
  ⟨fun s hs => hx.1 s ⟨h1 hs.1, hs.2⟩, (relativeGroupTrace_restrict h1 (fun _ _ => Iff.rfl) h3 hx.1).symm.trans hx.2⟩
theorem traceOne_extend {J : Subgroup G} (h1 : J ≤ H) (h3 : ∀ s ∈ H, ∃ j ∈ J, j⁻¹ * s ∈ N) (hx : ∀ s ∈ H ⊓ N, s • x = x) (h : T1 J N x) : T1 H N x :=
  ⟨hx, (relativeGroupTrace_restrict h1 (fun _ _ => Iff.rfl) h3 hx).trans h.2⟩
theorem relativeGroupTrace_conj (g : G) {H' N' : Subgroup G} (h1 : ∀ s, s ∈ H ↔ g * s * g⁻¹ ∈ H') (h2 : ∀ s ∈ H, g * s * g⁻¹ ∈ N' ↔ s ∈ N) (hx : ∀ s ∈ H ⊓ N, s • x = x) :
    (∀ s ∈ H' ⊓ N', s • g • x = g • x) ∧ relativeGroupTrace H' N' (g • x) = g • relativeGroupTrace H N x := by
  have h3 : ∀ s ∈ H', g⁻¹ * s * g ∈ H := fun s hs => (h1 _).2 (by simpa [mul_assoc] using hs)
  have h4 : ∀ s ∈ H' ⊓ N', s • g • x = g • x := fun s hs => by
    have := hx (g⁻¹ * s * g) ⟨h3 s hs.1, (h2 _ (h3 s hs.1)).1 (by simpa [mul_assoc] using hs.2)⟩
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  refine ⟨h4, relativeGroupTrace_map (MulAut.conj g).toMonoidHom (fun s hs => (h1 s).1 hs) h2 (fun s hs => ⟨_, h3 s hs, by simp [mul_assoc]⟩)
    (DistribMulAction.toAddEquiv E g).toAddMonoidHom (DistribMulAction.toAddEquiv E g).injective (fun s _ => by simp [mul_smul]) h4⟩
theorem T1_conj (g : G) {H' N' : Subgroup G} (h1 : ∀ s, s ∈ H ↔ g * s * g⁻¹ ∈ H') (h2 : ∀ s ∈ H, g * s * g⁻¹ ∈ N' ↔ s ∈ N) (hx : T1 H N x) : T1 H' N' (g • x) :=
  ⟨(relativeGroupTrace_conj g h1 h2 hx.1).1, (relativeGroupTrace_conj g h1 h2 hx.1).2.trans (by rw [(traceOne_iff_fixed_and_trace_eq_one.1 hx).2, smul_one])⟩
theorem smul_relativeGroupTrace (hx : ∀ s ∈ H ⊓ N, s • x = x) {t : G} (ht : t ∈ H) : t • relativeGroupTrace H N x = relativeGroupTrace H N x := by
  have hr : isCosetRepSystem H N fun q : H ⧸ N.subgroupOf H => t * (q.out : G) := ⟨fun q => mul_mem ht q.out.2, fun s hs => by
    simpa [mul_assoc] using (isCosetRepSystem_out H N).2 _ (mul_mem (inv_mem ht) hs)⟩
  conv_rhs => rw [relativeGroupTrace_eq_finsum hr hx]
  rw [relativeGroupTrace, group_smul_finsum]
  exact finsum_congr fun q => (mul_smul _ _ _).symm
theorem relativeGroupTrace_induction (P : E → Prop) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (h : ∀ s ∈ H, P (s • x)) : P (relativeGroupTrace H N x) :=
  finsum_induction P h0 ha fun q => h _ q.out.2
theorem finiteIndex_of_traceOne [Nontrivial E] (hx : T1 H N x) : (N.subgroupOf H).FiniteIndex := by
  by_contra h
  have hi : Infinite (H ⧸ N.subgroupOf H) := not_finite_iff_infinite.1 fun _ => h Subgroup.finiteIndex_of_finite_quotient
  have x0 : x ≠ 0 := by
    rintro rfl
    have := hx.2
    simp at this
  have := hx.2
  rw [finsum_of_infinite_support] at this
  · exact zero_ne_one this
  · refine Set.infinite_univ.mono fun q _ => ?_
    exact fun h => x0 ((smul_eq_zero_iff_eq _).1 h)
section
variable [(N.subgroupOf H).FiniteIndex]
omit [(N.subgroupOf H).FiniteIndex] in
theorem relativeGroupTrace_eq_sum_quotient (x : E) [Fintype (H ⧸ N.subgroupOf H)] : relativeGroupTrace H N x = ∑ q : H ⧸ N.subgroupOf H, (q.out : G) • x := finsum_eq_sum_of_fintype _
theorem relativeGroupTrace_add (x y : E) : relativeGroupTrace H N (x + y) = relativeGroupTrace H N x + relativeGroupTrace H N y := by
  have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  simp only [relativeGroupTrace_eq_sum_quotient, smul_add, Finset.sum_add_distrib]
theorem relativeGroupTrace_sub (x y : E) : relativeGroupTrace H N (x - y) = relativeGroupTrace H N x - relativeGroupTrace H N y := by
  have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  simp only [relativeGroupTrace_eq_sum_quotient, smul_sub, Finset.sum_sub_distrib]
theorem relativeGroupTrace_mul_left {a : E} (ha : ∀ s ∈ H, s • a = a) (x : E) : relativeGroupTrace H N (a * x) = a * relativeGroupTrace H N x := by
  have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  simp only [relativeGroupTrace_eq_sum_quotient, Finset.mul_sum, smul_mul']
  exact Finset.sum_congr rfl fun q _ => by rw [ha _ q.out.2]
theorem relativeGroupTrace_mul_right {a : E} (ha : ∀ s ∈ H, s • a = a) (x : E) : relativeGroupTrace H N (x * a) = relativeGroupTrace H N x * a := by
  have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  simp only [relativeGroupTrace_eq_sum_quotient, Finset.sum_mul, smul_mul']
  exact Finset.sum_congr rfl fun q _ => by rw [ha _ q.out.2]
theorem relativeGroupTrace_of_fixed {a : E} (ha : ∀ s ∈ H, s • a = a) : relativeGroupTrace H N a = N.relIndex H * a := by
  have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  rw [relativeGroupTrace_eq_sum_quotient, Finset.sum_congr rfl fun q _ => ha _ q.out.2, Finset.sum_const, nsmul_eq_mul, Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card, Finset.card_univ]
theorem relativeGroupTrace_trans {K : Subgroup G} (hK : H ⊓ N ≤ K) (hx : ∀ s ∈ H ⊓ N, s • x = x) : relativeGroupTrace H K (relativeGroupTrace (H ⊓ K) N x) = relativeGroupTrace H N x := by
  have r1 := isCosetRepSystem_out H K
  have r2 := isCosetRepSystem_out (H ⊓ K) N
  have hr : isCosetRepSystem H N fun q : (H ⧸ K.subgroupOf H) × ((H ⊓ K : Subgroup G) ⧸ N.subgroupOf (H ⊓ K)) => (q.1.out : G) * (q.2.out : G) := by
    refine ⟨fun q => mul_mem (r1.1 _) (r2.1 _).1, fun s hs => ?_⟩
    obtain ⟨a, ha, ua⟩ := r1.2 s hs
    obtain ⟨b, hb, ub⟩ := r2.2 _ ⟨H.mul_mem (H.inv_mem (r1.1 a)) hs, ha⟩
    refine ⟨(a, b), by simpa [mul_assoc] using hb, fun q hq => ?_⟩
    have e : q.1 = a := ua _ (by
      have := K.mul_mem (r2.1 q.2).2 (hK ⟨H.mul_mem (H.inv_mem (H.mul_mem (r1.1 q.1) (r2.1 q.2).1)) hs, hq⟩)
      simpa [mul_assoc] using this)
    exact Prod.ext e (ub _ (by subst e; simpa [mul_assoc] using hq))
  have := Finite.of_injective _ (isCosetRepSystem_bijective hr).1
  rw [relativeGroupTrace_eq_finsum hr hx, finsum_curry _ (Set.toFinite _), relativeGroupTrace]
  refine finsum_congr fun q => ?_
  rw [relativeGroupTrace, group_smul_finsum]
  exact finsum_congr fun q => (mul_smul _ _ _).symm
theorem traceOne_relativeGroupTrace {K : Subgroup G} (hK : H ⊓ N ≤ K) (hx : T1 H N x) : T1 H K (relativeGroupTrace (H ⊓ K) N x) :=
  ⟨fun _ hs => smul_relativeGroupTrace (H := H ⊓ K) (fun s h => hx.1 s ⟨h.1.1, h.2⟩) hs, (relativeGroupTrace_trans hK hx.1).trans hx.2⟩
end
end
end ProPGrothendieck.SenTheoryCharts
