import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Measures.CompatibleFixedPoint

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] [MeasureValuedCocycles.Pf O] {V : ℕ → Subgroup O}

theorem pt_cls (hV : IsOpenNormalChain p V) {μ : ℕ → O → ℤ_[p]} (hμ : IsChainMeasure₂ V μ) (φ : O → O)
    (hφ : ∀ j a b, a⁻¹ * b ∈ V j → (φ a)⁻¹ * φ b ∈ V j)
    (hN : ∀ j, ∃ N, ∀ a, a⁻¹ * φ^[p ^ N] a ∈ V j) (hi : ∀ i x, μ i (φ x) = μ i x) (i : ℕ) (x : O)
    (hx : ∀ w, x⁻¹ * w ∈ V i → ∀ n, n ≠ 0 → w⁻¹ * φ^[n] w ∉ ⨅ i, V i) : μ i x = 0 := by
  refine pt_zero _ fun n => ?_
  obtain ⟨N, hN1⟩ := hN i
  have hA : Antitone V := hV.2.2.1.antitone
  have hpos : ∀ k, p ^ k ≠ 0 := fun k => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨j, hj, hj1⟩ : ∃ j ≥ i, ∀ w, x⁻¹ * w ∈ V i → w⁻¹ * φ^[p ^ N * p ^ n] w ∉ V j := by
    by_contra hc
    push Not at hc
    obtain ⟨w, h1, h2⟩ := pt_cpt hA (fun i => (hV.2.2.2.1 i).2) (φ^[p ^ N * p ^ n])
      (fun j => pt_cg _ _ (hφ j) _) i x hc
    exact hx w h1 _ (mul_ne_zero (hpos _) (hpos _)) h2
  obtain ⟨N', hN2⟩ := hN j
  rw [(hμ i x).2 j hj]
  have hm : ∀ a : V i, x⁻¹ * φ^[p ^ N] (x * a) ∈ V i := by
    intro a
    have h1 := (V i).mul_mem a.2 (hN1 (x * a))
    have h2 : (a : O) * ((x * a)⁻¹ * φ^[p ^ N] (x * a)) = x⁻¹ * φ^[p ^ N] (x * a) := by group
    rwa [h2] at h1
  let θ : V i → V i := fun a => ⟨x⁻¹ * φ^[p ^ N] (x * a), hm a⟩
  have hθ : ∀ k (a : V i), x * (θ^[k] a : V i) = (φ^[p ^ N])^[k] (x * a) := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih]
      show x * (x⁻¹ * _) = _
      rw [mul_inv_cancel_left]
  have hco : ∀ k (a : V i), ((a⁻¹ * θ^[k] a : V i) : O) = (x * a)⁻¹ * (φ^[p ^ N])^[k] (x * a) := by
    intro k a
    rw [← hθ, Subgroup.coe_mul, Subgroup.coe_inv]; group
  have hit : ∀ k u, μ j (φ^[k] u) = μ j u := by
    intro k u
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', hi, ih]
  obtain ⟨e, he⟩ := hV.1 (V j) (hV.2.2.2.1 j).2 (hV.2.2.2.1 j).1
  have hfi : (V j).FiniteIndex := ⟨by rw [he]; exact hpos e⟩
  refine pt_quo ((V j).subgroupOf (V i)) θ (fun a => μ j (x * a)) N' n ?_ ?_ ?_ ?_ ?_
  · intro a b h
    rw [Subgroup.mem_subgroupOf] at h ⊢
    have h1 := pt_cg _ _ (hφ j) (p ^ N) (x * a) (x * b) (by
      have h2 : (x * (a : O))⁻¹ * (x * b) = ((a⁻¹ * b : V i) : O) := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]; group
      rwa [h2])
    have h3 : (((θ a)⁻¹ * θ b : V i) : O) = (φ^[p ^ N] (x * a))⁻¹ * φ^[p ^ N] (x * b) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      show (x⁻¹ * _)⁻¹ * (x⁻¹ * _) = _
      group
    rwa [h3]
  · intro a b hb
    show μ j (x * ((a : O) * b)) = _
    rw [← mul_assoc]
    exact (hμ j _).1 _ (Subgroup.mem_subgroupOf.1 hb)
  · intro a
    show μ j (x * (x⁻¹ * _)) = _
    rw [mul_inv_cancel_left, hit]
  · intro a
    rw [Subgroup.mem_subgroupOf, hco, ← iterate_mul, mul_comm, iterate_mul]
    exact inv_mul_iterate_mem _ _ (pt_cg _ _ (hφ j) _) _ (hN2 _) _
  · intro a
    rw [Subgroup.mem_subgroupOf, hco, ← iterate_mul]
    exact hj1 _ (by rw [inv_mul_cancel_left]; exact a.2)

def pt_F (s : MulAut O) (y z : O) : O → O := fun x => y * s x * z

omit [TopologicalSpace O] [MeasureValuedCocycles.Pf O] in
theorem exists_iterate_eq_mul_pow_apply_mul (s : MulAut O) (y z : O) (n : ℕ) :
    ∃ Y Z, ∀ x, (pt_F s y z)^[n] x = Y * (s ^ n) x * Z := by
  induction n with
  | zero => exact ⟨1, 1, fun x => by simp⟩
  | succ n ih =>
    obtain ⟨Y, Z, h⟩ := ih
    refine ⟨y * s Y, s Z * z, fun x => ?_⟩
    rw [iterate_succ_apply', h, pow_succ', MulAut.mul_apply]
    simp only [pt_F, map_mul, mul_assoc]

omit [TopologicalSpace O] [MeasureValuedCocycles.Pf O] in
theorem twistedTranslate_inv_mul_mem (hn : ∀ i, (V i).Normal) (s : MulAut O) (hs : ∀ i x, s x ∈ V i ↔ x ∈ V i) (y z : O)
    (j : ℕ) (a b : O) (h : a⁻¹ * b ∈ V j) : (pt_F s y z a)⁻¹ * pt_F s y z b ∈ V j := by
  have h1 := (hn j).conj_mem' _ ((hs j _).2 h) z
  have h2 : z⁻¹ * s (a⁻¹ * b) * z = (pt_F s y z a)⁻¹ * pt_F s y z b := by
    rw [map_mul, map_inv]; simp only [pt_F]; group
  rwa [h2] at h1

omit [Fact (Nat.Prime p)] [MeasureValuedCocycles.Pf O] in
theorem pt_ord (hV : IsOpenNormalChain p V) (s : MulAut O) (hs : NoFixedPointOfPowerLift (p := p) V s) (y z : O) (j : ℕ) :
    ∃ N, ∀ a, a⁻¹ * (pt_F s y z)^[p ^ N] a ∈ V j := by
  obtain ⟨a, ha⟩ := (hs.1 j).2
  obtain ⟨Y, Z, hYZ⟩ := exists_iterate_eq_mul_pow_apply_mul s y z (p ^ a)
  obtain ⟨b, hb⟩ := hV.1 (V j) (hV.2.2.2.1 j).2 (hV.2.2.2.1 j).1
  have hnj := (hV.2.2.2.1 j).1
  refine ⟨a + b, fun x => ?_⟩
  rw [pow_add, iterate_mul]
  have h1 : ∀ m, ((((pt_F s y z)^[p ^ a])^[m] x : O) : O ⧸ V j)
      = (Y : O ⧸ V j) ^ m * x * (Z : O ⧸ V j) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iterate_succ_apply', hYZ, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        ← QuotientGroup.eq.2 (ha _), ih, pow_succ', pow_succ]
      group
  have h2 : ∀ u : O, (u : O ⧸ V j) ^ p ^ b = 1 := fun u => by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← hb]; exact Subgroup.pow_index_mem _ _
  have h3 := h1 (p ^ b)
  rw [h2, h2, one_mul, mul_one] at h3
  exact QuotientGroup.eq.1 h3.symm

omit [Fact (Nat.Prime p)] [MeasureValuedCocycles.Pf O] in
theorem pt_uni (hV : IsOpenNormalChain p V) (s : MulAut O) (hs : NoFixedPointOfPowerLift (p := p) V s) (y z w w' : O) (n n' : ℕ)
    (hn : n ≠ 0) (hn' : n' ≠ 0) (hw : w⁻¹ * (pt_F s y z)^[n] w ∈ ⨅ i, V i)
    (hw' : w'⁻¹ * (pt_F s y z)^[n'] w' ∈ ⨅ i, V i) : w⁻¹ * w' ∈ ⨅ i, V i := by
  have hc : ∀ a b, a⁻¹ * b ∈ ⨅ i, V i → (pt_F s y z a)⁻¹ * pt_F s y z b ∈ ⨅ i, V i :=
    fun a b h => Subgroup.mem_iInf.2 fun j => twistedTranslate_inv_mul_mem (fun i => (hV.2.2.2.1 i).1) s
      (fun i x => (hs.1 i).1 x) y z j a b (Subgroup.mem_iInf.1 h j)
  have h1 : w⁻¹ * (pt_F s y z)^[n * n'] w ∈ ⨅ i, V i := by
    rw [iterate_mul]; exact inv_mul_iterate_mem _ _ (pt_cg _ _ hc n) w hw n'
  have h2 : w'⁻¹ * (pt_F s y z)^[n * n'] w' ∈ ⨅ i, V i := by
    rw [mul_comm, iterate_mul]; exact inv_mul_iterate_mem _ _ (pt_cg _ _ hc n') w' hw' n
  obtain ⟨Y, Z, hYZ⟩ := exists_iterate_eq_mul_pow_apply_mul s y z (n * n')
  have hnH : (⨅ i, V i).Normal := Subgroup.normal_iInf_normal fun i => (hV.2.2.2.1 i).1
  refine hs.2 (n * n') (w⁻¹ * w') Z (mul_ne_zero hn hn') ?_
  have e : ∀ u, (s ^ (n * n')) u = Y⁻¹ * (pt_F s y z)^[n * n'] u * Z⁻¹ := fun u => by
    rw [hYZ]; group
  have q1 := QuotientGroup.eq.2 h1
  have q2 := QuotientGroup.eq.2 h2
  rw [map_mul, map_inv, e, e, ← QuotientGroup.eq_one_iff]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← q1, ← q2]
  group

theorem pt_of : TwistedFixedMeasuresPointMass := by
  intro p _ O _ _ _ V s hV μ y z hs hμ hi
  have hc := twistedTranslate_inv_mul_mem (fun i => (hV.2.2.2.1 i).1) s (fun i x => (hs.1 i).1 x) y z
  have hcl := pt_cls hV hμ (pt_F s y z) hc (pt_ord hV s hs y z) hi
  by_cases hper : ∃ w n, n ≠ 0 ∧ w⁻¹ * (pt_F s y z)^[n] w ∈ ⨅ i, V i
  · obtain ⟨w, n, hn, hw⟩ := hper
    right
    have h1 : (pt_F s y z w)⁻¹ * (pt_F s y z)^[n] (pt_F s y z w) ∈ ⨅ i, V i := by
      rw [← iterate_succ_apply, iterate_succ_apply']
      exact Subgroup.mem_iInf.2 fun j => hc j _ _ (Subgroup.mem_iInf.1 hw j)
    have h0 : ∀ i x, w⁻¹ * x ∉ V i → μ i x = 0 := by
      intro i x hx
      refine hcl i x fun w' hw' n' hn' hp => hx ?_
      have h2 := Subgroup.mem_iInf.1 (pt_uni hV s hs y z w w' n n' hn hn' hw hp) i
      have h3 := (V i).mul_mem h2 ((V i).inv_mem hw')
      have h4 : w⁻¹ * w' * (x⁻¹ * w')⁻¹ = w⁻¹ * x := by group
      rwa [h4] at h3
    refine ⟨w, pt_uni hV s hs y z w _ n n hn hn hw h1, fun i x => ?_⟩
    split_ifs with hx
    · have h5 : μ i x = μ i w := by
        have h6 := (hμ i w).1 _ hx
        rwa [mul_inv_cancel_left] at h6
      have hw0 : w ∈ V 0 := by rw [hV.2.1]; trivial
      rw [h5, (hμ 0 1).2 i (Nat.zero_le i),
        finsum_eq_single _ ((⟨w, hw0⟩ : V 0) : V 0 ⧸ (V i).subgroupOf (V 0))]
      · obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul ((V i).subgroupOf (V 0)) ⟨w, hw0⟩
        rw [hb, one_mul]
        exact ((hμ i w).1 _ (Subgroup.mem_subgroupOf.1 b.2)).symm
      · intro v hv
        rw [one_mul]
        refine h0 i _ fun h => hv ?_
        rw [← QuotientGroup.out_eq' v]
        exact (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 h)).symm
    · exact h0 i x hx
  · left
    push Not at hper
    funext i x
    exact hcl i x fun w _ n hn => hper w n hn
end ProPGrothendieck.SO.A.B
