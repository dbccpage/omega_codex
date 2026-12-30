import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.SubgroupFamily

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a b : ℕ} {D : GraphActionData G a b} {U O : Subgroup G} {ρ : Fin a → ℕ} {y : ∀ i : Fin a, Fin (ρ i) → G} {J : Finset (Fin b)}
omit [IsTopologicalGroup G] [CompactSpace G] in
theorem eq_zero_of_edge_differences_eq_zero (hc : D.Con p) [U.Normal] [hOn : O.Normal] (hO : ∀ W : Subgroup G, Fam p W → O ≤ W)
    (hy : ∀ (i : Fin a) (H W : Subgroup G), Fam p W → W ≤ H → (∀ k : Fin (ρ i), y i k ∈ H) → D.St i ≤ H)
    (hJ : ∀ j ∈ J, ∀ t ∈ D.R j, D.FixesEnds j t) (hJ' : ∀ j ∉ J, ∃ t ∈ O, D.SwapsEnds j t) (i0 : Fin a)
    (φ : Fin a → G → ZMod p) (l : G → ZMod p) (hφ : ∀ (i : Fin a) (g : G), ∀ u ∈ U, φ i (u * g) = φ i g + l u)
    {W : Subgroup G} (hW : Fam p W) (hWU : W ≤ U) (hl : ∀ w ∈ W, l w = 0)
    (h1 : ∀ (i : Fin a) (k : Fin (ρ i)) (q : G ⧸ U), φ i (q.out * y i k) - φ i q.out = 0)
    (h2 : ∀ j ∈ J, ∀ q : G ⧸ (U ⊔ D.R j), φ (D.i2 j) (q.out * D.n2 j) - φ (D.i1 j) (q.out * D.n1 j) = 0)
    (h3 : φ i0 1 = 0) (i : Fin a) (g : G) : φ i g = 0 := by
  have := hW.1
  have k1 : ∀ (i : Fin a) (g : G), ∀ u ∈ W, φ i (u * g) = φ i g := fun i g u hu => by
    rw [hφ i g u (hWU hu), hl u hu, add_zero]
  have k2 : ∀ i : Fin a, D.St i ≤ rightInvarianceSubgroup (φ i) := fun i => hy i _ W hW (rightInvarianceSubgroup_le (k1 i)) fun k g =>
    sub_eq_zero.1 (rightInvarianceSubgroup_out (f := fun g => φ i (g * y i k) - φ i g) (rightInvarianceSubgroup_le fun g u hu => by
      simp only [mul_assoc, hφ _ _ u hu]; ring) (h1 i k) g)
  rw [← h3]
  refine hc W φ hW.2.1 (fun i g s hs => k2 i hs g) k1 (fun j g => ?_) _ _ _ _
  by_cases hj : j ∈ J
  · refine sub_eq_zero.1 (rightInvarianceSubgroup_out (f := fun g => φ (D.i2 j) (g * D.n2 j) - φ (D.i1 j) (g * D.n1 j))
      (sup_le (rightInvarianceSubgroup_le fun g u hu => by simp only [mul_assoc, hφ _ _ u hu]; ring) fun t ht g => ?_) (h2 j hj) g)
    have e1 := k2 _ (hJ j hj t ht).1 (g * D.n1 j)
    have e2 := k2 _ (hJ j hj t ht).2 (g * D.n2 j)
    simp only [mul_assoc, mul_inv_cancel_left] at e1 e2 ⊢
    rw [e1, e2]
  · obtain ⟨t, ht, e0, -, e1⟩ := hJ' j hj
    have e2 := k2 _ e1 (g * D.n2 j)
    have e3 := k1 (D.i1 j) (g * D.n1 j) _ (hO W hW (hOn.conj_mem t ht g))
    simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] at e2 e3
    rw [← e0, ← e2, e3]
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem mul_quotient_out_inv_mem [hU : U.Normal] (g : G) : g * ((g : G ⧸ U).out)⁻¹ ∈ U := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U g
  rw [hu, mul_inv_rev, ← mul_assoc]; exact hU.conj_mem _ (U.inv_mem u.2) g
def equivariantCosetFunction (χ : U →* Multiplicative (ZMod p)) (μ : G ⧸ U → ZMod p) (g : G) : ZMod p :=
  μ g + characterExtendZero χ (g * ((g : G ⧸ U).out)⁻¹)
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem equivariantCosetFunction_mul [hU : U.Normal] (χ : U →* Multiplicative (ZMod p)) (μ : G ⧸ U → ZMod p) (g : G) {u : G} (hu : u ∈ U) :
    equivariantCosetFunction χ μ (u * g) = equivariantCosetFunction χ μ g + characterExtendZero χ u := by
  have : ((u * g : G) : G ⧸ U) = g := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hu, one_mul]
  rw [equivariantCosetFunction, equivariantCosetFunction, this, mul_assoc, characterExtendZero_map_mul χ hu (mul_quotient_out_inv_mem g)]; ring
theorem character_rank_upper_bound (hc : D.Con p) (hU : Fam p U) [O.Normal] (hO : ∀ W : Subgroup G, Fam p W → O ≤ W)
    (hy : ∀ (i : Fin a) (H W : Subgroup G), Fam p W → W ≤ H → (∀ k : Fin (ρ i), y i k ∈ H) → D.St i ≤ H)
    (hJ : ∀ j ∈ J, ∀ t ∈ D.R j, D.FixesEnds j t) (hJ' : ∀ j ∉ J, ∃ t ∈ O, D.SwapsEnds j t) (i0 : Fin a) {d : ℕ}
    (hd : Nat.card {χ : U →* Multiplicative (ZMod p) // IsLocallyConstant χ} = p ^ d) :
    d + U.index * a ≤ U.index * ∑ i : Fin a, ρ i + ∑ j ∈ J, (U ⊔ D.R j).index + 1 := by
  have := hU.1
  have := U.quotient_finite_of_isOpen hU.2.1
  have : ∀ j : J, Finite (G ⧸ (U ⊔ D.R j)) := fun j =>
    Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono le_sup_left hU.2.1)
  let Φ : {χ : U →* Multiplicative (ZMod p) // IsLocallyConstant χ} × (Fin a → G ⧸ U → ZMod p) →
      (∀ i : Fin a, Fin (ρ i) → G ⧸ U → ZMod p) × (∀ j : J, G ⧸ (U ⊔ D.R j) → ZMod p) × ZMod p := fun z =>
    (fun i k q => equivariantCosetFunction z.1.1 (z.2 i) (q.out * y i k) - equivariantCosetFunction z.1.1 (z.2 i) q.out,
      fun j q => equivariantCosetFunction z.1.1 (z.2 (D.i2 j)) (q.out * D.n2 j) - equivariantCosetFunction z.1.1 (z.2 (D.i1 j)) (q.out * D.n1 j),
      equivariantCosetFunction z.1.1 (z.2 i0) 1)
  have hΦ : Function.Injective Φ := by
    rintro ⟨χ, μ⟩ ⟨χ', μ'⟩ h
    obtain ⟨W, w1, w2, w3⟩ := fam_chr hU χ.1 χ.2
    obtain ⟨W', v1, v2, v3⟩ := fam_chr hU χ'.1 χ'.2
    simp only [Φ, Prod.mk.injEq, funext_iff] at h
    have k := eq_zero_of_edge_differences_eq_zero hc hO hy hJ hJ' i0 (fun i g => equivariantCosetFunction χ.1 (μ i) g - equivariantCosetFunction χ'.1 (μ' i) g)
      (fun u => characterExtendZero χ.1 u - characterExtendZero χ'.1 u) (fun i g u hu => by simp only [equivariantCosetFunction_mul _ _ _ hu]; ring)
      (openNormalFamily_inf w1 v1) (inf_le_left.trans w2) (fun w hw => by simp only [w3 w hw.1, v3 w hw.2, sub_self])
      (fun i k q => by linear_combination h.1 i k q) (fun j hj q => by linear_combination h.2.1 ⟨j, hj⟩ q)
      (sub_eq_zero.2 h.2.2)
    have e : χ.1 = χ'.1 := characterExtendZero_inj fun u hu => by
      have e1 := k i0 (u * 1)
      simp only [equivariantCosetFunction_mul _ _ _ hu] at e1
      linear_combination e1 - k i0 1
    refine Prod.ext (Subtype.ext e) (funext fun i => funext fun q => ?_)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have e1 := k i g
    simp only [equivariantCosetFunction, e] at e1
    linear_combination e1
  have h := Nat.card_le_card_of_injective Φ hΦ
  simp only [Nat.card_prod, Nat.card_pi, Nat.card_fun, hd, Nat.card_zmod, ← Subgroup.index_eq_card, Nat.card_eq_fintype_card (α := Fin _),
    Fintype.card_fin, Finset.prod_const, Finset.card_univ, ← pow_mul, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
    ← pow_add, ← pow_succ] at h
  rw [Finset.sum_coe_sort J fun j => (U ⊔ D.R j).index] at h
  have := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 h
  omega
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
