import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus gen)
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem deg_poleDivisor_X_eq_finrank : deg (C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X)) =
    Module.finrank (RatFunc k) F := by
  rw [← (C.finrank_eq_deg_poleDivisor₂ C.trans_X).2]
  congr 1
  symm
  refine Algebra.finrank_eq_of_equiv_equiv
    (RatFunc.algEquivOfTranscendental _ (C.trans_X (k := k) (F := F))).toRingEquiv (RingEquiv.refl F) ?_
  refine IsFractionRing.ringHom_ext (A := k[X]) fun q => ?_
  simp [C.places_phi_iota, aeval_def]
  exact (aeval_algHom_apply (IntermediateField.val _) (IntermediateField.AdjoinSimple.gen k _) q).symm

theorem algebraMap_ratFunc_mem_adjoin_X₂ (c : RatFunc k) :
    algebraMap (RatFunc k) F c ∈ k⟮algebraMap (RatFunc k) F RatFunc.X⟯ := by
  rw [IntermediateField.mem_adjoin_simple_iff]
  refine ⟨c.num, c.denom, ?_⟩
  rw [aeval_def, aeval_def, ← C.places_phi_iota, ← C.places_phi_iota, ← map_div₀,
    RatFunc.num_div_denom]

theorem exists_const_approx_at_poles {x c : F} (hc : c ∈ k⟮x⟯) {V0 : Place k F} (h0 : ord V0 x < 0) (h1 : 0 ≤ ord V0 c) :
    ∃ l : k, ∀ V : Place k F, ord V x < 0 →
      algebraMap k F l - c = 0 ∨ -ord V x ≤ ord V (algebraMap k F l - c) := by
  obtain ⟨l, hl⟩ := C.ord_value V0 one_ne_zero (C.ord_one V0) (Or.inr h1)
  refine ⟨l, fun V hV => ?_⟩
  rw [← Algebra.algebraMap_eq_smul_one, ← C.ord_neg, neg_sub, sub_eq_zero, eq_comm,
    ← sub_eq_zero] at hl
  by_cases h2 : algebraMap k F l - c = 0
  · exact Or.inl h2
  right
  obtain ⟨a, ha⟩ := C.exists_ord_eq_mul_ord_of_mem_adjoin_of_neg (sub_mem (IntermediateField.algebraMap_mem _ l) hc) h2
  have h3 := hl.resolve_left h2
  rw [ha V0 h0] at h3
  rw [ha V hV]
  have h4 : a < 0 := by by_contra h; nlinarith
  nlinarith

theorem linearIndependent_ratFunc_of_mod_lower {ι : Type} [Fintype ι] (j : ℤ) (y : ι → F)
    (hy : ∀ i, y i ∈ C.RiemannRochSubmodule₅ (j • C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X)))
    (h : ∀ l : ι → k, ∑ i, l i • y i ∈
      C.RiemannRochSubmodule₅ ((j - 1) • C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X)) → ∀ i, l i = 0) :
    LinearIndependent (RatFunc k) y := by
  classical
  set x := algebraMap (RatFunc k) F RatFunc.X with hx
  have hx0 : x ≠ 0 := C.ne_zero_of_transcendental₄ C.trans_X
  obtain ⟨V0, hV0⟩ := C.exists_zero (k := k) (w := x⁻¹) fun h => C.trans_X (by simpa using h.inv)
  have h0 : ord V0 x < 0 := by
    have := ((C.val_lt_one_iff V0 _).1 hV0).resolve_left (inv_ne_zero hx0)
    rw [C.ord_inv] at this; omega
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨i1, hi1⟩ := hne
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image {i | g i ≠ 0}
    (fun i => ord V0 (algebraMap (RatFunc k) F (g i))) ⟨i1, by simpa using hi1⟩
  have hg0 : g i0 ≠ 0 := by simpa using hi0
  have h1 : ∀ i, 0 ≤ ord V0 (algebraMap (RatFunc k) F (g i / g i0)) := fun i => by
    by_cases e : g i = 0
    · rw [e, zero_div, map_zero, C.ord_zero]
    · have := hmin i (by simpa using e)
      rw [map_div₀, C.ord_div V0 (by simpa using e) (by simpa using hg0)]
      omega
  choose l hl using fun i => exists_const_approx_at_poles (algebraMap_ratFunc_mem_adjoin_X₂ (F := F) (g i / g i0)) h0 (h1 i)
  have h2 : ∑ i, l i • y i =
      ∑ i, (algebraMap k F (l i) - algebraMap (RatFunc k) F (g i / g i0)) * y i := by
    have h3 : ∑ i, algebraMap (RatFunc k) F (g i / g i0) * y i = (g i0)⁻¹ • ∑ i, g i • y i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, Algebra.smul_def, div_eq_inv_mul]
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [h3, hg, smul_zero, sub_zero]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  have h4 := (C.mem_riemannRochSpace _ _).1 (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) =>
    Submodule.smul_mem _ (l i) (hy i))
  have h5 := h l (by
    rw [C.mem_riemannRochSpace]
    by_cases e : ∑ i, l i • y i = 0
    · exact Or.inl e
    refine Or.inr fun V => ?_
    by_cases hV : ord V x < 0
    · rw [h2] at e ⊢
      refine (C.ord_sum_ge V _ _ fun i _ => ?_).resolve_left e
      have h6 := C.mul_eq_zero_or_add_le_ord_mul₂ (hl i V hV) (((C.mem_riemannRochSpace _ _).1 (hy i)).imp id fun h => h V)
      rw [Finsupp.smul_apply, C.poleDivisor_apply₅, max_eq_right (by omega), smul_eq_mul] at h6 ⊢
      convert h6 using 2
      ring
    · have h6 := h4.resolve_left e V
      rw [Finsupp.smul_apply, C.poleDivisor_apply₅, max_eq_left (by omega), smul_zero] at h6 ⊢
      exact h6) i0
  have h7 := hl i0 V0 h0
  rw [h5, div_self hg0, map_zero, map_one, zero_sub, C.ord_neg, C.ord_one] at h7
  rcases h7 with h7 | h7
  · simp at h7
  · have h8 : -ord V0 x ≤ 0 := h7
    omega

theorem reducedBasis_key (j : ℤ) (s : Finset F)
    (hs : LL (j • C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X)) ⊆
      Submodule.span (RatFunc k) (s : Set F)) :
    dm k (LL (j • C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X))) ≤
      dm k (LL ((j - 1) • C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X))) + s.card := by
  set B := C.poleDivisor₇ k (algebraMap (RatFunc k) F RatFunc.X) with hB
  have hle : C.RiemannRochSubmodule₅ ((j - 1) • B) ≤ C.RiemannRochSubmodule₅ (j • B) := C.riemannRochSpace_mono₁₂ (by
    rw [sub_smul, one_smul]; exact sub_le_self _ (C.poleDivisor_nonneg₄ _))
  obtain ⟨U, hd, hU⟩ := IsModularLattice.exists_disjoint_and_sup_eq hle
  have hUle : U ≤ C.RiemannRochSubmodule₅ (j • B) := hU ▸ le_sup_right
  have := C.finiteDimensional_riemannRochSpace₂ (j • B)
  have := C.finiteDimensional_riemannRochSpace₂ ((j - 1) • B)
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hUle
  let b := Module.finBasis k U
  have hi := linearIndependent_ratFunc_of_mod_lower j (fun i => (b i : F)) (fun i => hUle (b i).2) fun l hl => by
    have h1 : ((∑ i, l i • b i : U) : F) = ∑ i, l i • (b i : F) := by simp
    rw [← h1] at hl
    have h2 := Submodule.disjoint_def.1 hd _ hl (∑ i, l i • b i).2
    exact Fintype.linearIndependent_iff.1 b.linearIndependent l (Subtype.ext h2)
  have h3 := linearIndependent_le_span_aux' _ hi (s : Set F) (by
    rintro _ ⟨i, rfl⟩
    exact hs ((C.mem_riemannRochSpace _ _).1 (hUle (b i).2)))
  have h4 := Submodule.finrank_add_le_finrank_add_finrank (C.RiemannRochSubmodule₅ ((j - 1) • B)) U
  rw [hU] at h4
  rw [C.riemannRochDim_eq_finrank, C.riemannRochDim_eq_finrank]
  simp at h3
  omega
end
end AbsoluteGrothendieck.ClassGroupPTorsion
