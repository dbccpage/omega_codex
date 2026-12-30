import Gln.AnabelianGeometry.Foundations.RepresentationTheory.NilpotentMonomial.IdempotentSplitting
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.IdempotentFamily
open CentralElement₂ IdempotentSplitting
variable {k G : Type} [Field k] [CharZero k] [Group G] [Fintype G]
omit [CharZero k] [Fintype G] in
theorem groupAlgebraConj_inv_eq {g : G} {s t : MonoidAlgebra k G} (h : cj g s = t) : cj g⁻¹ t = s := by rw [← h, groupAlgebraConj_conj, inv_mul_cancel, groupAlgebraConj_one]
omit [CharZero k] [Fintype G] in
theorem rep : ∃ r : MonoidAlgebra k G → MonoidAlgebra k G, (∀ s, ∃ g, cj g (r s) = s) ∧ ∀ g s, r (cj g s) = r s := by
  let σ : Setoid (MonoidAlgebra k G) := ⟨fun s t => ∃ g, cj g s = t, fun s => ⟨1, groupAlgebraConj_one s⟩, fun ⟨g, h⟩ => ⟨g⁻¹, groupAlgebraConj_inv_eq h⟩,
    fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [← groupAlgebraConj_conj, h, h']⟩⟩
  exact ⟨fun s => (Quotient.mk σ s).out, fun s => Quotient.mk_out (s := σ) s,
    fun g s => congrArg Quotient.out (Quotient.sound (s := σ) ⟨g, rfl⟩).symm⟩
theorem lev [IsAlgClosed k] [Group.IsNilpotent G] (n : ℕ) : ∃ S : Set (MonoidAlgebra k G),
    (∀ s ∈ S, IsCharacterIdempotentOfLevel n s ∧ (∀ g, cj g s ∈ S) ∧ ∀ s' ∈ S, s ≠ s' → s * s' = 0) ∧ ∀ v, (∀ s ∈ S, s * v = 0) → v = 0 := by
  induction n with
  | zero =>
    refine ⟨{1}, ?_, fun v hv => by simpa using hv⟩
    rintro s rfl
    refine ⟨⟨⊥, fun _ => 1, ⟨rfl, by simp, fun g => ?_⟩, .inl (Nat.zero_le _)⟩, fun g => ?_, fun s' h h' => absurd h.symm h'⟩
    · simp [MonoidAlgebra.one_def, Finsupp.single_apply, eq_comm]
    · show cj g 1 = 1
      rw [cj, mul_one, ← map_mul, mul_inv_cancel, map_one]
  | succ n ih =>
    obtain ⟨S, hS, hv⟩ := ih
    obtain ⟨r, r1, r2⟩ := rep (k := k) (G := G)
    choose T T1 T2 using fun s (hs : s ∈ S) => step (hS s hs).1
    refine ⟨{x | ∃ s hs, r s = s ∧ ∃ t ∈ T s hs, ∃ g, cj g t = x}, ?_, fun v h => hv v fun s hs => ?_⟩
    · rintro _ ⟨s, hs, hr, t, ht, g, rfl⟩
      obtain ⟨a1, a2, a3, -, a5⟩ := T1 s hs t ht
      refine ⟨a1.conj g, fun g' => ⟨s, hs, hr, t, ht, _, (groupAlgebraConj_conj _ _ _).symm⟩, ?_⟩
      rintro _ ⟨s', hs', hr', t', ht', g', rfl⟩ hne
      obtain ⟨-, b2, -, b4, -⟩ := T1 s' hs' t' ht'
      by_cases e : cj g s = cj g' s'
      · obtain rfl : s = s' := by rw [← hr, ← hr', ← r2 g s, e, r2]
        have h1 := b4 (g⁻¹ * g') (by rw [← groupAlgebraConj_conj]; exact groupAlgebraConj_inv_eq e)
        have h2 : cj g' t' = cj g (cj (g⁻¹ * g') t') := by rw [groupAlgebraConj_conj, mul_inv_cancel_left]
        rw [h2] at hne ⊢
        rw [groupAlgebraConj_mul, a5 _ h1 fun h => hne (congrArg _ h), groupAlgebraConj_zero]
      · have := (hS _ ((hS s hs).2.1 g)).2.2 _ ((hS s' hs').2.1 g') e
        rw [← a3, ← b2, ← groupAlgebraConj_mul, ← groupAlgebraConj_mul, mul_assoc, ← mul_assoc (cj g s), this, zero_mul, mul_zero]
    · obtain ⟨g, hg⟩ := r1 s
      have h1 : r s ∈ S := groupAlgebraConj_inv_eq hg ▸ (hS s hs).2.1 _
      have h2 : r (r s) = r s := by rw [← r2 g, hg]
      have h3 := T2 _ h1 (cj g⁻¹ v) fun t ht => by
        have := congrArg (cj g⁻¹) (h _ ⟨_, h1, h2, t, ht, g, rfl⟩)
        rwa [← groupAlgebraConj_mul, groupAlgebraConj_inv_eq rfl, groupAlgebraConj_zero] at this
      have := congrArg (cj g) h3
      rwa [← groupAlgebraConj_mul, hg, groupAlgebraConj_conj, mul_inv_cancel, groupAlgebraConj_one, groupAlgebraConj_zero] at this
theorem fam [IsAlgClosed k] [Group.IsNilpotent G] : ∃ (n : ℕ) (H : Fin n → Subgroup G) (φ : Fin n → G → k) (s : Fin n → MonoidAlgebra k G),
    (∀ i, IsCharacterIdempotent (H i) (φ i) (s i)) ∧ (∀ x y : (i : Fin n) × (G ⧸ H i), x ≠ y → cj x.2.out (s x.1) * cj y.2.out (s y.1) = 0) ∧
    ∑ x : (i : Fin n) × (G ⧸ H i), cj x.2.out (s x.1) = 1 := by
  obtain ⟨S, hS, hv⟩ := lev (k := k) (G := G) (Nat.card G + 1)
  obtain ⟨r, r1, r2⟩ := rep (k := k) (G := G)
  choose H φ m hH using fun s : {s // s ∈ S ∧ r s = s} => (hS s s.2.1).1
  replace hH := fun s => (hH s).resolve_left fun h => absurd (h.trans (Subgroup.card_le_card_group _)) (Nat.not_succ_le_self _)
  have : Finite {s // s ∈ S ∧ r s = s} := by
    refine LinearIndependent.finite_of_isNoetherian (R := k) (v := Subtype.val) (linearIndependent_iff'.2 fun F c hc i hi => ?_)
    have h1 := congrArg (i.1 * ·) hc
    simp only [Finset.mul_sum, mul_zero, mul_smul_comm] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [(hS _ i.2.1).2.2 _ j.2.1 fun h => hj (Subtype.ext h.symm), smul_zero])
      (fun h => absurd hi h), (m i).idem] at h1
    exact (smul_eq_zero.1 h1).resolve_right (m i).ne
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {s // s ∈ S ∧ r s = s}
  replace e := e.symm
  have ho : ∀ x y : (i : Fin n) × (G ⧸ H (e i)), x ≠ y → cj x.2.out (e x.1).1 * cj y.2.out (e y.1).1 = 0 := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hne
    refine (hS _ ((hS _ (e i).2.1).2.1 _)).2.2 _ ((hS _ (e j).2.1).2.1 _) fun h => hne ?_
    obtain rfl : i = j := e.injective (Subtype.ext (by rw [← (e i).2.2, ← (e j).2.2, ← r2 x.out, h, r2]))
    have h1 := hH (e i) (x.out⁻¹ * y.out) (by rw [← groupAlgebraConj_conj]; exact groupAlgebraConj_inv_eq h)
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at h1
    rw [h1]
  refine ⟨n, fun i => H (e i), fun i => φ (e i), fun i => (e i).1, fun i => m _, ho, sub_eq_zero.1 (hv _ fun s hs => ?_)⟩
  obtain ⟨g, hg⟩ := r1 s
  obtain ⟨i, hi⟩ := e.surjective ⟨r s, groupAlgebraConj_inv_eq hg ▸ (hS s hs).2.1 _, by rw [← r2 g, hg]⟩
  have h1 : cj (g : G ⧸ H (e i)).out (e i).1 = s := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (H (e i)) g
    have : cj h.1 (e i).1 = (e i).1 := by
      rw [cj, (m _).left h.2, ← (m _).right h.2, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [hh, ← groupAlgebraConj_conj, this, hi, hg]
  rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_single ⟨i, (g : G ⧸ H (e i))⟩, ← h1, groupAlgebraConj_mul, (m _).idem, sub_self]
  · intro y _ hy; rw [← h1]; exact ho ⟨i, g⟩ y hy.symm
  · simp
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.IdempotentFamily
