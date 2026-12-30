import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.FiniteGroupStatements

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.CompactGroupCharacters
open AbsoluteGrothendieck.VirtualCharacterLemmas Polynomial

theorem ind_main : ExponentialFunctionsIndependent := by
  classical
  intro ι s c w h ω
  have hp : ∀ p : ℂ[X], ∑ i ∈ s, c i * p.eval (w i) = 0 := by
    intro p
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ i ∈ s, c i * (p.coeff j * w i ^ j) = p.coeff j * ∑ i ∈ s, c i * w i ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h j, mul_zero]
  let t : Finset ℂ := (s.image w).erase ω
  let p : ℂ[X] := ∏ u ∈ t, (X - C u)
  have hω : p.eval ω ≠ 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun u hu => sub_ne_zero.mpr (Finset.ne_of_mem_erase hu).symm
  have h1 := hp p
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => w i = ω)] at h1
  have h2 : ∑ i ∈ s.filter (fun i => ¬ w i = ω), c i * p.eval (w i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter] at hi
    have : p.eval (w i) = 0 := by
      simp only [p, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (i := w i)
        (Finset.mem_erase.mpr ⟨hi.2, Finset.mem_image_of_mem w hi.1⟩) (sub_self _)
    rw [this, mul_zero]
  have h3 : ∑ i ∈ s.filter (fun i => w i = ω), c i * p.eval (w i)
      = (∑ i ∈ s.filter (fun i => w i = ω), c i) * p.eval ω := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [h2, add_zero, h3] at h1
  convert (mul_eq_zero.mp h1).resolve_right hω

theorem perm_main (l : ℕ) [Fact l.Prime] : ExponentialSumsDeterminePermutation l := by
  classical
  intro ι κ _ _ x y h
  have hex : ∀ (j : ℕ) (u : ZMod l), ex l (j * u) = ex l u ^ j := by
    intro j u
    simp only [ex]
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hinj : Function.Injective (ex l) := ZMod.injective_stdAddChar
  have key : ∀ u : ZMod l, Fintype.card {i // x i = u} = Fintype.card {i // y i = u} := by
    intro u
    have h1 := ind_main (ι ⊕ κ) Finset.univ (Sum.elim (fun _ => 1) fun _ => -1)
      (Sum.elim (fun i => ex l (x i)) fun i => ex l (y i)) (by
        intro j
        have := h j
        simp only [hex] at this
        simp [Fintype.sum_sum_type, this]) (ex l u)
    rw [Finset.sum_filter, Fintype.sum_sum_type] at h1
    simp only [Sum.elim_inl, Sum.elim_inr, hinj.eq_iff] at h1
    rw [← Finset.sum_filter, ← Finset.sum_filter] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h2 := add_neg_eq_zero.mp h1
    exact_mod_cast h2
  let e : ∀ u, {i // x i = u} ≃ {i // y i = u} := fun u => Fintype.equivOfCardEq (key u)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem locallyConstantFiniteQuotient_proof : LocallyConstantFiniteQuotient := by
  intro P _ _ _ _ X f hf
  let N : Subgroup P :=
    { carrier := {x | ∀ g h, f (g * x * h) = f (g * h)}
      one_mem' := by intro g h; simp
      mul_mem' := by
        intro x y hx hy g h
        have := hx g (y * h)
        have h2 := hy g h
        simp only [mul_assoc] at *
        rw [this, h2]
      inv_mem' := by
        intro x hx g h
        have := hx (g * x⁻¹) h
        simp only [mul_assoc, inv_mul_cancel_left] at *
        exact this.symm }
  refine ⟨N, ⟨fun x hx y g h => ?_⟩, ?_, fun g x hx => by simpa using hx g 1⟩
  · have := hx (g * y) (y⁻¹ * h)
    simpa [mul_assoc] using this
  · apply Subgroup.isOpen_of_mem_nhds N (g := 1)
    have hc1 : Continuous fun p : P × (P × P) => p.2.1 * p.1 * p.2.2 := by fun_prop
    have hc2 : Continuous fun p : P × (P × P) => p.2.1 * p.2.2 := by fun_prop
    have ho : IsOpen {p : P × (P × P) | f (p.2.1 * p.1 * p.2.2) = f (p.2.1 * p.2.2)} := by
      have := ((hf.comp_continuous hc1).prodMk (hf.comp_continuous hc2)) {q : X × X | q.1 = q.2}
      exact this
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : P))
      (P := fun (x : P) (q : P × P) => f (q.1 * x * q.2) = f (q.1 * q.2))
      (fun q _ => ho.mem_nhds (by simp))
    exact h.mono fun x hx g k => hx (g, k) trivial

end AbsoluteGrothendieck.VirtualCharacterLemmas.CompactGroupCharacters
