import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers

noncomputable section
namespace ProPGrothendieck
private theorem span_eq_top_of_sup_closure_eq_top_of_fg {N : Type} [Field N] (L c F : Subfield N) (s : Set N) (hs : ∀ x ∈ s, x ∈ L)
    (ht : c ⊔ Subfield.closure s = ⊤) (hc : c ≤ F) (hf : (Submodule.span F (L : Set N)).FG) :
    Submodule.span F (L : Set N) = ⊤ := by
  have h1 : Subalgebra.toSubmodule (Algebra.adjoin F (L : Set N)) = Submodule.span F (L : Set N) := by
    rw [Algebra.adjoin_eq_span]
    exact congrArg (fun M : Submonoid N => Submodule.span F (M : Set N)) (Submonoid.closure_eq L.toSubmonoid)
  have h2 : ∀ x ∈ (L : Set N), IsAlgebraic F x := fun x hx =>
    (IsIntegral.of_mem_of_fg (Algebra.adjoin F (L : Set N)) (h1 ▸ hf) x (Algebra.subset_adjoin hx)).isAlgebraic
  have h3 := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic h2
  have h4 : (⊤ : Subfield N) ≤ (IntermediateField.adjoin F (L : Set N)).toSubfield := by
    rw [← ht]
    refine sup_le (fun x hx => ?_) (Subfield.closure_le.2 fun x hx => ?_)
    · exact (IntermediateField.adjoin F (L : Set N)).algebraMap_mem ⟨x, hc hx⟩
    · exact IntermediateField.subset_adjoin F _ (hs x hx)
  rw [← h1, ← h3, eq_top_iff]
  exact fun x _ => h4 (Subfield.mem_top x)

theorem eq_sup_inf_fixed_of_stable {N : Type} [Field N] (L c E : Subfield N) (Γ : Set (RingAut N)) (s : Set N)
    (hs : ∀ x ∈ s, x ∈ L) (ht : c ⊔ Subfield.closure s = ⊤) (hc : c ≤ E) [FiniteDimensional E N]
    (hL : ∀ z, z ∈ L ↔ ∀ γ ∈ Γ, γ z = z) (hE : ∀ γ ∈ Γ, ∀ z ∈ E, γ z ∈ E) : E = c ⊔ (E ⊓ L) := by
  classical
  have hsp := span_eq_top_of_sup_closure_eq_top_of_fg L c E s hs ht hc (IsNoetherian.noetherian _)
  obtain ⟨b, hbL, hb, hli⟩ := exists_linearIndependent E (L : Set N)
  let B : Module.Basis b E N := Module.Basis.mk hli (by rw [Subtype.range_coe, hb, hsp])
  have hB : ∀ i, B i ∈ L := fun i => by
    have : B i = i := Module.Basis.mk_apply _ _ i
    rw [this]; exact hbL i.2
  have : Finite b := Module.Finite.finite_basis B
  let _i : Fintype b := Fintype.ofFinite b
  have hu : ∀ (z : N) (f : b → E), ∑ i, (f i : N) * B i = z → ∀ i, B.repr z i = f i := by
    intro z f h i
    have : z = ∑ i, f i • B i := h.symm
    rw [this]; exact congrFun (B.repr_sum_self f) i
  have hx : ∀ z : N, ∑ i, (B.repr z i : N) * B i = z := fun z => B.sum_repr z
  have hco : ∀ z ∈ L, ∀ i, (B.repr z i : N) ∈ L := by
    intro z hz i
    rw [hL]
    intro γ hγ
    have := hu z (fun j => ⟨γ (B.repr z j), hE γ hγ _ (B.repr z j).2⟩) (by
      conv_rhs => rw [← (hL z).1 hz γ hγ, ← hx z, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, (hL _).1 (hB j) γ hγ]) i
    exact (congrArg Subtype.val this).symm
  set E1 := c ⊔ (E ⊓ L) with hE1
  have h1E : E1 ≤ E := sup_le hc inf_le_left
  have hco1 : ∀ z ∈ L, ∀ i, (B.repr z i : N) ∈ E1 := fun z hz i =>
    (le_sup_right : E ⊓ L ≤ E1) ⟨(B.repr z i).2, hco z hz i⟩
  have heq : Submodule.span E1 (L : Set N) = Submodule.span E1 (Set.range B) := by
    refine le_antisymm (Submodule.span_le.2 fun z hz => ?_) (Submodule.span_mono ?_)
    · exact (Submodule.mem_span_range_iff_exists_fun E1).2 ⟨fun i => ⟨_, hco1 z hz i⟩, hx z⟩
    · rintro _ ⟨i, rfl⟩; exact hB i
  have htop := span_eq_top_of_sup_closure_eq_top_of_fg L c E1 s hs ht le_sup_left (heq ▸ Submodule.fg_span (Set.finite_range B))
  refine le_antisymm (fun e he => ?_) h1E
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun E1).1 (by
    rw [← heq, htop]; exact Submodule.mem_top : e ∈ Submodule.span E1 (Set.range B))
  obtain ⟨i, hi⟩ : ∃ i, (B.repr 1 i : N) ≠ 0 := by
    by_contra h
    push Not at h
    have := hx 1
    simp [h] at this
  have a1 := hu e (fun j => ⟨f j, h1E (f j).2⟩) hf i
  have a2 := hu e (fun j => ⟨e, he⟩ * B.repr 1 j) (by
    simp only [MulMemClass.coe_mul, mul_assoc]
    rw [← Finset.mul_sum, hx, mul_one]) i
  have a3 : (f i : N) = e * B.repr 1 i := congrArg Subtype.val (a1.symm.trans a2)
  have : e = f i / B.repr 1 i := by rw [a3, mul_div_cancel_right₀ _ hi]
  rw [this]
  exact E1.div_mem (f i).2 (hco1 1 L.one_mem i)

theorem subfieldGaloisDescent_holds : SubfieldGaloisDescent := fun _ _ _ L c E Γ s hs ht hc _ hL hE => eq_sup_inf_fixed_of_stable L c E Γ s hs ht hc hL hE

theorem subfieldGaloisDescent_example_rat : ∃ (L c E : Subfield ℚ) (Γ : Set (RingAut ℚ)) (s : Finset ℚ), (s : Set ℚ) ⊆ L ∧
    c ⊔ Subfield.closure s = ⊤ ∧ c ≤ E ∧ FiniteDimensional E ℚ ∧ (∀ z, z ∈ L ↔ ∀ γ ∈ Γ, γ z = z) ∧
    ∀ γ ∈ Γ, ∀ z ∈ E, γ z ∈ E :=
  ⟨⊤, ⊤, ⊤, {1}, {1}, fun _ _ => trivial, top_sup_eq _, le_rfl,
    Module.Finite.of_surjective (Algebra.linearMap (⊤ : Subfield ℚ) ℚ) fun x => ⟨⟨x, trivial⟩, rfl⟩,
    fun z => ⟨fun _ γ h => by rw [h]; rfl, fun _ => trivial⟩, fun _ _ _ _ => trivial⟩
end ProPGrothendieck
