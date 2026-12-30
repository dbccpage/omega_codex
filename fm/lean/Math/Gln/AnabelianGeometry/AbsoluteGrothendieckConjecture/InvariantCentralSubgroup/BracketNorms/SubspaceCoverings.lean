import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem exists_linearForm_eq_of_linearIndependent {V ι : Type} [AddCommGroup V] [Module (ZMod l) V] [Fintype ι] {v : ι → V}
    (hv : LinearIndependent (ZMod l) v) (c : ι → ZMod l) :
    ∃ f : V →ₗ[ZMod l] ZMod l, ∀ i : ι, f (v i) = c i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((Finsupp.linearCombination (ZMod l) c).comp hv.repr)
  refine ⟨g, fun i => ?_⟩
  have h1 := LinearMap.congr_fun hg ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv.repr_eq_single i _ rfl] at h1
  simpa using h1

open scoped Pointwise in
theorem exists_not_mem_addSubgroups_of_card_lt_index {A κ : Type} [AddCommGroup A] (s : Finset κ) (H : κ → AddSubgroup A)
    (h : ∀ k ∈ s, s.card < (H k).index) : ∃ a : A, ∀ k ∈ s, a ∉ H k := by
  by_contra hc
  push Not at hc
  have hcov : ⋃ k ∈ s, (fun _ : κ => (0 : A)) k +ᵥ (H k : Set A) = Set.univ := by
    refine Set.eq_univ_of_forall fun a => ?_
    obtain ⟨k, hk, ha⟩ := hc a
    simp only [zero_vadd, Set.mem_iUnion]
    exact ⟨k, hk, ha⟩
  obtain ⟨k, hk, _, h2⟩ := AddSubgroup.exists_index_le_card_of_leftCoset_cover hcov
  exact absurd (h k hk) (not_lt.2 h2)

theorem classDuality_holds : ClassDuality l := by
  intro V _ _ ι _ R v hR hv
  classical
  haveI := Fintype.ofFinite ι
  let ev : ι → ((V →ₗ[ZMod l] ZMod l) →+ (Fin R → ZMod l)) := fun i =>
    { toFun := fun f t => f (v i t)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hs : ∀ i : ι, (ev i).range = ⊤ := fun i => by
    rw [AddMonoidHom.range_eq_top]
    intro c
    obtain ⟨f, hf⟩ := exists_linearForm_eq_of_linearIndependent l (hv i) c
    exact ⟨f, funext hf⟩
  obtain ⟨f, hf⟩ := exists_not_mem_addSubgroups_of_card_lt_index (Finset.univ : Finset ι) (fun i => (ev i).ker) (fun i _ => by
    rw [AddSubgroup.index_ker, hs, AddSubgroup.card_top, Nat.card_fun, Nat.card_zmod,
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    simpa using hR)
  refine ⟨f, fun i => ?_⟩
  by_contra hc
  push Not at hc
  exact hf i (Finset.mem_univ i) (funext hc)

theorem exists_submodule_card_le_avoiding_subspaces {E κ : Type} [AddCommGroup E] [Module (ZMod l) E] (S : κ → Submodule (ZMod l) E)
    (N n : ℕ) : ∀ s : Finset κ, s.card = n → n ≤ N → ∀ W : Submodule (ZMod l) E, Finite W →
    ∃ W' : Submodule (ZMod l) E, W' ≤ W ∧ Nat.card W ≤ Nat.card W' * N ^ n ∧
      ∃ a ∈ W', ∀ k ∈ s, W' ≤ S k ∨ a ∉ S k := by
  classical
  induction n with
  | zero =>
    intro s hs _ W _
    rw [Finset.card_eq_zero] at hs
    exact ⟨W, le_rfl, by simp, 0, zero_mem _, by simp [hs]⟩
  | succ n ih =>
    intro s hs hN W hW
    by_cases hc : ∃ k ∈ s, ((S k).comap W.subtype).toAddSubgroup.index ≤ N
    · obtain ⟨k, hk, hi⟩ := hc
      haveI : Finite ↥(W ⊓ S k) :=
        Finite.of_injective _ (Submodule.inclusion_injective (inf_le_left : W ⊓ S k ≤ W))
      obtain ⟨W', h1, h2, a, ha, h3⟩ := ih (s.erase k) (by rw [Finset.card_erase_of_mem hk, hs]; rfl)
        (by omega) (W ⊓ S k) inferInstance
      have h4 : Nat.card ((S k).comap W.subtype).toAddSubgroup = Nat.card ↥(W ⊓ S k) := by
        have e := Submodule.comapSubtypeEquivOfLe (inf_le_left : W ⊓ S k ≤ W)
        rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq] at e
        exact Nat.card_congr e.toEquiv
      have h5 := AddSubgroup.card_mul_index ((S k).comap W.subtype).toAddSubgroup
      rw [h4] at h5
      refine ⟨W', h1.trans inf_le_left, ?_, a, ha, fun k' hk' => ?_⟩
      · rw [← h5, pow_succ, ← mul_assoc]
        exact Nat.mul_le_mul h2 hi
      · by_cases hkk : k' = k
        · exact Or.inl (hkk ▸ h1.trans inf_le_right)
        · exact h3 k' (Finset.mem_erase.2 ⟨hkk, hk'⟩)
    · push Not at hc
      obtain ⟨a, ha⟩ := exists_not_mem_addSubgroups_of_card_lt_index s (fun k => ((S k).comap W.subtype).toAddSubgroup)
        (fun k hk => by have := hc k hk; omega)
      refine ⟨W, le_rfl, Nat.le_mul_of_pos_right _ (pow_pos (by omega) _), a, a.2,
        fun k hk => Or.inr (ha k hk)⟩

theorem exists_submodule_finrank_ge_avoiding_subspaces {E κ : Type} [AddCommGroup E] [Module (ZMod l) E] [Fintype κ]
    (S : κ → Submodule (ZMod l) E) (r : ℕ)
    (e : Fin (r + Fintype.card κ * Fintype.card κ) → E) (he : LinearIndependent (ZMod l) e) :
    ∃ W' : Submodule (ZMod l) E, W' ≤ Submodule.span (ZMod l) (Set.range e) ∧
      Module.Finite (ZMod l) W' ∧ r ≤ Module.finrank (ZMod l) W' ∧
      ∃ a ∈ W', ∀ k : κ, W' ≤ S k ∨ a ∉ S k := by
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  haveI : Module.Finite (ZMod l) (Submodule.span (ZMod l) (Set.range e)) :=
    Module.Finite.span_of_finite _ (Set.finite_range e)
  obtain ⟨W', h1, h2, a, ha, h3⟩ := exists_submodule_card_le_avoiding_subspaces l S (l ^ Fintype.card κ) (Fintype.card κ)
    Finset.univ Finset.card_univ (Nat.lt_pow_self hl).le (Submodule.span (ZMod l) (Set.range e))
    (Module.finite_of_finite (ZMod l))
  haveI hf : Module.Finite (ZMod l) W' :=
    Module.Finite.of_injective (Submodule.inclusion h1) (Submodule.inclusion_injective h1)
  refine ⟨W', h1, hf, ?_, a, ha, fun k => h3 k (Finset.mem_univ k)⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod l) (V := W'),
    Module.natCard_eq_pow_finrank (K := ZMod l) (V := Submodule.span (ZMod l) (Set.range e)),
    finrank_span_eq_card he, Nat.card_zmod, Fintype.card_fin, ← pow_mul, ← pow_add,
    Nat.pow_le_pow_iff_right hl] at h2
  omega

theorem exists_dual_family_vanishing_on_submodule {E : Type} [AddCommGroup E] [Module (ZMod l) E] (W U : Submodule (ZMod l) E)
    [Module.Finite (ZMod l) W] [Module.Finite (ZMod l) U] (R : ℕ)
    (h : R + Module.finrank (ZMod l) U ≤ Module.finrank (ZMod l) W) :
    ∃ (b : Fin R → E) (ζ : Fin R → (E →ₗ[ZMod l] ZMod l)), (∀ t : Fin R, b t ∈ W) ∧
      (∀ s : Fin R, ∀ u ∈ U, ζ s u = 0) ∧ ∀ s t : Fin R, ζ s (b t) = if s = t then 1 else 0 := by
  let f : W →ₗ[ZMod l] E ⧸ U := U.mkQ.comp W.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank (ZMod l) (LinearMap.ker f) ≤ Module.finrank (ZMod l) U := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (W.subtype.comp (LinearMap.ker f).subtype).codRestrict U fun x =>
        (Submodule.Quotient.mk_eq_zero U).1 x.2) ?_
    intro x y hxy
    have h3 : ((x : W) : E) = ((y : W) : E) := congrArg (fun z : U => (z : E)) hxy
    exact Subtype.ext (Subtype.ext h3)
  obtain ⟨q, hq⟩ := exists_linearIndependent_of_le_finrank (R := ZMod l)
    (M := LinearMap.range f) (n := R) (by omega)
  have hq' := hq.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
  choose w hw using fun t : Fin R => (q t).2
  choose g hg using fun s : Fin R => exists_linearForm_eq_of_linearIndependent l hq' (fun t => if s = t then 1 else 0)
  refine ⟨fun t => w t, fun s => (g s).comp U.mkQ, fun t => (w t).2, fun s u hu => ?_,
    fun s t => ?_⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hu, map_zero]
  · rw [← hg s t]
    exact congrArg (g s) (hw t)

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
