import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.MaximalIdeals
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.OpenSubgroupFixedField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
noncomputable section
open Classical PadicSections.B IntermediateField
namespace PadicSections.G.FunctionFieldLanglands.SpecializationFixedPointsVariant
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [IsAlgClosure L A]
theorem cont {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (π : H →* (A ≃ₐ[L] A))
    (hop : ∀ x, IsOpen {h | π h x = x}) : Continuous π := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff L A U).1 hU
  let b := Module.finBasis L E
  have : (⋂ i, {h | π h (b i) = b i}) ∈ nhds (1 : H) :=
    (isOpen_iInter_of_finite fun i => hop _).mem_nhds (by simp)
  refine Filter.mem_map.2 (Filter.mem_of_superset this fun h hh => hEU ?_)
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at hh
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
  rw [← this, map_sum]
  simp [hh]
theorem inertia_fixes_tower_general (l : ℕ) (S : Set (HPlace k L)) (σ : A ≃ₐ[L] A) (O : ValuationSubring A)
    (hk : ∀ c : k, algebraMap L A (algebraMap k L c) ∈ O) (hnot : ¬ twOverSet k L S A O)
    (hσ : ∀ a, σ a ∈ O ↔ a ∈ O) (hres : ∀ a ∈ O, O.valuation (σ a - a) < 1) : ∀ x ∈ twT k L A l S, σ x = x := by
  by_cases hO : O = ⊤
  · intro x _
    have := hres x (hO ▸ trivial)
    rw [SpecializationValuationComparison.lt_iff] at this
    exact sub_eq_zero.1 (this.resolve_right fun h => h (hO ▸ trivial))
  have : twT k L A l S ≤ fixedField (Subgroup.zpowers σ) := by
    refine iSup_le fun E => ?_
    haveI := E.2.2.1
    rw [IntermediateField.le_iff_le, Subgroup.zpowers_le, IntermediateField.mem_fixingSubgroup_iff]
    have : IsAlgClosed A := IsAlgClosure.isAlgClosed L
    have : IsAlgClosure E.1 A := ⟨inferInstance, inferInstance⟩
    have hc : ∀ a : E.1, algebraMap E.1 A (σ.restrictNormal E.1 a) = σ (algebraMap E.1 A a) := fun a => AlgEquiv.restrictNormal_commutes σ E.1 a
    have h1 : σ.restrictNormal E.1 ∈ galoisInertiaSet L E.1 (O.comap (algebraMap E.1 A)) := ⟨fun a => by
      change algebraMap E.1 A _ ∈ O ↔ algebraMap E.1 A a ∈ O
      rw [hc]; exact hσ _, fun a ha => by
      rw [← SpecializationValuationComparison.lt_of (algebraMap E.1 A) (W := O) fun _ => Iff.rfl, map_sub, hc]; exact hres _ ha⟩
    rw [E.2.2.2.2 _ (fun h => hO (SpecializationValuationComparison.inc (L := E.1) O ⊤ le_top fun x => SetLike.ext_iff.1 h x)) hk fun ⟨V, hV, e⟩ => hnot ⟨V, hV, e⟩] at h1
    intro x hx
    have := hc ⟨x, hx⟩
    rw [Set.mem_singleton_iff.1 h1] at this; exact this.symm
  exact fun x hx => (mem_fixedField_iff _ _).1 (this hx) σ (Subgroup.mem_zpowers σ)
theorem t0 (l : ℕ) [Fact l.Prime] (S : Set (HPlace k L)) (U : Subgroup (A ≃ₐ[L] A)) [U.Normal]
    (hU : IsOpen (U : Set (A ≃ₐ[L] A))) (hl : ∀ g, ∃ a, g ^ l ^ a ∈ U)
    (hi : ∀ (σ : A ≃ₐ[L] A) (O : ValuationSubring A), (∀ c : k, algebraMap L A (algebraMap k L c) ∈ O) → ¬ twOverSet k L S A O →
      (∀ a, σ a ∈ O ↔ a ∈ O) → (∀ a ∈ O, O.valuation (σ a - a) < 1) → σ ∈ U)
    (σ : A ≃ₐ[L] A) (hσ : ∀ x ∈ twT k L A l S, σ x = x) : σ ∈ U := by
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed L
  set E := fixedField U ⊓ separableClosure L A with hE
  haveI : FiniteDimensional L E := FixedPointSeriesCongruence.finiteDimensional_fixedField_inf_separableClosure U hU
  have hfix : ∀ g ∈ U, ∀ x : E, g x = x := fun g hg x => (mem_fixedField_iff _ _).1 x.2.1 g hg
  haveI : Normal L E := by
    rw [normal_iff_forall_map_le']
    rintro g _ ⟨x, hx, rfl⟩
    refine ⟨(mem_fixedField_iff _ _).2 fun u hu => ?_, (map_mem_separableClosure_iff (g : A →ₐ[L] A)).2 hx.2⟩
    have := hfix _ (Subgroup.Normal.conj_mem' inferInstance u hu g) ⟨x, hx⟩
    have h2 := congrArg g this
    simpa using h2
  haveI : Algebra.IsSeparable L E := (le_separableClosure_iff L A E).1 inf_le_right
  haveI : IsGalois L E := {}
  have hone : ∀ g ∈ U, AlgEquiv.restrictNormalHom E g = 1 := fun g hg => by
    ext x
    exact (AlgEquiv.restrictNormal_commutes g E x).trans (hfix g hg x)
  have hle : E ≤ twT k L A l S := by
    refine le_iSup_of_le (f := fun E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E} => E.1) ⟨E, inferInstance, inferInstance, ?_, ?_⟩ le_rfl
    · rw [← IsGalois.card_aut_eq_finrank, ← IsPGroup.iff_card]
      intro τ
      obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective A τ
      obtain ⟨a, ha⟩ := hl g
      exact ⟨a, by rw [← map_pow, hone _ ha]⟩
    · intro W hW hk hnot
      refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨fun a => Iff.rfl, fun a _ => by simp⟩, fun τ hτ => ?_⟩
      obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective A τ
      obtain ⟨O, hO⟩ := SpecializationValuationComparison.ext_ex (algebraMap E A) W
      haveI : IsAlgClosure E A := ⟨inferInstance, inferInstance⟩
      obtain ⟨n, hn⟩ := SpecializationValuationComparison.conj (L := E) (O.comap (g : A →+* A)) O (fun x => by
        rw [hO, ← hτ.1, ← hO]
        exact Iff.of_eq (congrArg (· ∈ O) (AlgEquiv.restrictNormal_commutes g E x).symm))
      have hk' : ∀ c : k, algebraMap L A (algebraMap k L c) ∈ O := fun c => (hO _).2 (hk c)
      have hst : ∀ a, (g * n.restrictScalars L) a ∈ O ↔ a ∈ O := hn
      have hres : ∀ a : O, IsLocalRing.residue O a = 0 ↔ O.valuation a.1 < 1 := fun a => by
        rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      have hgn : ∀ x : E, (g * n.restrictScalars L) x = algebraMap E A (AlgEquiv.restrictNormalHom E g x) := fun x => by
        rw [AlgEquiv.mul_apply, show n.restrictScalars L x = x from n.commutes x]
        exact (AlgEquiv.restrictNormal_commutes g E x).symm
      generalize g * n.restrictScalars L = g' at hst hgn
      obtain ⟨n', a1, a2⟩ := SpecializationValuationComparison.surj (L := E) O (IsLocalRing.residue O) ((IsLocalRing.residue O).comp ((g' : A →+* A).restrict O O fun x hx => (hst x).2 hx)) hres
        (fun a => (hres _).trans (SpecializationValuationComparison.lt_of (g' : A →+* A) hst _)) fun x hx => by
          rw [eq_comm, ← sub_eq_zero, RingHom.comp_apply, ← map_sub, hres]
          have := (SpecializationValuationComparison.lt_of _ hO _).2 (hτ.2 x ((hO x).1 hx))
          rw [map_sub, ← hgn] at this; exact this
      have hm := hi (g' * n'.restrictScalars L) O hk' (by
        rintro ⟨V, hV, e⟩
        exact hnot ⟨V, hV, e ▸ ValuationSubring.ext _ _ fun x => (hO _).symm⟩) (fun a => (hst _).trans (a1 a)) fun a ha => by
          have := a2 ⟨a, ha⟩ ((a1 a).2 ha)
          rw [← sub_eq_zero, RingHom.comp_apply, ← map_sub, hres] at this; exact this
      ext x
      have := hfix _ hm x
      rw [AlgEquiv.mul_apply, show n'.restrictScalars L x = x from n'.commutes x, hgn] at this
      exact this
  exact FixedPointSeriesCongruence.mem_open_subgroup_of_fixes_separable_fixedField U hU σ fun y hy => hσ y (hle hy)
theorem t1 (l : ℕ) [Fact l.Prime] (S : Set (HPlace k L))
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] (π : H →* (A ≃ₐ[L] A))
    (hop : ∀ x, IsOpen {h | π h x = x}) (hs : Function.Surjective π) (V : Subgroup H) [V.Normal]
    (hV : IsOpen (V : Set H)) (hl : ∀ g, ∃ a, g ^ l ^ a ∈ V)
    (hi : ∀ (h : H) (O : ValuationSubring A), (∀ c : k, algebraMap L A (algebraMap k L c) ∈ O) → ¬ twOverSet k L S A O →
      (∀ a, π h a ∈ O ↔ a ∈ O) → (∀ a ∈ O, O.valuation (π h a - a) < 1) → h ∈ V)
    (h : H) (hσ : ∀ x ∈ twT k L A l S, π h x = x) : h ∈ V := by
  haveI : (V.map π).Normal := Subgroup.Normal.map inferInstance π hs
  haveI := V.quotient_finite_of_isOpen hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : (V.map π).FiniteIndex := ⟨fun h0 => Subgroup.FiniteIndex.index_ne_zero (H := V)
    (Nat.eq_zero_of_zero_dvd (h0 ▸ V.index_map_dvd hs))⟩
  haveI : T2Space (A ≃ₐ[L] A) := krullTopology_t2
  have hc : IsClosed (V.map π : Set (A ≃ₐ[L] A)) := ((V.isClosed_of_isOpen hV).isCompact.image (cont π hop)).isClosed
  obtain ⟨v, hv, e⟩ := t0 l S (V.map π) (Subgroup.isOpen_of_isClosed_of_finiteIndex _ hc) (fun g => by
    obtain ⟨g, rfl⟩ := hs g
    obtain ⟨a, ha⟩ := hl g
    exact ⟨a, _, ha, map_pow _ _ _⟩) (fun σ O a b c d => by
    obtain ⟨g, rfl⟩ := hs σ
    exact ⟨g, hi g O a b c d, rfl⟩) (π h) hσ
  have h1 : π (v⁻¹ * h) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  have := hi (v⁻¹ * h) ⊤ (fun _ => trivial) (by
    rintro ⟨W, -, e⟩
    exact W.2.2 (e ▸ eq_top_iff.2 fun _ _ => trivial)) (fun _ => Iff.rfl) (fun a _ => by simp [h1])
  simpa using V.mul_mem hv this
end PadicSections.G.FunctionFieldLanglands.SpecializationFixedPointsVariant
