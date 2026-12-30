import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
theorem exists_valuationSubring_comap_eq₄ {K L : Type} [Field K] [Field L] (f : K →+* L) (A : ValuationSubring K) : ∃ B : ValuationSubring L, B.comap f = A := by
  obtain ⟨B, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (R := A) (f.comp A.subtype)
  refine ⟨B, ?_⟩
  ext x
  refine ⟨fun hx => ?_, fun hx => h ⟨x, hx⟩⟩
  by_contra hn
  have h0 : x ≠ 0 := by rintro rfl; exact hn A.zero_mem
  have hi : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hn
  have hu : IsUnit (((f.comp A.subtype).codRestrict B.toSubring h) ⟨x⁻¹, hi⟩) := by
    refine IsUnit.of_mul_eq_one ⟨f x, hx⟩ (Subtype.ext ?_)
    show f x⁻¹ * f x = 1
    rw [← map_mul, inv_mul_cancel₀ h0, map_one]
  obtain ⟨y, hy⟩ := (hl.map_nonunit _ hu).exists_right_inv
  have : x⁻¹ * (y : K) = 1 := congrArg Subtype.val hy
  have : x = y := by field_simp at this; exact this.symm
  exact hn (this ▸ y.2)
theorem genus_formula_card_places_over_branch {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    {F' : Type} [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
    [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']
    {β : Type} [Fintype β] (ι : β → Place k F) (hι : Function.Injective ι)
    (hu : ∀ (V' : Place k F') (V : Place k F) (t : F), V'.1.comap (algebraMap F F') = V.1 → IsUnif V t → V ∉ Set.range ι → IsUnif V' (algebraMap F F' t)) :
    2 * (FunctionFieldAdelesRiemannRoch.gen k F' : ℤ) - 2 = Module.finrank F F' * (2 * (FunctionFieldAdelesRiemannRoch.gen k F : ℤ) - 2) +
      ∑ b, ((Module.finrank F F' : ℤ) - Nat.card {V' : Place k F' // V'.1.comap (algebraMap F F') = (ι b).1}) := by
  classical
  choose u hu' using fun V : Place k F => exists_isUnif_thm V
  obtain ⟨hb, hf⟩ := FunctionFieldAdelesRiemannRoch.fund (k := k) (F := F) F'
  choose π hπ using hb
  have hπ' : ∀ V' V, V'.1.comap (algebraMap F F') = V.1 ↔ π V' = V := fun V' V => by rw [hπ]; exact Subtype.val_inj
  let e : Place k F' → ℤ := fun V' => FunctionFieldAdelesRiemannRoch.ord V' (algebraMap F F' (u (π V')))
  have he : ∀ (V' : Place k F') (V : Place k F) (t : F), V'.1.comap (algebraMap F F') = V.1 → IsUnif V t → e V' = FunctionFieldAdelesRiemannRoch.ord V' (algebraMap F F' t) := by
    intro V' V t h ht
    have := (hπ' _ _).1 h
    subst this
    show FunctionFieldAdelesRiemannRoch.ord V' _ = _
    rw [FunctionFieldAdelesRiemannRoch.ord_algebraMap_eq_ramification_mul h ht, FunctionFieldAdelesRiemannRoch.ord_unif _ (hu' _), mul_one]
  rw [(FunctionFieldAdelesRiemannRoch.rh (k := k) (F := F) F' e he).2]
  congr 1
  let T : β → Finset (Place k F') := fun b => (hf (ι b) _ (hu' _)).1.toFinset
  have hT : ∀ b V', V' ∈ T b ↔ π V' = ι b := fun b V' => by simp [T, hπ']
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.biUnion T), Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have h1 := (hf (ι b) _ (hu' _)).2.2
    rw [finsum_mem_eq_finite_toFinset_sum _ (hf (ι b) _ (hu' _)).1] at h1
    rw [Finset.sum_sub_distrib, ← h1]
    congr 1
    · exact Finset.sum_congr rfl fun V' hV => he _ _ _ ((hπ' _ _).2 ((hT _ _).1 hV)) (hu' _)
    · have := Nat.card_eq_card_finite_toFinset (hf (ι b) _ (hu' _)).1
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact congrArg Nat.cast this.symm
  · intro b _ b' _ hbb
    refine Finset.disjoint_left.2 fun V' h1 h2 => hbb (hι ?_)
    rw [← (hT _ _).1 h1, (hT _ _).1 h2]
  · intro V' hV
    by_contra hn
    apply hV
    have : π V' ∉ Set.range ι := by
      rintro ⟨b, hb⟩
      exact hn (by simpa using ⟨b, (hT _ _).2 hb.symm⟩)
    show FunctionFieldAdelesRiemannRoch.ord V' _ - 1 = 0
    rw [FunctionFieldAdelesRiemannRoch.ord_unif _ (hu V' _ _ (hπ V') (hu' _) this), sub_self]
theorem exists_coset_reps_sum_eq_sum_index_mul {Q A ι : Type} [Group A] [Finite A] [Fintype ι] (q : Q → A) (hq : Function.Surjective q) (H : ι → Subgroup A) :
    ∃ (n : ℕ) (f : Fin n → Q) (v : Fin n → ι), (∀ f' v', ∃! i, v i = v' ∧ (q (f i))⁻¹ * q f' ∈ H v') ∧
      ∀ γ : ι → ℤ, ∑ i, γ (v i) = ∑ w, ((H w).index : ℤ) * γ w := by
  classical
  letI : ∀ w, Fintype (A ⧸ H w) := fun w => Fintype.ofFinite _
  let E := Fintype.equivFin (Σ w, A ⧸ H w)
  choose r hr using hq
  refine ⟨_, fun i => r (E.symm i).2.out, fun i => (E.symm i).1, fun f' v' => ?_, fun γ => ?_⟩
  · refine ⟨E ⟨v', (q f' : A ⧸ H v')⟩, ?_, ?_⟩
    · show (fun z : (Σ w, A ⧸ H w) => z.1 = v' ∧ (q (r z.2.out))⁻¹ * q f' ∈ H v') (E.symm (E _))
      rw [E.symm_apply_apply]
      refine ⟨rfl, ?_⟩
      rw [hr, ← QuotientGroup.eq, QuotientGroup.out_eq']
    · intro i hi
      obtain ⟨⟨w, z⟩, rfl⟩ := E.surjective i
      change (fun z : (Σ w, A ⧸ H w) => z.1 = v' ∧ (q (r z.2.out))⁻¹ * q f' ∈ H v') (E.symm (E _)) at hi
      rw [E.symm_apply_apply] at hi
      obtain ⟨rfl, h⟩ := hi
      rw [hr, ← QuotientGroup.eq, QuotientGroup.out_eq'] at h
      dsimp only at h ⊢
      rw [h]
  · rw [E.symm.sum_comp (fun z : (Σ w, A ⧸ H w) => γ z.1), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [Subgroup.index, Nat.card_eq_fintype_card]
theorem range_index_mul_card_classes_eq_index {G A P : Type} [Group G] [Group A] (φ : G →* A) (Y : Subgroup A) (hY : Y ≤ φ.range) (c : G → P) (hc : Function.Surjective c)
    (h : ∀ s s', c s = c s' ↔ (φ s)⁻¹ * φ s' ∈ Y) : φ.range.index * Nat.card P = Y.index := by
  have e : G ⧸ Y.comap φ ≃ P := (Quotient.congrRight fun s s' => by
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_comap, map_mul, map_inv, ← h]; rfl).trans (Setoid.quotientKerEquivOfSurjective c hc)
  rw [← Nat.card_congr e, ← Subgroup.index, Subgroup.index_comap, mul_comm, Subgroup.relIndex_mul_index hY]
end ProPGrothendieck.PadicSimpsonCocycles
