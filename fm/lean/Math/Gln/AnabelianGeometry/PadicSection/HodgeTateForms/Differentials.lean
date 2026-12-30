import Gln.AnabelianGeometry.SectionConjecture.Statement.FunctionFields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ KaehlerDifferential
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

variable {κ R : Type} [Field κ] [Field R] [Algebra κ R]

theorem derivation_eq_zero_of_isSeparable {M : Type} [AddCommGroup M] [Module κ M] [Module R M]
    (d : Derivation κ R M) {s : Set R} [Algebra.IsSeparable (IntermediateField.adjoin κ s) R]
    (h : ∀ x ∈ s, d x = 0) (f : R) : d f = 0 := by
  have h₀ (x : R) (hx : x ∈ IntermediateField.adjoin κ s) : d x = 0 := by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap x => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | inv x _ hx => simp [d.leibniz_inv, hx]
    | mul x y _ _ hx hy => simp [hx, hy]
  let d' : Derivation (IntermediateField.adjoin κ s) R M :=
    .mk' { toFun := d, map_add' := map_add d, map_smul' a x := by
            simp [IntermediateField.smul_def, h₀ a a.2] } d.leibniz
  have := Algebra.FormallyUnramified.of_isSeparable (IntermediateField.adjoin κ s) R
  change d' f = 0
  rw [← d'.liftKaehlerDifferential_comp_D, Subsingleton.elim (D _ R f) 0, map_zero]

theorem smul_D_eq_zero {d : Derivation κ R R} {t a : R} (ht : d t = 1) : a • D κ R t = 0 ↔ a = 0 :=
  ⟨fun h => by simpa [ht] using congrArg d.liftKaehlerDifferential h, fun h => by rw [h, zero_smul]⟩

theorem mem_regular_of_forall_eq {ω : Ω[R⁄κ]}
    (h : ∀ P : ValuationSubring R, IsPlace κ P → ∃ a ∈ P, ∃ b ∈ P, ω = a • D κ R b) : ω ∈ regular κ R := by
  simp only [regular, Submodule.mem_iInf]
  exact fun P hP => Submodule.subset_span (h P hP)

variable [IsAlgClosed κ]

theorem exists_span_differential (hR : IsCurve κ R) : ∃ η : Ω[R⁄κ], ∀ ω, ∃ a : R, a • η = ω := by
  obtain ⟨t, -, _⟩ := hR.finite
  have : Algebra.EssFiniteType κ κ⟮t⟯ := IntermediateField.essFiniteType_iff.2
    (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton t))
  have := Algebra.EssFiniteType.comp κ κ⟮t⟯ R
  have : Algebra.IsAlgebraic (Algebra.adjoin κ {t}) R := .trans _ κ⟮t⟯ _
  obtain ⟨s, hs, _⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField κ R
  have hcard : s.card ≤ 1 := by
    simpa using hs.cardinalMk_eq_trdeg.trans_le (Algebra.IsAlgebraic.trdeg_le_cardinalMk κ {t})
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.1 hcard
  refine ⟨D κ R x, (Submodule.span_singleton_eq_top_iff R _).1 ?_⟩
  rw [eq_top_iff, ← span_range_derivation, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  refine (Submodule.Quotient.mk_eq_zero _).1 <| derivation_eq_zero_of_isSeparable
    ((R ∙ D κ R x).mkQ.compDer (D κ R)) (s := s) (fun y hy => ?_) f
  rw [Finset.mem_singleton.1 (hx hy)]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)

theorem liftKaehlerDifferential_smul_D (hR : IsCurve κ R) {d : Derivation κ R R} {t : R} (ht : d t = 1)
    (ω : Ω[R⁄κ]) : d.liftKaehlerDifferential ω • D κ R t = ω := by
  obtain ⟨η, hη⟩ := exists_span_differential hR
  obtain ⟨a, rfl⟩ := hη ω
  obtain ⟨b, hb⟩ := hη (D κ R t)
  rw [← d.liftKaehlerDifferential_comp_D, ← hb, map_smul, smul_eq_mul] at ht
  rw [← hb, map_smul, smul_smul, smul_eq_mul, mul_assoc, mul_comm _ b, ht, mul_one]

theorem smul_D_eq_D (hR : IsCurve κ R) {d : Derivation κ R R} {t f a : R} (ht : d t = 1) (hf : d f = a) :
    a • D κ R t = D κ R f := by
  simpa [hf] using liftKaehlerDifferential_smul_D hR ht (D κ R f)

theorem exists_smul_D_eq (hR : IsCurve κ R) {d : Derivation κ R R} {t : R} (ht : d t = 1) (ω : Ω[R⁄κ]) :
    ∃ a : R, a • D κ R t = ω :=
  ⟨_, liftKaehlerDifferential_smul_D hR ht ω⟩

variable (κ) in
theorem exists_derivation_of_surjective (p : ℕ) [Fact p.Prime] [CharP κ p] {A : Type} [CommRing A]
    (r : A →+* R) (hr : Function.Surjective r) (d : A → A) (hadd : ∀ a b, d (a + b) = d a + d b)
    (hmul : ∀ a b, d (a * b) = a * d b + b * d a) (hd : ∀ a, r a = 0 → r (d a) = 0) :
    ∃ δ : Derivation κ R R, ∀ a, δ (r a) = r (d a) := by
  have : CharP R p := charP_of_injective_algebraMap (algebraMap κ R).injective p
  obtain ⟨δ, hδ⟩ : ∃ δ : Derivation ℤ R R, ∀ a, δ (r a) = r (d a) :=
    ⟨_, Derivation.liftOfSurjective_apply (f := r.toIntAlgHom)
      (d := .mk' (AddMonoidHom.mk' d hadd).toIntLinearMap hmul) hr hd⟩
  refine ⟨.mk' { toFun := δ, map_add' := map_add δ, map_smul' := fun a x => ?_ } δ.leibniz, hδ⟩
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos
  simp [Algebra.smul_def]

end MainClauses.AnabelianReciprocity.PadicSection.Forms
