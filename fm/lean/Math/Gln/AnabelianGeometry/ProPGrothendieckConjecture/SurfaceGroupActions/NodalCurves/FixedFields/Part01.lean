import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FixedFields.RamificationIndex

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem finsum_indicator_one_eq_ncard₂ {X : Type} {S : Set X} (hS : S.Finite) :
    (Function.support fun x => if x ∈ S then (1 : ℤ) else 0).Finite ∧ ∑ᶠ x, (if x ∈ S then (1 : ℤ) else 0) = S.ncard := by
  have h : (Function.support fun x => if x ∈ S then (1 : ℤ) else 0) ⊆ hS.toFinset := fun x hx => by
    by_contra hn
    exact hx (if_neg (by simpa using hn))
  refine ⟨hS.toFinset.finite_toSet.subset h, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h, Set.ncard_eq_toFinset_card S hS,
    Finset.sum_congr rfl fun x hx => if_pos (hS.mem_toFinset.1 hx)]
  simp

theorem exists_quotient_riemannHurwitz {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M L : CoordinatisedFunctionField k} {D : Subgroup (M.F ≃ₐ[RatFunc k] M.F)}
    (i : L.F →ₐ[RatFunc k] M.F) (h : ∀ f, f ∈ i.range ↔ ∀ γ ∈ D, γ f = f) {S : Set M.FunctionFieldPlace} (hS : S.Finite)
    (h1 : ∀ (γ : D) (P Q : M.FunctionFieldPlace), (∀ f, γ.1 f ∈ Q.1 ↔ f ∈ P.1) → P ∈ S → Q ∈ S)
    (h2 : ∀ (γ : D) (P : M.FunctionFieldPlace), (∀ f, γ.1 f ∈ P.1 ↔ f ∈ P.1) → γ = 1 ∨ P ∈ S) :
    ∃ q : M.FunctionFieldPlace → L.FunctionFieldPlace, IsFixedFieldWithPlaceMap M D L i q ∧
      2 * (gen k M.F : ℤ) - 2 + S.ncard = Nat.card D * (2 * gen k L.F - 2 + (q '' S).ncard) := by
  letI := i.toRingHom.toAlgebra
  obtain ⟨_, _, _⟩ := quotientGenus_tower i
  obtain ⟨_, φ, hφ⟩ := isGalois_of_range_eq_fixedField i h
  choose q hq using (fund (k := k) (F := L.F) M.F).1
  have hm : ∀ (P : M.FunctionFieldPlace) f, f ∈ (q P).1 ↔ i f ∈ P.1 := fun P f => by rw [← hq P]; rfl
  have ho : ∀ P Q : M.FunctionFieldPlace, q P = q Q ↔ ∃ γ : D, ∀ f, γ.1 f ∈ Q.1 ↔ f ∈ P.1 := fun P Q => by
    constructor
    · intro e
      obtain ⟨δ, hδ⟩ := valuationSubring_conj_of_isGalois (L := L.F) P.1 Q.1 fun x => (hm P x).symm.trans (e ▸ hm Q x)
      exact ⟨φ.symm δ, fun f => by rw [← hφ, MulEquiv.apply_symm_apply]; exact (hδ f).symm⟩
    · rintro ⟨γ, hγ⟩
      refine Subtype.ext (ValuationSubring.ext _ _ fun f => ?_)
      rw [hm, hm, ← hγ, (h (i f)).1 ⟨f, rfl⟩ γ.1 γ.2]
  refine ⟨q, ⟨h, hm, fun R => ?_, ho⟩, ?_⟩
  · obtain ⟨P, hP⟩ := exists_place_comap_eq₃ M.F R
    exact ⟨P, Subtype.ext ((hq P).symm.trans hP)⟩
  let e : M.FunctionFieldPlace → ℤ := fun P => (Nat.card {γ : D // ∀ g, γ.1 g ∈ P.1 ↔ g ∈ P.1} : ℤ)
  have he : ∀ (P : M.FunctionFieldPlace) (R : L.FunctionFieldPlace) (t : L.F), P.1.comap (algebraMap L.F M.F) = R.1 → IsUnif R t →
      e P = ord P (algebraMap L.F M.F t) := fun P R t hc ht => by
    have := ord_map_eq_card_stabilizer_mul i h (P := P) (R := R) (fun f => by rw [← hc]; rfl) t
    rw [ord_unif R ht, mul_one] at this
    exact this.symm
  obtain ⟨a1, a2⟩ := finsum_indicator_one_eq_ncard₂ hS
  obtain ⟨b1, b2⟩ := finsum_indicator_one_eq_ncard₂ (hS.image q)
  obtain ⟨-, c2⟩ := finsum_pullback_eq_finrank_mul q hq e he _ b1
  obtain ⟨d1, d2⟩ := rh (k := k) (F := L.F) M.F e he
  have hn : Nat.card D = Module.finrank L.F M.F := (Nat.card_congr φ.toEquiv).trans (IsGalois.card_aut_eq_finrank _ _)
  have key : ∀ P : M.FunctionFieldPlace, e P * (if q P ∈ q '' S then (1 : ℤ) else 0) = (e P - 1) + if P ∈ S then (1 : ℤ) else 0 := fun P => by
    by_cases hP : P ∈ S
    · rw [if_pos hP, if_pos (Set.mem_image_of_mem q hP)]; ring
    · have e1 : e P = 1 := by
        have : Nat.card {γ : D // ∀ g, γ.1 g ∈ P.1 ↔ g ∈ P.1} = 1 := Nat.card_eq_one_iff_exists.2
          ⟨⟨1, fun _ => Iff.rfl⟩, fun γ => Subtype.ext ((h2 γ.1 P γ.2).resolve_right hP)⟩
        simp only [e, this, Nat.cast_one]
      have e2 : q P ∉ q '' S := by
        rintro ⟨Q, hQ, hQP⟩
        obtain ⟨γ, hγ⟩ := (ho Q P).1 hQP
        exact hP (h1 γ Q P hγ hQ)
      rw [if_neg hP, if_neg e2, e1]; ring
  rw [finsum_congr key, finsum_add_distrib d1 a1, a2, b2] at c2
  rw [hn]
  linarith

theorem loc_one : QuotientCurveGenusFormula := by
  intro k _ _ _ M D S hS h1 h2
  let L : CoordinatisedFunctionField k := { F := IntermediateField.fixedField D }
  obtain ⟨q, hq⟩ := exists_quotient_riemannHurwitz (L := L) (IntermediateField.fixedField D).val (fun f => by
    rw [← IntermediateField.mem_fixedField_iff]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hf => ⟨⟨f, hf⟩, rfl⟩⟩) hS h1 h2
  exact ⟨L, _, q, hq⟩
end ProPGrothendieck.NodalCurveReduction
