import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Valuations

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Domination
open Polynomial

variable {Ω : Type} [Field Ω]

theorem inv_mem_of_unit {V : ValuationSubring Ω} {a : Ω} (h : V.valuation a = 1) : a⁻¹ ∈ V := by
  simp [← V.valuation_le_one_iff, h]

theorem ne_zero_of_unit {V : ValuationSubring Ω} {a : Ω} (h : V.valuation a = 1) : a ≠ 0 := by
  rintro rfl
  simp at h

theorem lt_one_iff (V : ValuationSubring Ω) {a : Ω} : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V :=
  V.mem_nonunits_iff_or

theorem mul_lt_one {V : ValuationSubring Ω} {a b : Ω} (ha : a ∈ V) (hb : V.valuation b < 1) :
    V.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff a).2 ha)).trans_lt hb

theorem aeval_mem {K : Type} [Field K] [Algebra K Ω] {W : ValuationSubring Ω} {t : Ω}
    (hW : ∀ c, algebraMap K Ω c ∈ W) (ht : t ∈ W) (p : K[X]) : aeval t p ∈ W := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => Algebra.smul_def (p.coeff i) (t ^ i) ▸ mul_mem (hW _) (pow_mem ht i)

theorem mem_of_isIntegral {A : Type} [CommRing A] [Algebra A Ω] {V : ValuationSubring Ω} {f : Ω}
    (hf : IsIntegral A f) (h : ∀ a, algebraMap A Ω a ∈ V) : f ∈ V := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 <| show IsIntegral V f from
    hf.map_of_comp_eq ((algebraMap A Ω).codRestrict V h) (RingHom.id Ω) rfl
  exact y.2

theorem exists_le (A : Subring Ω) {V X : ValuationSubring Ω} (hV : ∀ a ∈ A, a ∈ V)
    (hX : ∀ a ∈ A, a ∈ X) (hA : ∀ a ∈ A, V.valuation a = 1 → a⁻¹ ∈ X) :
    ∃ V' ≤ X, ∀ a ∈ A, a ∈ V' ∧ (V.valuation a < 1 ↔ V'.valuation a < 1) := by
  let ι : A →+* V := A.subtype.codRestrict V fun a => hV a a.2
  obtain ⟨V', le, h⟩ := exists_valuationSubring_le (R := X) A.subtype
    ((IsLocalRing.maximalIdeal V).comap ι) (fun a => hX a a.2) fun a ha =>
      (V.valuation_lt_one_iff (ι a)).2 <| (V.valuation_le_one _).lt_of_ne fun hu =>
        ((lt_one_iff X).1 ha).resolve_left (ne_zero_of_unit hu) (hA a a.2 hu)
  exact ⟨V', le, fun a ha => (h ⟨a, ha⟩).imp_right fun e =>
    (e.trans (V.valuation_lt_one_iff (ι ⟨a, ha⟩))).symm⟩

theorem exists_le_of_subfield (F : Subfield Ω) {V X : ValuationSubring Ω}
    (h : ∀ a ∈ F, a ∈ V → a ∈ X) : ∃ V' ≤ X, ∀ a ∈ F, a ∈ V ↔ a ∈ V' := by
  obtain ⟨V', hX, hV⟩ := exists_le (F.toSubring ⊓ V.toSubring) (V := V) (X := X) (fun _ h => h.2)
    (fun a ha => h a ha.1 ha.2) fun a ha hu => h _ (F.inv_mem ha.1) (inv_mem_of_unit hu)
  refine ⟨V', hX, fun a ha => ⟨fun h => (hV a ⟨ha, h⟩).1, fun h => by_contra fun hn => ?_⟩⟩
  have hi := V.inv_mem_nonunits_iff.2 (.inr hn)
  exact (V'.inv_mem_nonunits_iff.1 ((hV _ ⟨F.inv_mem ha, V.nonunits_subset hi⟩).2.1 hi)).elim
    (fun h => hn (h ▸ V.zero_mem)) (· h)

theorem coeff_minpoly_mem {F : Type} [Field F] [Algebra F Ω] (V : ValuationSubring Ω) {f : Ω}
    (h : ∀ V' : ValuationSubring Ω,
      (V.valuation.comap (algebraMap F Ω)).IsEquiv (V'.valuation.comap (algebraMap F Ω)) → f ∈ V')
    (i : ℕ) : algebraMap F Ω ((minpoly F f).coeff i) ∈ V := by
  let A := V.comap (algebraMap F Ω)
  have hf : IsIntegral A f := by_contra fun hn => by
    have : IsIntegrallyClosedIn (integralClosure A Ω).toSubring Ω :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure A Ω) Ω)
    obtain ⟨X, hX, hf⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure A Ω).toSubring) hn
    obtain ⟨V', hle, hV⟩ := exists_le_of_subfield (algebraMap F Ω).fieldRange (V := V) (X := X) <| by
      rintro _ ⟨a, rfl⟩ ha
      exact hX ((integralClosure A Ω).algebraMap_mem ⟨a, ha⟩)
    refine hf (hle (h V' (Valuation.isEquiv_iff_val_le_one.2 fun {a} => ?_)))
    simpa only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff] using hV _ ⟨a, rfl⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hf, coeff_map]
  exact ((minpoly A f).coeff i).2

theorem mem_of_coeff_minpoly_mem {F : Type} [Field F] [Algebra F Ω] {V : ValuationSubring Ω} {f : Ω}
    (hf : IsIntegral F f) (h : ∀ i, algebraMap F Ω ((minpoly F f).coeff i) ∈ V) : f ∈ V := by
  let A := V.comap (algebraMap F Ω)
  obtain ⟨p, hp, -, hm⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap A F)
    ((lifts_iff_coeff_lifts (minpoly F f)).2 fun i => ⟨⟨_, h i⟩, rfl⟩) (minpoly.monic hf)
  refine mem_of_isIntegral (A := A) ⟨p, hm, ?_⟩ fun a => a.2
  rw [← aeval_def, ← aeval_map_algebraMap F, hp, minpoly.aeval]

def fractions {A B : Subring Ω} (h : A ≤ B) (V : ValuationSubring Ω) : Subring Ω where
  carrier := {x | ∃ a ∈ A, V.valuation a = 1 ∧ a * x ∈ B}
  zero_mem' := ⟨1, A.one_mem, map_one _, by simp⟩
  one_mem' := ⟨1, A.one_mem, map_one _, by simp⟩
  add_mem' := fun {x y} ⟨a, ha, u, hx⟩ ⟨b, hb, v, hy⟩ => ⟨a * b, mul_mem ha hb, by simp [u, v],
    (by ring : b * (a * x) + a * (b * y) = a * b * (x + y)) ▸
      add_mem (mul_mem (h hb) hx) (mul_mem (h ha) hy)⟩
  mul_mem' := fun {x y} ⟨a, ha, u, hx⟩ ⟨b, hb, v, hy⟩ => ⟨a * b, mul_mem ha hb, by simp [u, v],
    mul_mul_mul_comm a x b y ▸ mul_mem hx hy⟩
  neg_mem' := fun ⟨a, ha, u, hx⟩ => ⟨a, ha, u, by simpa using hx⟩

theorem le_fractions {A B : Subring Ω} (h : A ≤ B) (V : ValuationSubring Ω) : B ≤ fractions h V :=
  fun _ hx => ⟨1, A.one_mem, map_one _, by rwa [one_mul]⟩

theorem exists_denominator (A : Subring Ω) (E : Set Ω) {V : ValuationSubring Ω} (hV : ∀ a ∈ A, a ∈ V)
    {f : Ω} (h : ∀ X V' : ValuationSubring Ω, V' ≤ X → E ⊆ X →
      (∀ a ∈ A, a ∈ V' ∧ (V.valuation a < 1 ↔ V'.valuation a < 1)) → f ∈ X) :
    ∃ b ∈ A, V.valuation b = 1 ∧ ∀ X : ValuationSubring Ω, (∀ a ∈ A, a ∈ X) → E ⊆ X → b * f ∈ X := by
  let B := A ⊔ Subring.closure (insert f⁻¹ E)
  have hAB : A ≤ B := le_sup_left
  have hE : insert f⁻¹ E ⊆ fractions hAB V := fun x hx =>
    le_fractions hAB V ((le_sup_right : _ ≤ B) (Subring.subset_closure hx))
  obtain ⟨b, hb, hu, hbf⟩ : f ∈ fractions hAB V := by_contra fun hn => by
    have h0 : f ≠ 0 := fun h => hn (h ▸ zero_mem _)
    obtain ⟨X, hX, hI⟩ := Ideal.image_subset_nonunits_valuationSubring
      (Ideal.span {(⟨f⁻¹, hE (.inl rfl)⟩ : fractions hAB V)}) fun ht => by
        obtain ⟨y, hy⟩ := (Ideal.span_singleton_eq_top.1 ht).exists_right_inv
        exact hn ((inv_mul_eq_one₀ h0).1 (congrArg Subtype.val hy) ▸ y.2)
    obtain ⟨V', hle, hV'⟩ := exists_le A hV (fun a ha => hX (le_fractions hAB V (hAB ha)))
      fun a ha u => hX ⟨a, ha, u, by simp [ne_zero_of_unit u]⟩
    exact (X.inv_mem_nonunits_iff.1 (hI ⟨_, Ideal.subset_span rfl, rfl⟩)).resolve_left h0
      (h X V' hle (fun x hx => hX (hE (.inr hx))) hV')
  refine ⟨b, hb, hu, fun X hA hE => (X.mem_or_inv_mem f).elim (mul_mem (hA b hb)) fun hf => ?_⟩
  exact (sup_le hA (Subring.closure_le.2 (Set.insert_subset hf hE)) : B ≤ X.toSubring) hbf

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Domination
