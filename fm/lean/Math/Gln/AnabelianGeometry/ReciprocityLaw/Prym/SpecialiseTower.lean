import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SpecialiseDefs
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SpecialiseKummer
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Kummer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part30
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part09

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise
open IntermediateField Polynomial Kummer
open ProPGrothendieck (Cv Ge IsPlaceTrivialOnConstants)

namespace Tower
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {A : ValuationSubring κ}
  {R : ValuationSubring Ω} {L L' : IntermediateField κ Ω} {y : Ω}

variable (A R) in
structure IsGoodCover (L L' : IntermediateField κ Ω) : Prop where
  le : L ≤ L'
  curve : Cv L' ∅
  good : IsGoodReduction A (R.comap (algebraMap L' Ω))
  unique : ∀ R' : ValuationSubring Ω, (∀ z ∈ L, z ∈ R' ↔ z ∈ R) → ∀ z ∈ L', z ∈ R' ↔ z ∈ R

def IsUnramified (L : IntermediateField κ Ω) (y : Ω) : Prop :=
  ∀ V, IsPlaceTrivialOnConstants κ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → s y = y

theorem IsUnramified.mono (h : IsUnramified L y) (hle : L ≤ L') : IsUnramified L' y := fun V hV s =>
  h V hV (.ofRingEquiv (f := s.toRingEquiv) fun z => s.commutes ⟨z, hle z.2⟩)

variable [IsAlgClosed Ω]

abbrev completeCurve (hL : Cv L ∅) : FieldCurve κ :=
  ⟨Ω, L, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, ∅, Set.finite_empty⟩

variable [IsAlgClosed κ]

theorem isGeometricField (hL : Cv L ∅) :
    Reduction.IsGeometricField (completeCurve hL) κ (algebraMap L Ω) := by
  have h : Set.range (algebraMap κ Ω) = {x | IsAlgebraic κ x} := Set.ext fun x =>
    ⟨fun ⟨c, hc⟩ => hc ▸ isAlgebraic_algebraMap c, fun hx =>
      hx.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := κ) (IsAlgClosed.splits _)⟩
  refine ⟨h, le_antisymm ?_ (Subfield.closure_le.2 ?_)⟩
  · rintro _ ⟨z, rfl⟩
    exact Subfield.subset_closure (.inl z.2)
  · rintro z (hz | hz)
    · exact ⟨⟨z, hz⟩, rfl⟩
    · obtain ⟨c, rfl⟩ := h.ge hz
      exact ⟨algebraMap κ L c, rfl⟩

variable [CharZero κ] (hA : PadicSections.V.ClosedRk1 κ A)
include hA

theorem IsGoodCover.exists_mem_of_prime (h : IsGoodCover A R L L') {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hunit : R.valuation ℓ = 1) (hy : y ^ ℓ ∈ L') (hunr : IsUnramified L' y) :
    ∃ L'' ≥ L', IsGoodCover A R L L'' ∧ y ∈ L'' := by
  by_cases hmem : y ∈ L'
  · exact ⟨L', le_rfl, h, hmem⟩
  have := h.curve.2.2.2.1
  let f : L' := ⟨_, hy⟩
  have hy0 : y ≠ 0 := fun h0 => hmem (h0 ▸ zero_mem _)
  have hirr : Irreducible (X ^ ℓ - C f) := X_pow_sub_C_irreducible_of_prime hℓ fun b hb => by
    have hb : b.1 ^ ℓ = y ^ ℓ := congrArg Subtype.val hb
    have hroot : IsAlgebraic κ (y / b) :=
      .of_pow hℓ.pos (by rw [div_pow, hb, div_self (pow_ne_zero _ hy0)]; exact isAlgebraic_one)
    obtain ⟨c, hc⟩ := (isGeometricField h.curve).constants.ge hroot
    rw [← div_mul_cancel₀ y (ne_zero_pow hℓ.ne_zero (hb ▸ pow_ne_zero ℓ hy0) : b.1 ≠ 0), ← hc] at hmem
    exact hmem (mul_mem (L'.algebraMap_mem c) b.2)
  have hint : IsIntegral L' y := Algebra.IsIntegral.isIntegral y
  have hdeg : Module.finrank L' L'⟮y⟯ = ℓ := by
    rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr (by simp [f])
      (monic_X_pow_sub_C _ hℓ.ne_zero), natDegree_X_pow_sub_C]
  have hf : f ≠ 0 := fun h0 => pow_ne_zero ℓ hy0 (congrArg Subtype.val h0)
  obtain ⟨B, hB, hunique⟩ := h.good.exists_extension (F' := L'⟮y⟯) (y := AdjoinSimple.gen L' y) hA hℓ
    ((ProPGrothendieck.SurfaceActionWeightCriterion.valuation_map_eq_one_iff (e := algebraMap L' Ω) (V := R) (fun _ => Iff.rfl) _).1 (by simpa using hunit))
    hf (Subtype.ext rfl) (adjoin.powerBasis hint).adjoin_gen_eq_top hdeg
    ((Reduction.Kummer.inertia_fixes_iff (isGeometricField h.curve) (y := y) hℓ.ne_zero hf rfl).1 hunr)
  obtain rfl := hunique (R.comap (algebraMap L'⟮y⟯ Ω)) fun _ => Iff.rfl
  have hle : L' ≤ L'⟮y⟯.restrictScalars κ := fun z hz => L'⟮y⟯.algebraMap_mem ⟨z, hz⟩
  refine ⟨_, hle, ⟨h.le.trans hle, ProPGrothendieck.AbsoluteGenusZero.cv_of_isOpen_fixing h.curve hle ?_, hB, fun R' hR' z hz => ?_⟩,
    mem_adjoin_simple_self L' y⟩
  · have := adjoin.finiteDimensional hint
    convert L'⟮y⟯.fixingSubgroup_isOpen.preimage (continuous_subtype_val (p := (· ∈ Ge L'))) using 1
    exact Set.ext fun s => (IntermediateField.mem_fixingSubgroup_iff L'⟮y⟯ s.1).symm
  · exact SetLike.ext_iff.1 (hunique (R'.comap (algebraMap L'⟮y⟯ Ω)) fun a => h.unique R' hR' a a.2)
      ⟨z, hz⟩

theorem IsGoodCover.exists_mem (h : IsGoodCover A R L L') {n : ℕ} (hunit : R.valuation n = 1)
    (hy : y ^ n ∈ L') (hunr : IsUnramified L' y) : ∃ L'' ≥ L', IsGoodCover A R L L'' ∧ y ∈ L'' := by
  induction n using induction_on_primes generalizing y with
  | zero => simp at hunit
  | one => exact ⟨L', le_rfl, h, by simpa using hy⟩
  | prime_mul ℓ n hℓ ih =>
    have hle (m : ℕ) := (R.valuation_le_one_iff _).2 (natCast_mem R m)
    rw [Nat.cast_mul, map_mul] at hunit
    obtain ⟨L₁, hle₁, h₁, hy₁⟩ := ih (y := y ^ ℓ)
      (eq_one_of_one_le_mul_right (hle ℓ) (hle n) hunit.ge) (by rwa [← pow_mul])
      fun V hV s hs => by rw [map_pow, hunr V hV s hs]
    obtain ⟨L₂, hle₂, h₂⟩ := h₁.exists_mem_of_prime hA hℓ
      (eq_one_of_one_le_mul_left (hle ℓ) (hle n) hunit.ge) hy₁ (hunr.mono hle₁)
    exact ⟨L₂, hle₁.trans hle₂, h₂⟩

theorem IsGoodCover.exists_abelian (h : IsGoodCover A R L L') {n : ℕ} (hunit : R.valuation n = 1)
    (N : Subgroup (Ge L')) (hopen : IsOpen (N : Set (Ge L')))
    (hcomm : ∀ a b, a * b * a⁻¹ * b⁻¹ ∈ N) (hpow : ∀ a, a ^ n ∈ N)
    (hunr : ∀ V, IsPlaceTrivialOnConstants κ V → ∀ s : Ge L', (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ N) :
    ∃ L'' ≥ L', IsGoodCover A R L L'' ∧ ∀ s : Ge L', (∀ z ∈ L'', s.1 z = z) → s ∈ N := by
  classical
  have := h.curve.2.2.2.1
  have := ProPGrothendieck.compactSpace_Ge L'
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  have : N.Normal := ⟨fun a ha b => by simpa using mul_mem (hcomm b a) ha⟩
  have := N.quotient_finite_of_isOpen hopen
  let := Fintype.ofFinite (Ge L' ⧸ N)
  let : CommGroup (Ge L' ⧸ N) :=
    { mul_comm := QuotientGroup.mk_surjective.forall₂.2 fun a b =>
        QuotientGroup.eq.2 (by simpa [mul_assoc] using hcomm b⁻¹ a⁻¹) }
  suffices ∀ S : Finset (Ge L' ⧸ N), 1 ∉ S →
      ∃ L'' ≥ L', IsGoodCover A R L L'' ∧ ∀ s : Ge L', (∀ z ∈ L'', s.1 z = z) → ↑s ∉ S by
    obtain ⟨L'', hle, hgood, hfix⟩ := this {1}ᶜ (by simp)
    exact ⟨L'', hle, hgood, fun s hs => by simpa using hfix s hs⟩
  intro S hS
  induction S using Finset.induction_on with
  | empty => exact ⟨L', le_rfl, h, fun _ _ => Finset.notMem_empty _⟩
  | insert q S _ ih =>
    rw [Finset.mem_insert, not_or] at hS
    obtain ⟨L₁, hle₁, h₁, hfix⟩ := ih hS.2
    obtain ⟨χ, hχ⟩ :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Ge L' ⧸ N) Ω (Ne.symm hS.1)
    have hker (s) (hs : s ∈ N) : χ s = 1 := by rw [(QuotientGroup.eq_one_iff s).2 hs, map_one]
    obtain ⟨y, _, hy0, -, hy⟩ := Reduction.Kummer.exists_root_of_character
      (C := completeCurve h.curve) (χ.comp (QuotientGroup.mk' N)) (Subgroup.isOpen_mono hker hopen)
    replace hy (s : Ge L') : s.1 y = χ s * y := (hy s).1
    obtain ⟨f, hf⟩ := (Reduction.Kummer.fixed_iff (isGeometricField h.curve) (y ^ n)).1
      fun s hs => by
        rw [map_pow, hy ⟨s, hs⟩, mul_pow, ← Units.val_pow_eq_pow_val, ← map_pow,
          ← QuotientGroup.mk_pow, hker _ (hpow _), Units.val_one, one_mul]
    have hyunr : IsUnramified L' y := fun V hV s hs => by
      rw [hy ⟨s, ProPGrothendieck.AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩, hker _ (hunr V hV _ hs), Units.val_one, one_mul]
    obtain ⟨L₂, hle₂, h₂, hmem⟩ := h₁.exists_mem hA hunit (hf ▸ hle₁ f.2) (hyunr.mono hle₁)
    refine ⟨L₂, hle₁.trans hle₂, h₂, fun s hs hin => ?_⟩
    obtain rfl | hin := Finset.mem_insert.1 hin
    · exact hχ (Units.ext ((mul_eq_right₀ hy0).1 ((hy s).symm.trans (hs y hmem))))
    · exact hfix s (fun z hz => hs z (hle₂ hz)) hin

end Tower

open Tower in
theorem decompositionSurjects : DecompositionSurjects := by
  intro κ Ω Q _ _ _ _ _ _ _ _ M h O hM hcont hker hO
  have := hM.2.2.2.1
  have hopen : IsOpen (O.comap h : Set (Ge M)) := hO.preimage hcont
  obtain ⟨L, hle, hL⟩ : ∃ L ≥ M, ∀ u : Ge M, (∀ z ∈ L, u.1 z = z) ↔ h u ∈ O := by
    let F := fixedField ((O.comap h).map (Ge M).subtype)
    refine ⟨F.restrictScalars κ, fun z hz => F.algebraMap_mem ⟨z, hz⟩, fun u =>
      ⟨fun hu => ?_, fun hu z hz => hz ⟨_, u, hu, rfl⟩⟩⟩
    refine ProPGrothendieck.MotivicMarkedExtensions.T1.K.mem_closed_subgroup_of_fixes_via_galois (O.comap h) (Subgroup.isClosed_of_isOpen _ hopen) u fun z hz => hu z ?_
    rintro ⟨_, v, hv, rfl⟩
    exact hz v hv
  have hcurve : Cv L ∅ := ProPGrothendieck.AbsoluteGenusZero.cv_of_isOpen_fixing hM hle (by simp only [hL]; exact hopen)
  obtain ⟨x, c, hx, hgood⟩ := exists_finset_goodReduction (ProPGrothendieck.PlaceModelReduction.L.isFunField_of_cv_empty hcurve)
  refine ⟨x, c, fun ha => hx (isAlgebraic_iff.2 ha), fun A R n H hc hA hR hn hH u hu => ?_⟩
  obtain ⟨L', hL', hfix⟩ :
      ∃ L', IsGoodCover A R L L' ∧ ∀ u : Ge M, (∀ z ∈ L', u.1 z = z) → h u ∈ H := by
    induction hH with
    | refl =>
      exact ⟨L, ⟨le_rfl, hcurve, hgood A _ hc hR.1 fun a ha =>
        (ProPGrothendieck.SurfaceActionWeightCriterion.valuation_map_eq_one_iff (e := algebraMap L Ω) (V := R) (fun _ => Iff.rfl) _).1 (hR.2 a ha),
        fun _ => id⟩, fun u => (hL u).1⟩
    | @step H H' k _ _ hH' hcomm hpow ih =>
      obtain ⟨L', hL', hfix⟩ := ih
      have := hL'.curve.2.2.2.1
      obtain ⟨j, hj, happly, hrange⟩ := ProPGrothendieck.AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup (hle.trans hL'.le)
      have hmem (s) : h (j s) ∈ H := hfix _ fun z hz => (happly s z).trans (s.1.commutes ⟨z, hz⟩)
      obtain ⟨L'', hle', hL'', hfix'⟩ := hL'.exists_abelian hA (n := n ^ k) (by simp [hn])
        (H'.comap (h.comp j)) (hH'.preimage (hcont.comp hj))
        (fun a b => by simpa using hcomm _ (hmem a) _ (hmem b))
        (fun a => by simpa using hpow _ (hmem a)) fun V hV s hs => by
          have : h (j s) = 1 := hker (Subgroup.mem_sInf.2 fun U hU =>
            hU.2.2.2 V hV id _ (by simpa only [happly] using hs))
          simp [this]
      refine ⟨L'', hL'', fun u hu => ?_⟩
      obtain ⟨s, rfl⟩ := hrange u fun z hz => hu z (hle' hz)
      exact hfix' s (by simpa only [happly] using hu)
  have := hL'.curve.2.2.2.1
  have := ProPGrothendieck.isGalois_of_isAlgClosed_of_charZero L'
  obtain ⟨γ, hγ⟩ := ProPGrothendieck.FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := L') R (R.comap (u.1 : Ω →+* Ω)) (SetLike.ext fun z : L' =>
    (hL'.unique (R.comap (u.1 : Ω →+* Ω))
      (fun w hw => iff_of_eq (congrArg (· ∈ R) ((hL u).2 hu w hw))) z z.2).symm)
  obtain ⟨v, hv⟩ := ProPGrothendieck.MotivicMarkedExtensions.T1.K.exists_galois_eq_ringAut (C := M) γ.toRingEquiv fun z hz =>
    γ.commutes ⟨z, hL'.le (hle hz)⟩
  refine ⟨u * v, fun z => (iff_of_eq (congrArg (u.1 · ∈ R) (hv z))).trans (hγ z), ?_⟩
  rw [mul_inv_rev, inv_mul_cancel_right, map_inv]
  exact inv_mem (hfix v fun z hz => (hv z).trans (γ.commutes ⟨z, hz⟩))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise
