import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.FibreTraces.FibreSum
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.MatrixTrace
open SpecializationOpenStabilizer SpecializationCoordinateChart PlaceResidueUniqueness PlaceFrobeniusPoints FibreSum₂ LocalSystemEquidistribution HE ProductFormulaTraceTheory
theorem pw {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] [Finite ka] [Algebra.IsAlgebraic ka kb] (p : ℕ) [CharP ka p] (c : kb) : ∃ n, 1 ≤ n ∧ c ^ p ^ n = c := by
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ka) c)
  have := Module.finite_of_finite ka (M := IntermediateField.adjoin ka {c})
  have := Fintype.ofFinite (IntermediateField.adjoin ka {c})
  have : CharP (IntermediateField.adjoin ka {c}) p := charP_of_injective_ringHom (algebraMap ka _).injective p
  obtain ⟨n, -, h⟩ := FiniteField.card (IntermediateField.adjoin ka {c}) p
  exact ⟨n, n.2, by simpa [h] using congrArg Subtype.val (FiniteField.pow_card (IntermediateField.AdjoinSimple.gen ka c))⟩
theorem mem {M : Type} [Field M] (s : ValuationSubring M) {x : M} {q : ℕ} (hq : 1 < q) (h : x ^ q = x) : x ∈ s := by
  rw [← s.valuation_le_one_iff]
  by_contra h'
  have := pow_lt_pow_right₀ (not_le.1 h') hq
  rw [← map_pow, ← map_pow, h, pow_one] at this
  exact lt_irrefl _ this
theorem nm {A K : Type} [Field A] [Finite A] [Field K] [Algebra A K] (hF : PadicSections.B.IsFunField A K) (c : K) : {V : ValuationSubring K | c ∉ V}.Finite := by
  have := Fintype.ofFinite A
  have h : ∀ (V : ValuationSubring K) r, algebraMap A K r ∈ V := fun V r => mem V (Fintype.one_lt_card (α := A)) (by rw [← map_pow, FiniteField.pow_card])
  by_cases hc : IsAlgebraic A c
  · obtain ⟨r, rfl⟩ := hF.2.2 c hc
    simp [h]
  · exact ((finite_zeros_of_transcendental hF (z := c⁻¹) fun h => hc (IsAlgebraic.inv_iff.1 h)).image Subtype.val).subset fun V hV =>
      ⟨⟨V, h V, fun e => hV (e ▸ trivial)⟩, (SpecializationValuationComparison.lt_iff _ _).2 (Or.inr (by rwa [inv_inv])), rfl⟩
theorem card_constants_aux {K k : Type} [Field K] [Field k] (p : ℕ) [CharP K p] (f : k →+* Cl K) (hf : ∀ x, x ∈ kSet (K := K) p ↔ ∃ c, f c = x) (F : GK K) {q : ℕ} (hq : 1 < q)
    (hF : ∀ x ∈ kSet (K := K) p, F x = x ^ q) : ∃ r : ℕ, r ≠ 0 ∧ Nat.card {x // x ∈ kSet (K := K) p ∧ ∀ g ∈ (⊤ : Subgroup (GK K)), g x = x} = p ^ r := by
  let S : Subfield (Cl K) := f.fieldRange ⊓ (IntermediateField.fixedField (⊤ : Subgroup (GK K))).toSubfield
  have h : ∀ x, (x ∈ kSet (K := K) p ∧ ∀ g ∈ (⊤ : Subgroup (GK K)), g x = x) ↔ x ∈ S := fun x => and_congr (hf x) (IntermediateField.mem_fixedField_iff _ _).symm
  have : Finite S := (Polynomial.finite_setOf_isRoot (FiniteField.X_pow_card_sub_X_ne_zero (Cl K) hq)).subset fun x hx => by
    have := (h x).2 hx
    simp [← hF x this.1, this.2 F trivial]
  have := Fintype.ofFinite S
  obtain ⟨n, -, e⟩ := FiniteField.card S p
  exact ⟨n, n.2.ne', by rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, e]⟩
theorem ff {A B : Type} [Field A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B] (ht : Algebra.trdeg A B = 1)
    (h : ∀ a : FractionRing B, IsAlgebraic A a → a ∈ Set.range (algebraMap A (FractionRing B))) : PadicSections.B.IsFunField A (FractionRing B) := by
  have h1 : Algebra.trdeg A (FractionRing B) = 1 := (td (A := A) (B := B) (fun _ _ h => h) (IsFractionRing.injective B _) inferInstance
    (IsLocalization.isAlgebraic _ (nonZeroDivisors B)) fun x => IsScalarTower.algebraMap_apply A B _ x).trans ht
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 (h1 ▸ one_ne_zero) : Algebra.Transcendental A (FractionRing B)).1
  have := Algebra.EssFiniteType.of_isLocalization (FractionRing B) (nonZeroDivisors B)
  exact ⟨IntermediateField.fg_top_iff.2 (Algebra.EssFiniteType.comp A B _), ⟨x, hx, ⟨fun t => IntermediateField.isAlgebraic_adjoin_iff.2 ((alg h1 hx).1 t)⟩⟩, h⟩
theorem placesOffChart_finite {A B : Type} [Field A] [Finite A] [CommRing B] [IsDomain B] [Algebra A B] [h : Algebra.FiniteType A B] (hF : PadicSections.B.IsFunField A (FractionRing B)) (b : B) : (PlacesOffChart b).Finite := by
  obtain ⟨s, hs⟩ := h.1
  have := Fintype.ofFinite A
  refine ((s.finite_toSet.biUnion fun y _ => nm hF (algebraMap B _ y)).union (nm hF (algebraMap B _ b)⁻¹)).subset fun V hV => by_contra fun hn => hV ?_
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf, not_or, not_exists, not_not] at hn
  refine ⟨fun y => ?_, hn.2⟩
  have hy : y ∈ Algebra.adjoin A (s : Set B) := hs ▸ trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hn.1 x hx
  | algebraMap r => exact mem V (Fintype.one_lt_card (α := A)) (by rw [← map_pow, ← map_pow, FiniteField.pow_card])
  | add x y _ _ a b => rw [map_add]; exact V.add_mem _ _ a b
  | mul x y _ _ a b => rw [map_mul]; exact V.mul_mem _ _ a b
theorem trc {E V : Type} [Field E] [AddCommGroup V] [Module E V] {m : ℕ} {c : Fin m → V} (hc : LinearIndependent E c) (W : Submodule E V) (hW : W = Submodule.span E (Set.range c))
    (T : W →ₗ[E] W) (M : Matrix (Fin m) (Fin m) E) (φ : V → V) (h : ∀ z, (T z).1 = φ z) (h' : ∀ i, φ (c i) = ∑ j, M i j • c j) : LinearMap.trace E W T = M.trace := by
  subst hW
  rw [LinearMap.trace_eq_matrix_trace E (Module.Basis.span hc)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : T (Module.Basis.span hc i) = ∑ j, M i j • Module.Basis.span hc j := Subtype.ext (by simp [h, h'])
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, this, Module.Basis.repr_sum_self]; rfl
end PadicSections.G.FunctionFieldLanglands.MatrixTrace
