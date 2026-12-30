import Gln.AnabelianGeometry.TeichmullerForms.Siegel.HeckeTranslates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

open scoped NNReal

theorem nonempty_ringHom_complex (K : Type) [Field K] [CharZero K] [Countable K] : Nonempty (K →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have big : Cardinal.aleph0 < Cardinal.mk ℂ := Cardinal.mk_complex ▸ Cardinal.aleph0_lt_continuum
  obtain ⟨j⟩ : Nonempty (s ↪ t) := (Cardinal.le_def _ _).1 <| Cardinal.mk_le_aleph0.trans <|
    big.le.trans (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
      Cardinal.mk_le_aleph0 big).le
  let A := Algebra.adjoin ℚ (Set.range ((↑) : s → K))
  let f : A →ₐ[ℚ] ℂ := (MvPolynomial.aeval (Subtype.val ∘ j)).comp hs.1.aevalEquiv.symm.toAlgHom
  let _ : Algebra A ℂ := f.toRingHom.toAlgebra
  have : FaithfulSMul A ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 <|
    Function.Injective.comp (g := MvPolynomial.aeval (R := ℚ) (Subtype.val ∘ j)) (ht.1.comp j j.injective)
      hs.1.aevalEquiv.symm.injective
  have : Algebra.IsAlgebraic A K := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : K →ₐ[A] ℂ).toRingHom⟩

theorem nonempty_fractionRing_complex (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] [Countable R] :
    Nonempty (FractionRing R →+* ℂ) :=
  have : CharZero (FractionRing R) := algebraRat.charZero _
  have : Countable (FractionRing R) :=
    (IsLocalization.mk'_surjective (S := FractionRing R) (nonZeroDivisors R)).countable
  nonempty_ringHom_complex _

theorem exists_injective_complex (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] [Countable R] :
    ∃ x : R →+* ℂ, Function.Injective x :=
  let ⟨ι⟩ := nonempty_fractionRing_complex R
  ⟨ι.comp (algebraMap _ _), ι.injective.comp (IsFractionRing.injective R _)⟩

theorem exists_residueField {R : Type} [CommRing R] [Algebra ℚ R] [Countable R] (v : MulRingSeminorm R)
    (hv : IsNonarchimedean v) : ∃ (K : Type) (_ : Field K) (x : R →+* K) (_ : K →+* ℂ)
      (w : AbsoluteValue K ℝ), IsNonarchimedean w ∧ ∀ f, w (x f) = v f := by
  let v₀ : Valuation R ℝ≥0 :=
    { toFun f := ⟨v f, apply_nonneg v f⟩
      map_zero' := NNReal.eq (map_zero v)
      map_one' := NNReal.eq (map_one v)
      map_mul' f g := NNReal.eq (map_mul v f g)
      map_add_le_max' f g := le_max_iff.2 (le_max_iff.1 (hv f g)) }
  have : Countable (R ⧸ v₀.supp) := Ideal.Quotient.mk_surjective.countable
  have hS : nonZeroDivisors (R ⧸ v₀.supp) ≤ (v₀.onQuot le_rfl).supp.primeCompl := fun f hf h =>
    nonZeroDivisors.ne_zero hf (by simpa [v₀.supp_quot_supp] using h)
  let w := (v₀.onQuot le_rfl).extendToLocalization hS (FractionRing (R ⧸ v₀.supp))
  have hw (f g) : (w (f + g) : ℝ) ≤ max (w f : ℝ) (w g) := by exact_mod_cast w.map_add f g
  refine ⟨FractionRing (R ⧸ v₀.supp), inferInstance,
    (algebraMap (R ⧸ v₀.supp) _).comp (Ideal.Quotient.mk _), (nonempty_fractionRing_complex _).some,
    { toFun f := w f
      map_mul' := by simp
      nonneg' f := (w f).2
      eq_zero' := by simp
      add_le' f g := (hw f g).trans (max_le_add_of_nonneg (w f).2 (w g).2) }, hw, fun f => ?_⟩
  exact congrArg NNReal.toReal
    (Valuation.extendToLocalization_apply_map_apply _ hS (FractionRing (R ⧸ v₀.supp)) (Ideal.Quotient.mk _ f))

section map
variable {R S : Type*} [CommRing R] [CommRing S] (x : R →+* S) (ψ : ℚ_[p] → R) (θ : (n ⊕ n → ℚ_[p]) → R)

omit [DecidableEq n] in
theorem apply_withChar (a b) : x (withChar ψ θ a b) = withChar (x ∘ ψ) (x ∘ θ) a b := map_mul ..

theorem comp_descend : x ∘ descend ψ θ = descend (x ∘ ψ) (x ∘ θ) := by ext; simp [descend, apply_withChar]

theorem comp_ascend : x ∘ ascend ψ θ = ascend (x ∘ ψ) (x ∘ θ) := by ext; simp [ascend, apply_withChar]

theorem comp_iterate_descend (k : ℕ) : x ∘ (descend ψ)^[k] θ = (descend (x ∘ ψ))^[k] (x ∘ θ) :=
  Function.Semiconj.iterate_right (f := (x ∘ ·)) (comp_descend x ψ) k θ

theorem comp_iterate_ascend (k : ℕ) : x ∘ (ascend ψ)^[k] θ = (ascend (x ∘ ψ))^[k] (x ∘ θ) :=
  Function.Semiconj.iterate_right (f := (x ∘ ·)) (comp_ascend x ψ) k θ

end map

namespace IsThetaFamily
variable {R : Type} [CommRing R] {ψ : ℚ_[p] → R} {θ : (n ⊕ n → ℚ_[p]) → R} (h : IsThetaFamily ψ θ)
include h

protected theorem descend : IsThetaFamily ψ (descend ψ θ) := fun x => comp_descend x ψ θ ▸ (h x).descend

protected theorem ascend : IsThetaFamily ψ (ascend ψ θ) := fun x => comp_ascend x ψ θ ▸ (h x).ascend

theorem iterate_descend (k : ℕ) : IsThetaFamily ψ ((descend ψ)^[k] θ) := by
  induction k generalizing θ with
  | zero => exact h
  | succ k ih => exact ih h.descend

theorem comp_act {u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} (hu : IsSimilitude 1 u) : IsThetaFamily ψ (θ ∘ act u) :=
  fun x => (h x).comp_act hu

variable [IsDomain R] [Algebra ℚ R] [Countable R]

theorem add_integral (y : n ⊕ n → ℚ_[p]) {m : n ⊕ n → ℚ_[p]} (hm : ‖m‖ ≤ 1) :
    θ (y + m) = ψ ((pairing y m + splitForm m) / 2) * θ y :=
  let ⟨x, hx⟩ := exists_injective_complex R
  hx (by simpa using (h x).add_integral y hm)

omit [DecidableEq n]

theorem char_add (s t : ℚ_[p]) : ψ (s + t) = ψ s * ψ t := by
  obtain ⟨x, hx⟩ := exists_injective_complex R
  obtain ⟨_, _, -, ⟨ν, -, hν⟩, -⟩ := h x
  simp only [Function.comp_apply] at hν
  exact hx (by simp only [map_mul, hν, mul_add, AddChar.map_add_eq_mul])

theorem char_eq_one_iff {t : ℚ_[p]} : ψ t = 1 ↔ ‖t‖ ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_injective_complex R
  obtain ⟨_, _, -, ⟨ν, -, hν⟩, -⟩ := h x
  simp only [Function.comp_apply] at hν
  simp [← map_eq_one_iff x hx, hν, stdChar_eq_one_iff]

theorem char_pow (t : ℚ_[p]) (k : ℕ) : ψ t ^ k = ψ (k * t) := by
  induction k with
  | zero => simpa using (h.char_eq_one_iff (t := 0)).2 (by simp) |>.symm
  | succ k ih => simp [pow_succ, ih, add_mul, h.char_add]

theorem exists_char_pow (t : ℚ_[p]) : ∃ k ≠ 0, ψ t ^ k = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖t‖ (Nat.one_lt_cast.2 hp.one_lt)
  refine ⟨p ^ j, pow_ne_zero _ hp.ne_zero, ?_⟩
  rw [h.char_pow, h.char_eq_one_iff, Nat.cast_pow, norm_mul, Padic.norm_p_pow, _root_.zpow_neg, zpow_natCast]
  exact inv_mul_le_one_of_le₀ hj.le (by positivity)

theorem seminorm_char (v : MulRingSeminorm R) (t : ℚ_[p]) : v (ψ t) = 1 :=
  let ⟨k, h0, hk⟩ := h.exists_char_pow t
  (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) h0).1 (by rw [← map_pow, hk, map_one])

theorem derivation_char (D : Derivation ℚ R R) (t : ℚ_[p]) : D (ψ t) = 0 := by
  have : CharZero R := algebraRat.charZero _
  obtain ⟨k, h0, hk⟩ := h.exists_char_pow t
  simpa [h0, (IsUnit.of_pow_eq_one hk h0).ne_zero] using congrArg D hk

end IsThetaFamily

end MainClauses.AnabelianReciprocity.Forms.Siegel
