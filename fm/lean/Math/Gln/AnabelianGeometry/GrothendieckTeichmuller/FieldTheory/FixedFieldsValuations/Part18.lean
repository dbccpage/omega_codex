import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem aeval_tt_eq_algebraMap (p : ℚ[X]) :
    aeval tt p = algebraMap (RatFunc ℚ) RatFuncClosure₂ (algebraMap ℚ[X] (RatFunc ℚ) p) := by
  have h : (aeval tt : ℚ[X] →ₐ[ℚ] RatFuncClosure₂).toRingHom =
      (algebraMap (RatFunc ℚ) RatFuncClosure₂).comp (algebraMap ℚ[X] (RatFunc ℚ)) := by
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simp [tt]
  exact congr($h p)

theorem tt_transcendental_rat : Transcendental ℚ tt := by
  rw [transcendental_iff]
  intro p hp
  rw [aeval_tt_eq_algebraMap] at hp
  simpa using hp

theorem transcendental_Qb_tt : Transcendental Qb tt := fun h =>
  haveI : Algebra.IsAlgebraic ℚ Qb := algebraicClosure.isAlgebraic ℚ RatFuncClosure₂
  tt_transcendental_rat (IsAlgebraic.restrictScalars ℚ h)

theorem b2_val1 : ValuationLemmaFirst := by
  intro b
  let f : Qb[X] →+* RatFuncClosure₂ := (aeval tt : Qb[X] →ₐ[Qb] RatFuncClosure₂).toRingHom
  have hf : ∀ p, f p = aeval tt p := fun _ => rfl
  have hb : f (X - C b) = tt - b := by rw [hf, map_sub, aeval_X, aeval_C]; rfl
  obtain ⟨V, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := f.range)
    (Ideal.span {⟨f (X - C b), _, rfl⟩}) (by
      rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton']
      rintro ⟨⟨_, q, rfl⟩, hq⟩
      have h : f q * f (X - C b) = 1 := congrArg Subtype.val hq
      have h' : aeval tt (q * (X - C b) - 1) = 0 := by
        rw [← hf, map_sub, map_mul, h, map_one, sub_self]
      have := congrArg (eval b) (transcendental_iff.1 transcendental_Qb_tt _ h')
      simp at this)
  refine ⟨V, fun c => h1 ⟨C c, by rw [hf, aeval_C]; rfl⟩, ?_⟩
  rw [← ValuationSubring.mem_nonunits_iff, ← hb]
  exact h2 ⟨_, Ideal.mem_span_singleton_self _, rfl⟩

theorem b2_val2 : ValuationLemmaSecond := by
  intro V hG ht
  by_cases hb : ∃ b : Qb, V.valuation (tt - b) < 1
  · exact Or.inr hb
  left
  have hi : ∀ b : Qb, (tt - b)⁻¹ ∈ V := fun b => by
    rw [← V.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 fun h => hb ⟨b, h⟩)
  have : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ RatFuncClosure₂).isAlgClosed
  have hm : ∀ s : Multiset Qb, aeval tt (s.map fun a => X - C a).prod ∈ V ∧
      (aeval tt (s.map fun a => X - C a).prod)⁻¹ ∈ V := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, mul_inv, map_sub, aeval_X, aeval_C]
      exact ⟨mul_mem (sub_mem ht (hG a)) ih.1, mul_mem (hi a) ih.2⟩
  have hp : ∀ p : Qb[X], aeval tt p ∈ V ∧ (aeval tt p)⁻¹ ∈ V := by
    intro p
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, mul_inv, aeval_C, ← map_inv₀]
    exact ⟨mul_mem (hG _) (hm _).1, mul_mem (hG p.leadingCoeff⁻¹) (hm _).2⟩
  have hr : ∀ r : RatFunc ℚ, algebraMap (RatFunc ℚ) RatFuncClosure₂ r ∈ V := by
    intro r
    rw [← RatFunc.num_div_denom r, map_div₀, ← aeval_tt_eq_algebraMap, ← aeval_tt_eq_algebraMap, div_eq_mul_inv,
      ← aeval_map_algebraMap Qb, ← aeval_map_algebraMap Qb tt r.denom]
    exact mul_mem (hp _).1 (hp _).2
  refine top_unique fun x _ => ?_
  obtain ⟨q, hq, hx⟩ : IsIntegral (RatFunc ℚ) x := Algebra.IsIntegral.isIntegral x
  let g : RatFunc ℚ →+* V := (algebraMap (RatFunc ℚ) RatFuncClosure₂).codRestrict V hr
  have hI : IsIntegral V x := ⟨q.map g, hq.map g, by rw [eval₂_map]; exact hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hI
  exact y.2

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
