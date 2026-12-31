import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Embedding

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q]

def IsCocycle (c : Q → Q → ZMod p) : Prop := ∀ σ τ υ, c σ τ + c (σ * τ) υ = c τ υ + c σ (τ * υ)

theorem exists_cocycle {E : Type} [Group E] (π : E →* Q) (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center E) (hp : Nat.card π.ker = p) :
    ∃ c : Q → Q → ZMod p, IsCocycle c ∧ ∀ (G : Type) [Group G] (ρ : G →* Q) (f : G → ZMod p),
      (∀ σ τ, c (ρ σ) (ρ τ) = f σ + f τ - f (σ * τ)) →
      ∃ ρ' : G →* E, π.comp ρ' = ρ ∧ ∀ σ, ρ σ = 1 → f σ = f 1 → ρ' σ = 1 := by
  have e : Multiplicative (ZMod p) ≃* π.ker :=
    mulEquivOfPrimeCardEq (p := p) (Nat.card_zmod p) hp
  let ι : ZMod p → E := fun a => e (.ofAdd a)
  have add (a b) : ι (a + b) = ι a * ι b := by simp [ι]
  have ker (a) : π (ι a) = 1 := (e _).2
  have comm (a g) : Commute g (ι a) := Subgroup.mem_center_iff.1 (hc (ker a)) g
  choose s hs using hπ
  have (σ τ : Q) : ∃ a, s σ * s τ = ι a * s (σ * τ) :=
    ⟨(e.symm ⟨s σ * s τ * (s (σ * τ))⁻¹, by simp [hs, mul_assoc]⟩).toAdd, by simp [ι]⟩
  choose c hmul using this
  refine ⟨c, fun σ τ υ => ?_, fun G _ ρ f hf => ?_⟩
  · have h := mul_assoc (s σ) (s τ) (s υ)
    rw [hmul σ τ, hmul τ υ, mul_assoc, (comm _ (s σ)).left_comm, hmul, hmul, mul_assoc σ,
      ← mul_assoc (ι _), ← mul_assoc (ι _), ← add, ← add] at h
    exact e.injective (Subtype.ext (mul_right_cancel h))
  · let ρ' : G →* E := .mk' (fun σ => ι (-f σ) * s (ρ σ)) fun σ τ => by
      rw [(comm _ _).mul_mul_mul_comm, hmul, ← mul_assoc, ← add, ← add, hf, map_mul]
      congr 2
      ring
    refine ⟨ρ', MonoidHom.ext fun σ => by simp [ρ', ker, hs], fun σ h h' => .trans ?_ ρ'.map_one⟩
    simp only [ρ', MonoidHom.mk'_apply, h, h', ρ.map_one]

variable {R : Type} [Field R] [MulSemiringAction Q R]

omit [MulSemiringAction Q R] in
theorem sum_mul_left [Fintype Q] (σ : Q) (f : Q → R) : ∑ τ, f (σ * τ) = ∑ τ, f τ :=
  Equiv.sum_comp (Equiv.mulLeft σ) f

theorem smul_trace [Fintype Q] (σ : Q) (a : R) : σ • ∑ τ : Q, τ • a = ∑ τ : Q, τ • a := by
  simpa only [Finset.smul_sum, smul_smul] using sum_mul_left σ (· • a)

variable (Q R) in
theorem exists_trace_eq_one [Fintype Q] [FaithfulSMul Q R] : ∃ θ : R, ∑ σ : Q, σ • θ = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : R, ∑ σ : Q, σ • a ≠ 0 := by
    by_contra! h
    have := (linearIndependent_monoidHom R R).comp (fun σ : Q => MulDistribMulAction.toMonoidHom R σ)
      fun σ τ h => eq_of_smul_eq_smul (DFunLike.congr_fun h)
    exact one_ne_zero
      (Fintype.linearIndependent_iff.1 this (fun _ => 1) (funext fun a => by simpa using h a) 1)
  refine ⟨a * (∑ σ : Q, σ • a)⁻¹, ?_⟩
  simp only [smul_mul', smul_inv'', smul_trace, ← Finset.sum_mul, mul_inv_cancel₀ ha]

variable [CharP R p]

variable (p R) in
abbrev ofPrimeField : ZMod p →+* R := ZMod.castHom dvd_rfl R

theorem map_ofPrimeField {S : Type} [Field S] [CharP S p] (j : R →+* S) (a : ZMod p) :
    j (ofPrimeField p R a) = ofPrimeField p S a :=
  DFunLike.congr_fun (Subsingleton.elim (j.comp (ofPrimeField p R)) (ofPrimeField p S)) a

theorem smul_ofPrimeField (σ : Q) (a : ZMod p) : σ • ofPrimeField p R a = ofPrimeField p R a :=
  map_ofPrimeField (MulSemiringAction.toRingHom Q R σ) a

variable (R) in
theorem IsCocycle.exists_coboundary [Fintype Q] [FaithfulSMul Q R] {c : Q → Q → ZMod p}
    (hc : IsCocycle c) : ∃ (a : R) (b : Q → R), (∀ σ, σ • a - a = b σ ^ p - b σ) ∧
      ∀ σ τ, ofPrimeField p R (c σ τ) = b σ + σ • b τ - b (σ * τ) := by
  obtain ⟨θ, hθ⟩ := exists_trace_eq_one Q R
  have total (σ : Q) (a : R) : a = ∑ υ, a * (σ * υ) • θ := by
    rw [← Finset.mul_sum, sum_mul_left σ (· • θ), hθ, mul_one]
  obtain ⟨b, hb⟩ : ∃ b : Q → R, ∀ σ τ, ofPrimeField p R (c σ τ) = b σ + σ • b τ - b (σ * τ) := by
    refine ⟨fun σ => ∑ υ, ofPrimeField p R (c σ υ) * (σ * υ) • θ, fun σ τ => (total (σ * τ) _).trans ?_⟩
    beta_reduce
    rw [← sum_mul_left τ fun υ => ofPrimeField p R (c σ υ) * (σ * υ) • θ, Finset.smul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun υ _ => ?_
    have := congrArg (ofPrimeField p R) (hc σ τ υ)
    rw [map_add, map_add] at this
    rw [smul_mul', smul_ofPrimeField, smul_smul, mul_assoc σ]
    linear_combination ((σ * (τ * υ)) • θ) * this
  refine ⟨∑ υ, (b υ - b υ ^ p) * υ • θ, b, fun σ => .trans ?_ (total σ _).symm, hb⟩
  rw [Finset.smul_sum, ← sum_mul_left σ fun υ => (b υ - b υ ^ p) * υ • θ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun υ _ => ?_
  have := congrArg (ofPrimeField p R) (ZMod.pow_card (c σ υ))
  rw [map_pow, hb, sub_pow_char, add_pow_char] at this
  rw [smul_mul', smul_sub, smul_pow', smul_smul]
  linear_combination -((σ * υ) • θ) * this

omit [MulSemiringAction Q R] in
theorem exists_splitting {G Q' κ κ' S : Type} [Group G] [Group Q'] [Field κ] [Field κ'] [Field S]
    [Algebra κ R] [Algebra κ' S] [CharP S p] (act : Q →* R ≃ₐ[κ] R) (act' : Q' →* S ≃ₐ[κ'] S)
    {ρ : G →* Q} {ρ' : G →* Q'} (hker : ∀ σ, ρ' σ = 1 → ρ σ = 1) (j : R →+* S)
    (hj : ∀ σ x, act' (ρ' σ) (j x) = j (act (ρ σ) x)) {c : Q → Q → ZMod p} {b : Q → R} {a : R} {y : S}
    (hy : y ^ p - y = j a) (ha : ∀ σ, act σ a - a = b σ ^ p - b σ)
    (hb : ∀ σ τ, ofPrimeField p R (c σ τ) = b σ + act σ (b τ) - b (σ * τ)) :
    ∃ f : G → ZMod p, (∀ σ, ρ' σ = 1 → f σ = f 1) ∧ ∀ σ τ, c (ρ σ) (ρ τ) = f σ + f τ - f (σ * τ) := by
  have (σ : G) : ∃ n, ofPrimeField p S n = j (b (ρ σ)) - (act' (ρ' σ) y - y) := by
    have := congrArg j (ha (ρ σ))
    simp only [map_sub, map_pow, ← hj, ← hy] at this
    rw [← RingHom.mem_fieldRange, ZMod.fieldRange_castHom_eq_bot, Subfield.mem_bot_iff_pow_eq_self S p,
      sub_pow_char, sub_pow_char]
    linear_combination -this
  choose f hf using this
  refine ⟨f, fun σ h => (ofPrimeField p S).injective ?_, fun σ τ => (ofPrimeField p S).injective ?_⟩
  · rw [hf, hf, h, hker σ h, ρ.map_one, ρ'.map_one]
  rw [map_sub, map_add, ← smul_ofPrimeField (act' (ρ' σ)) (f τ), ← map_ofPrimeField j, hb]
  simp only [hf, AlgEquiv.smul_def, map_sub, map_add, map_mul, AlgEquiv.mul_apply, hj]
  ring

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Embedding
