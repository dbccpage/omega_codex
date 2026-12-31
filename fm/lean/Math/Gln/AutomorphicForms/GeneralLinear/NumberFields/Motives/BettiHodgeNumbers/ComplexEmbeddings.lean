import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Steps

open ComplexConjugate Complex GaussianVarieties IntermediateField

noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers.ComplexEmbeddingChoice

theorem eq_or_conj (emb e : Qbar →+* ℂ) (σ : Qbar → Qbar) (turn : ∀ a, emb (σ a) = conj (emb a)) (real : ∀ a, (emb a).im = 0 → (e a).im = 0) :
    e = emb ∨ e = (starRingEnd ℂ).comp emb := by
  have pos (a) (h : (emb a).im = 0) (p : 0 < (emb a).re) : 0 ≤ (e a).re := by
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_eq_mul_self a
    rw [map_mul, mul_im] at h
    rw [map_mul, mul_re] at p
    have : (emb b).im = 0 := by
      by_contra n
      have : (emb b).re = 0 := (mul_eq_zero.1 (by linarith : (emb b).re * (emb b).im = 0)).resolve_right n
      rw [this] at p
      nlinarith [mul_self_nonneg (emb b).im]
    rw [map_mul, mul_re, real b this]
    nlinarith [mul_self_nonneg (e b).re]
  have le (a) (h : (emb a).im = 0) : (emb a).re ≤ (e a).re := le_of_forall_rat_lt_imp_le fun r l => by
    simpa using pos (a - r) (by simpa using h) (by simpa using l)
  have eq (a) (h : (emb a).im = 0) : e a = emb a :=
    Complex.ext (le_antisymm (by simpa using le (-a) (by simpa using h)) (le a h)) ((real a h).trans h.symm)
  have sq {z : ℂ} (h : z * z = -1) : z = I ∨ z = -I := by
    rw [← I_mul_I] at h; exact mul_self_eq_mul_self_iff.1 h
  obtain ⟨j, hj, ej⟩ : ∃ j : Qbar, j * j = -1 ∧ emb j = I := by
    obtain ⟨j, h⟩ := IsAlgClosed.exists_eq_mul_self (-1 : Qbar)
    obtain k | k := sq (z := emb j) (by rw [← map_mul, ← h]; simp)
    exacts [⟨j, h.symm, k⟩, ⟨-j, by simp [← h], by simp [k]⟩]
  have val (a) : 2 * e a = (emb a + conj (emb a)) - e j * (I * (emb a - conj (emb a))) := by
    have x := eq (a + σ a) (by simp [turn])
    have y := eq (j * (a - σ a)) (by simp [turn, ej])
    have z : e j * e j = -1 := by rw [← map_mul, hj]; simp
    simp only [map_add, map_mul, map_sub, turn, ej] at x y
    rw [← x, ← y]
    linear_combination (e a - e (σ a)) * z
  refine (sq (z := e j) (by rw [← map_mul, hj]; simp)).imp (fun k => RingHom.ext fun a => ?_) fun k => RingHom.ext fun a => ?_
  · have := val a
    rw [k] at this
    linear_combination this / 2 - (emb a - conj (emb a)) / 2 * I_mul_I
  · have := val a
    rw [k] at this
    change _ = conj (emb a)
    linear_combination this / 2 + (emb a - conj (emb a)) / 2 * I_mul_I

theorem numberField (s : Set Qbar) [Finite s] : NumberField (adjoin ℚ s) :=
  have : FiniteDimensional ℚ (adjoin ℚ s) := finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  {}

theorem exists_emb (emb : Qbar →+* ℂ) (σ : Qbar → Qbar) (turn : ∀ a, emb (σ a) = conj (emb a))
    (β : ∀ (K : Type) [Field K] [NumberField K], (K →+* Qbar) → K →+* ℂ)
    (nat : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] (i : K →+* Qbar) (f : k →+* K), (β K i).comp f = β k (i.comp f))
    (real : ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Qbar), (∀ x, conj (emb (i x)) = emb (i x)) → ∀ x, conj (β K i x) = β K i x) :
    ∃ e : Qbar →+* ℂ, (e = emb ∨ e = (starRingEnd ℂ).comp emb) ∧ ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Qbar), β K i = e.comp i := by
  have nf (a : Qbar) : NumberField ℚ⟮a⟯ := numberField _
  let e (a : Qbar) : ℂ := β ℚ⟮a⟯ (algebraMap _ Qbar) ⟨a, mem_adjoin_simple_self ℚ a⟩
  have key (K : Type) [Field K] [NumberField K] (i : K →+* Qbar) (x) : β K i x = e (i x) := by
    let q := AlgEquiv.ofInjectiveField i.toRatAlgHom
    have le : ℚ⟮i x⟯ ≤ i.toRatAlgHom.fieldRange := adjoin_simple_le_iff.2 ⟨x, rfl⟩
    let f : ℚ⟮i x⟯ →+* K := q.symm.toRingEquiv.toRingHom.comp (inclusion le).toRingHom
    have c : i.comp f = algebraMap _ Qbar := RingHom.ext fun y => congrArg Subtype.val (q.apply_symm_apply (inclusion le y))
    simp only [e]
    rw [← c, ← nat, RingHom.comp_apply]
    exact congrArg _ (i.injective (RingHom.congr_fun c ⟨i x, mem_adjoin_simple_self ℚ _⟩).symm)
  have two (a b : Qbar) : e (a * b) = e a * e b ∧ e (a + b) = e a + e b := by
    have := numberField {a, b}
    let x : ℚ⟮a, b⟯ := ⟨a, subset_adjoin _ _ (by simp)⟩
    let y : ℚ⟮a, b⟯ := ⟨b, subset_adjoin _ _ (by simp)⟩
    have k := key ℚ⟮a, b⟯ (algebraMap _ Qbar)
    exact ⟨(k (x * y)).symm.trans ((map_mul ..).trans (by rw [k, k]; rfl)), (k (x + y)).symm.trans ((map_add ..).trans (by rw [k, k]; rfl))⟩
  let E : Qbar →+* ℂ := .mk' ⟨⟨e, by simpa using (key ℚ (algebraMap ..) 1).symm⟩, fun a b => (two a b).1⟩ fun a b => (two a b).2
  refine ⟨E, eq_or_conj emb E σ turn fun a h => conj_eq_iff_im.1 (real _ _ (fun x => ?_) _), fun K _ _ i => RingHom.ext (key K i)⟩
  have : ℚ⟮a⟯.toSubfield ≤ ((starRingEnd ℂ).comp emb).eqLocusField emb := by
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨r, rfl⟩ | rfl)
    · change conj (emb _) = emb _
      simp
    · exact conj_eq_iff_im.2 h
  exact this x.2

end GeneralLinearForms.Link.BettiHodgeNumbers.ComplexEmbeddingChoice
