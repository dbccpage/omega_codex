import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RibbonJetWeight
open ArtinAllFields.EF

variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {w : R} {I : ℕ → Ideal R} {J : Ideal R}

theorem exists_jet (h : IsRibbon w I J) : ∀ (m : ℕ) (r : R), r ∈ I m → ∃ u ∉ J, ∃ a, u * r - w ^ m * a ∈ I (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro r _
    refine ⟨1, fun h1 => h.prime.ne_top ((Ideal.eq_top_iff_one _).2 h1), r, ?_⟩
    simp
  | succ m ih =>
    intro r hr
    have hr1 : r ∈ I 1 := h.anti (show 1 ≤ m + 1 by omega) hr
    obtain ⟨u, hu, s, hs⟩ := h.flat (m + 1 + 1) r hr1
    have hur : u * r ∈ I (m + 1) := Ideal.mul_mem_left _ u hr
    have hs' : u * r - w * s ∈ I (m + 1) := h.anti (show m + 1 ≤ m + 1 + 1 by omega) hs
    have hws : w * s ∈ I (m + 1) := by
      have := Ideal.sub_mem _ hur hs'
      simpa using this
    have hsm : s ∈ I m := (h.mul m s).1 hws
    obtain ⟨u', hu', a, ha⟩ := ih s hsm
    have h1 : w * (u' * s - w ^ m * a) ∈ I (m + 1 + 1) := (h.mul (m + 1) _).2 ha
    have h2 : u' * (u * r - w * s) ∈ I (m + 1 + 1) := Ideal.mul_mem_left _ u' hs
    refine ⟨u' * u, fun hJ => ?_, a, ?_⟩
    · have := h.prime
      rcases Ideal.IsPrime.mem_or_mem ‹_› hJ with h3 | h3
      · exact hu' h3
      · exact hu h3
    · have e : u' * u * r - w ^ (m + 1) * a = u' * (u * r - w * s) + w * (u' * s - w ^ m * a) := by ring
      rw [e]
      exact Ideal.add_mem _ h2 h1

theorem tan_id_mul {d : R →ₗ[O] R} (hd : d ∈ Tan (AlgHom.id O R) (∅ : Set R)) (x y : R) : d (x * y) = x * d y + y * d x :=
  hd.1 x y

theorem tan_id_pow {d : R →ₗ[O] R} (hd : d ∈ Tan (AlgHom.id O R) (∅ : Set R)) (hw : d w = 0) : ∀ k : ℕ, d (w ^ k) = 0 := by
  intro k
  induction k with
  | zero =>
    have e := tan_id_mul hd 1 1
    rw [one_mul, one_mul] at e
    rw [pow_zero]
    simpa using e
  | succ k ih =>
    rw [pow_succ, tan_id_mul hd, ih, hw]
    ring

theorem weight (h : IsRibbon w I J) {d : R →ₗ[O] R} (hd : d ∈ Tan (AlgHom.id O R) (∅ : Set R))
    (hI : ∀ m, ∀ x ∈ I m, d x ∈ I m) (hw : d w = 0) {m : ℕ} {r u a : R} (c : R) (hr : d r = c * r)
    (hj : u * r - w ^ m * a ∈ I (m + 1)) : a * d u + c * u * a - u * d a ∈ J := by
  have hdx : d (u * r - w ^ m * a) ∈ I (m + 1) := hI _ _ hj
  have e1 : d (u * r - w ^ m * a) = u * (c * r) + r * d u - w ^ m * d a := by
    rw [map_sub, tan_id_mul hd, tan_id_mul hd, hr, tan_id_pow hd hw m]
    ring
  rw [e1] at hdx
  have hcx : c * (u * r - w ^ m * a) ∈ I (m + 1) := Ideal.mul_mem_left _ c hj
  have hy := Ideal.sub_mem _ hdx hcx
  have hz := Ideal.sub_mem _ (Ideal.mul_mem_left _ u hy) (Ideal.mul_mem_left _ (d u) hj)
  have e2 : u * (u * (c * r) + r * d u - w ^ m * d a - c * (u * r - w ^ m * a)) - d u * (u * r - w ^ m * a)
      = w ^ m * (a * d u + c * u * a - u * d a) := by ring
  rw [e2] at hz
  have := (h.pow_mul m 1 _).1 hz
  rwa [h.one] at this

end ArtinAllFieldsProofs.RibbonJetWeight
