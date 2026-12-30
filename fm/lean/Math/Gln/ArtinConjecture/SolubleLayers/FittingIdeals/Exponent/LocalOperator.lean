import Mathlib
namespace ArtinSoluble.R.Exponent

variable {D X V A : Type} [Group D] [Group X] [AddCommGroup V] [AddCommGroup A]

theorem exists_primitive {Q : Type} [Group Q] {p : ℕ} (t : Q) (ht : p ∣ orderOf t) :
    ∃ ν : Q → ℤ, ∀ d, (p : ℤ) ∣ ν (d * t) - (ν d + 1) := by
  have : ∀ d : Q, ∃ k : ℤ, t ^ k = (QuotientGroup.mk d : Q ⧸ Subgroup.zpowers t).out⁻¹ * d :=
    fun d => Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 (by simp))
  choose ν hν using this
  refine ⟨ν, fun d => (Int.natCast_dvd_natCast.2 ht).trans ?_⟩
  rw [orderOf_dvd_sub_iff_zpow_eq_zpow, zpow_add_one, hν, hν,
    QuotientGroup.mk_mul_of_mem d (Subgroup.mem_zpowers t), mul_assoc]

theorem exists_primitive_smul {Q : Type} [Group Q] {p : ℕ} [hp : Fact p.Prime]
    (hV : ∀ v : V, p • v = 0) (t : Q) (h1 : t ≠ 1) {n : ℕ} (hn : t ^ p ^ n = 1) :
    ∃ ν : Q → ℤ, ∀ d (v : V), ν (d * t) • v = ν d • v + v := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hn)
  obtain ⟨ν, hν⟩ := exists_primitive (p := p) t (by
    rw [hk]; refine dvd_pow_self _ ?_; rintro rfl; simp [h1] at hk)
  refine ⟨ν, fun d v => ?_⟩
  obtain ⟨a, ha⟩ := hν d
  rw [sub_eq_iff_eq_add.1 ha, add_smul, mul_smul, natCast_zsmul, hV]
  simp [add_smul]

structure IsLocal (act : D →* MulAut X) (Rel : (X → V) → (X → A) → Prop) (𝓕 : Set (D → V)) :
    Prop where
  nonempty : ∃ h h', Rel h h'
  add {h h' k k'} : Rel h h' → Rel k k' → Rel (h + k) (h' + k')
  mul {h h'} : Rel h h' → ∀ x y, h (x * y) = h x + h y
  mul' {h h'} : Rel h h' → ∀ x y, h' (x * y) = h' x + h' y
  loc {h h'} : Rel h h' → ∀ x, (∀ d, h (act d x) = 0) → h' x = 0
  mem {h h'} : Rel h h' → ∀ x, (fun d => h (act d x)) ∈ 𝓕
  free {f h h' k k'} : f ∈ 𝓕 → Rel h h' → Rel k k' → ∀ x x', ∃ u u' y, Rel u u' ∧
    (∀ d, u (act d y) = f d) ∧ (∀ d, u (act d x) = 0) ∧ (∀ d, u (act d x') = 0) ∧
    (∀ d, h (act d y) = 0) ∧ ∀ d, k (act d y) = 0

namespace IsLocal
variable {act : D →* MulAut X} {Rel : (X → V) → (X → A) → Prop} {𝓕 : Set (D → V)}
  (L : IsLocal act Rel 𝓕)
include L

theorem exists_coeff {f} (hf : f ∈ 𝓕) : ∃ u u' y, Rel u u' ∧ ∀ d, u (act d y) = f d := by
  obtain ⟨h, h', r⟩ := L.nonempty
  obtain ⟨u, u', y, a, b, -⟩ := L.free hf r r 1 1
  exact ⟨u, u', y, a, b⟩

theorem eq_of_orth {h h' k k'} (r : Rel h h') (s : Rel k k') {x y}
    (e : ∀ d, k (act d y) = h (act d x)) (h1 : ∀ d, k (act d x) = 0) (h2 : ∀ d, h (act d y) = 0) :
    h' x = k' y := by
  have t := L.add r s
  have h0 := L.loc t (x * y⁻¹) fun d => by
    have := L.mul t (act d (x * y⁻¹)) (act d y)
    rw [← map_mul, inv_mul_cancel_right] at this
    simpa [h1, h2, e] using this
  have := L.mul' t (x * y⁻¹) y
  rw [h0] at this
  simpa [L.loc s x h1, L.loc r y h2] using this

theorem eq_of_coeff {h h' k k'} (r : Rel h h') (s : Rel k k') {x x'}
    (e : ∀ d, h (act d x) = k (act d x')) : h' x = k' x' := by
  obtain ⟨u, u', y, t, a, b, c, d, f⟩ := L.free (L.mem r x) r s x x'
  rw [L.eq_of_orth r t a b d, L.eq_of_orth s t (fun d => (a d).trans (e d)) c f]

theorem exists_measure : ∃ μ : (D → V) → A, (∀ f ∈ 𝓕, ∀ f' ∈ 𝓕, μ (f + f') = μ f + μ f') ∧
    ∀ {h h'}, Rel h h' → ∀ x, h' x = μ fun d => h (act d x) := by
  have : ∀ f : D → V, ∃ a, ∀ h h' x, Rel h h' → (∀ d, h (act d x) = f d) → h' x = a := by
    intro f
    by_cases H : ∃ h h' x, Rel h h' ∧ ∀ d, h (act d x) = f d
    · obtain ⟨k, k', y, s, e⟩ := H
      exact ⟨k' y, fun h h' x r e' => L.eq_of_coeff r s fun d => by rw [e, e']⟩
    · exact ⟨0, fun h h' x r e => (H ⟨h, h', x, r, e⟩).elim⟩
  choose μ hμ using this
  refine ⟨μ, fun f hf f' hf' => ?_, fun r x => hμ _ _ _ _ r fun _ => rfl⟩
  obtain ⟨h, h', x, r, e⟩ := L.exists_coeff hf
  obtain ⟨u, u', y, s, a, b, -, c, -⟩ := L.free hf' r r x x
  rw [← hμ f _ _ _ r e, ← hμ f' _ _ _ s a, ← hμ (f + f') _ _ (x * y) (L.add r s)]
  · simp [L.mul' r, L.mul' s, L.loc r y c, L.loc s x b]
  · intro d; simp [L.mul r, L.mul s, a, b, c, e]

end IsLocal

end ArtinSoluble.R.Exponent
