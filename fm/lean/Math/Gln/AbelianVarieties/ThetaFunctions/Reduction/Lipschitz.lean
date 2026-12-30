import Gln.AbelianVarieties.ThetaFunctions.Galois.TorsionDefs
import Gln.AbelianVarieties.ThetaFunctions.Ramification.Part01
import Gln.AbelianVarieties.ThetaFunctions.Ramification.EventuallyIntegral

namespace Five.ValuativeLift

open Filter ArithmeticLemmas Algebra.TensorProduct
open scoped TensorProduct

def ForAlmostAllPrimes (Φ : ∀ (p : ℕ) [Fact p.Prime], (Qb →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (Qb →+* PadicAlgCl p) → Prop}

theorem ForAlmostAllPrimes.mono (h : ForAlmostAllPrimes Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) : ForAlmostAllPrimes Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem ForAlmostAllPrimes.and (h : ForAlmostAllPrimes Φ) (k : ForAlmostAllPrimes Ψ) : ForAlmostAllPrimes fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem ForAlmostAllPrimes.of (k : ∀ p [Fact p.Prime] e, Ψ p e) : ForAlmostAllPrimes Ψ := .of_forall fun _ p _ _ e => k p e

theorem ForAlmostAllPrimes.all {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime], (Qb →+* PadicAlgCl p) → Prop}
    (h : ∀ j, ForAlmostAllPrimes (Φ j)) : ForAlmostAllPrimes fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : Fld} [NumberField M]

theorem forAlmostAllPrimes_norm_le_one (z : M) : ForAlmostAllPrimes fun _ _ e => ‖e (algebraMap M Qb z)‖ ≤ 1 :=
  (EventuallyIntegral.eventually_integral z).mono fun _ h p _ hp e => h p hp (e.comp (algebraMap M Qb))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure Close {p : ℕ} [Fact p.Prime] (e : Qb →+* PadicAlgCl p) (r : ℝ) (w w' : R →ₐ[M] Qb) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : Qb →+* PadicAlgCl p} {r : ℝ} {w w' w'' : R →ₐ[M] Qb}

omit [NumberField M] in
theorem Close.symm (h : Close x e r w w') : Close x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem Close.trans (h : Close x e r w w') (k : Close x e r w' w'') : Close x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using add_le (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem Close.refl (h : Close x e r w w') (hr : 0 ≤ r) : Close x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem mul_le' {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) : ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem mul_sub_le {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1) (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact add_le (by simpa using mul_le' h1 h4) (by simpa using mul_le' h3 h2)

end

theorem lip (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) : ForAlmostAllPrimes fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] Qb, Close x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .of fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (forAlmostAllPrimes_norm_le_one c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.and hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨add_le (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact add_le (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.and hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using mul_le' (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      mul_sub_le (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem lip₂ (hx : Algebra.adjoin M (Set.range x) = ⊤) (s : R ⊗[M] R) : ForAlmostAllPrimes fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] Qb, Close x e r u u' → Close x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .of fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((lip x hx a).and (lip x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using mul_le' (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      mul_sub_le (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert mul_le' (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.and hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨b1, b2, b3⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨add_le a1 b1, ?_, ?_⟩
    · convert add_le a2 b2 using 2
      ring
    · convert add_le a3 b3 using 2
      ring

end Five.ValuativeLift
