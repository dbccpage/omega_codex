import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.Remainder
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinSoluble.Iwasawa
open IsLocalRing Polynomial
variable {p : ℕ} {A k G H : Type} [CommRing A] [Field k] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [T1Space H] {g₁ g₂ : G}

def IndepPair {G : Type} [CommGroup G] [TopologicalSpace G] (g₁ g₂ : G) : Prop :=
  ¬ IsOfFinOrder g₁ ∧ ∀ n : ℕ, 0 < n → g₂ ^ n ∉ closure (Subgroup.closure {g₁} : Set G)

theorem IndepPair.of_hom (h₁ : ¬ IsOfFinOrder g₁) (φ : G →ₜ* H) (h : φ g₁ = 1) (h₂ : ¬ IsOfFinOrder (φ g₂)) :
    IndepPair g₁ g₂ := by
  refine ⟨h₁, fun n hn hc => h₂ (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩)⟩
  rw [← map_pow]
  exact closure_minimal (t := φ.toMonoidHom.ker) ((Subgroup.closure_le _).2 (by simpa using h))
    (isClosed_singleton.preimage φ.continuous) hc

omit [T1Space H] in
theorem IndepPair.of_map (φ : G →ₜ* H) (h : IndepPair (φ g₁) (φ g₂)) : IndepPair g₁ g₂ := by
  refine ⟨fun h' => h.1 (φ.toMonoidHom.isOfFinOrder h'), fun n hn hc => h.2 n hn ?_⟩
  rw [← map_pow]
  refine map_mem_closure φ.continuous hc fun x hx => ?_
  obtain ⟨m, rfl⟩ := Subgroup.mem_closure_singleton.1 hx
  exact Subgroup.mem_closure_singleton.2 ⟨m, (map_zpow φ _ _).symm⟩

theorem mapCoeff_aeval_of {B : Type} [CommRing B] (f : A →+* B) (g : G) (P : A[X]) :
    mapCoeff G f (aeval (of A g) P) = aeval (of B g) (P.map f) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
  | monomial n a => simp

include p

theorem IndepPair.dvd_of_dvd_mul_field [CharP k p] (h : IndepPair g₁ g₂) {P₁ P₂ : k[X]} (h₁ : P₁ ≠ 0) (h₂ : P₂ ≠ 0)
    (x : Iwasawa k G) (hx : aeval (of k g₁) P₁ ∣ aeval (of k g₂) P₂ * x) : aeval (of k g₁) P₁ ∣ x := by
  obtain ⟨q, hq, hnd⟩ := P₁.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h₁ 1
  generalize P₁.rootMultiplicity 1 = n at hq
  have hu : IsUnit (aeval (of k g₁) q) := by
    rw [isUnit_iff, ← aeval_algHom_apply, aug_of]
    simpa using fun e => hnd (dvd_iff_isRoot.2 e)
  simp only [hq, map_mul, hu.mul_right_dvd, map_pow, map_sub, aeval_X, map_one] at hx ⊢
  let N := (Subgroup.closure {g₁}).topologicalClosure
  have : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
  let φ : G →ₜ* G ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  have hker : ∀ y, push k φ y = 0 ↔ of k g₁ - 1 ∣ y := fun y => by
    have : {g | φ g = 1} = (N : Set G) := Set.ext fun g => QuotientGroup.eq_one_iff g
    rw [← RingHom.mem_ker, ker_push, this, augIdeal_topologicalClosure, augIdeal, Set.image_singleton,
      Ideal.mem_span_singleton]
  have hz₂ := (isPrimitive_aeval (A := k) (g := φ g₂) (fun hf => by
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
    exact h.2 m hm ((QuotientGroup.eq_one_iff (N := N) _).1 e)) (Polynomial.map_ne_zero h₂)).mem_nonZeroDivisors
  have hz₁ : of k g₁ - 1 ∈ nonZeroDivisors _ := by
    simpa using (isPrimitive_aeval (A := k) h.1 (Polynomial.map_ne_zero (X_sub_C_ne_zero 1))).mem_nonZeroDivisors
  clear hq
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at hx ⊢
    obtain ⟨y, rfl⟩ := (hker x).1 (hz₂.1 _ (by
      simpa [← aeval_algHom_apply] using (hker _).2 ((dvd_mul_right _ _).trans hx)))
    rw [mul_left_comm, dvd_cancel_left_mem_nonZeroDivisors hz₁] at hx
    exact mul_dvd_mul_left _ (ih y hx)

variable [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [PComplete p A]
set_option linter.unusedSectionVars false

theorem IndepPair.dvd_of_dvd_mul (h : IndepPair g₁ g₂) {P₁ P₂ : A[X]} (h₁ : P₁.map (residue A) ≠ 0)
    (h₂ : P₂.map (residue A) ≠ 0) {x : Iwasawa A G} (hx : aeval (of A g₁) P₁ ∣ aeval (of A g₂) P₂ * x) :
    aeval (of A g₁) P₁ ∣ x := by
  have : CharP (ResidueField A) p := (CharP.charP_iff_prime_eq_zero (IsFiniteZpModule.prime G)).2 (by
    simpa using (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p A))
  simpa using Remainder.dvd_of_dvd_mul (B := A) (θ := aeval (of A g₁) P₁) (θ' := aeval (of A g₂) P₂) (x := x)
    (by rw [mapCoeff_aeval_of]; exact (isPrimitive_aeval h.1 (Polynomial.map_ne_zero h₁)).mem_nonZeroDivisors)
    (by simpa only [mapCoeff_aeval_of] using h.dvd_of_dvd_mul_field h₁ h₂) (by simpa using hx)

omit p in
theorem _root_.ArtinSoluble.two_le_height_of_regular {R : Type} [CommRing R] {a b : R} (ha : a ∈ nonZeroDivisors R)
    (hb : ∀ x, a ∣ b * x → a ∣ x) {y : Ideal R} [y.IsPrime] (hay : a ∈ y) (hby : b ∈ y) : 2 ≤ y.height := by
  obtain ⟨q, hq, hqy⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).2 hay)
  have : q.IsPrime := hq.1.1
  obtain ⟨r, hr, hrq⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ q)
  have : r.IsPrime := hr.1.1
  have h1 : r < q := lt_of_le_of_ne hrq fun e => by
    obtain ⟨z, hz, e⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hr (e ▸ hq.1.2 (Ideal.mem_span_singleton_self a))
    exact hz (ha.1 z e)
  have h2 : q < y := lt_of_le_of_ne hqy fun e => by
    obtain ⟨z, hz, e⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hq (e ▸ hby)
    exact hz (Ideal.mem_span_singleton.2 (hb z (Ideal.mem_span_singleton.1 e)))
  calc (2 : ℕ∞) = 0 + 1 + 1 := rfl
    _ ≤ r.height + 1 + 1 := by gcongr; exact bot_le
    _ ≤ q.height + 1 := by gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime h1
    _ ≤ y.height := Ideal.height_add_one_le_of_lt_of_isPrime h2

theorem IndepPair.two_le_height (h : IndepPair g₁ g₂) {P₁ P₂ : A[X]} (h₁ : P₁.map (residue A) ≠ 0)
    (h₂ : P₂.map (residue A) ≠ 0) {y : Ideal (Iwasawa A G)} [y.IsPrime] (hy₁ : aeval (of A g₁) P₁ ∈ y)
    (hy₂ : aeval (of A g₂) P₂ ∈ y) : 2 ≤ y.height :=
  two_le_height_of_regular (isPrimitive_aeval h.1 h₁).mem_nonZeroDivisors (fun _ => h.dvd_of_dvd_mul h₁ h₂) hy₁ hy₂

omit p [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] in
theorem _root_.ArtinSoluble.aeval_charpolyRev_eq {n B : Type} [Fintype n] [DecidableEq n] [CommRing B] (f : A →+* B)
    (M : Matrix n n A) (b : B) : M.charpolyRev.eval₂ f b = (1 - b • M.map f).det := by
  rw [Matrix.charpolyRev, ← coe_eval₂RingHom, RingHom.map_det, map_sub, map_one]
  congr 2; ext i j; simp; ring

theorem IndepPair.det_ne_zero (h : IndepPair g₁ g₂) {n : Type} [Fintype n] [DecidableEq n] (M₁ M₂ : Matrix n n A)
    (x : Iwasawa A G →+* k) (hx : (RingHom.ker x).height ≤ 1) :
    (1 - x (of A g₁) • M₁.map (x.comp (algebraMap A _))).det ≠ 0 ∨
      (1 - x (of A g₂) • M₂.map (x.comp (algebraMap A _))).det ≠ 0 := by
  by_contra! hc
  have hM : ∀ M : Matrix n n A, M.charpolyRev.map (residue A) ≠ 0 := fun M e => by
    have := congrArg (Polynomial.eval (residue A 0)) e
    rw [Polynomial.eval_map, eval₂_hom, Matrix.eval_charpolyRev] at this
    simp at this
  have := RingHom.ker_isPrime x
  refine absurd ((h.two_le_height (y := RingHom.ker x) (hM M₁) (hM M₂) ?_ ?_).trans hx) (by decide)
  · rw [RingHom.mem_ker, aeval_def, hom_eval₂, aeval_charpolyRev_eq, hc.1]
  · rw [RingHom.mem_ker, aeval_def, hom_eval₂, aeval_charpolyRev_eq, hc.2]

end ArtinSoluble.Iwasawa
