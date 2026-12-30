import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.NormalisedTower

open Polynomial

variable {A F : Type} [CommRing A] [Field F] {R S : Subring A}

def saturation (R : Subring A) : Subring A where
  carrier := {f | ∃ k : ℕ, 2 ^ k * f ∈ R}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨k, h⟩ => ⟨k, by simpa using h⟩
  mul_mem' := fun ⟨j, a⟩ ⟨k, b⟩ => ⟨j + k, by convert mul_mem a b using 1; ring⟩
  add_mem' := fun ⟨j, a⟩ ⟨k, b⟩ => ⟨j + k, by
    convert add_mem (mul_mem (pow_mem (ofNat_mem R 2) k) a) (mul_mem (pow_mem (ofNat_mem R 2) j) b)
      using 1
    ring⟩

theorem le_saturation : R ≤ saturation R := fun _ h => ⟨0, by simpa using h⟩

theorem two_saturation_mono (h : R ≤ S) : saturation R ≤ saturation S := fun _ ⟨k, m⟩ => ⟨k, h m⟩

theorem eq_of_mem_saturation {B : Type} [CommRing B] (two : IsUnit (2 : B)) (φ ψ : S →+* B)
    (h : ∀ f : S, f.1 ∈ R → φ f = ψ f) {f : S} (hf : f.1 ∈ saturation R) : φ f = ψ f := by
  obtain ⟨k, hk⟩ := hf
  exact (two.pow k).mul_left_cancel (by simpa only [map_mul, map_pow, map_ofNat] using h (2 ^ k * f) hk)

theorem exists_extension (le : R ≤ S) (sat : S ≤ saturation R) (unit : IsUnit (2 : S))
    (two : (2 : F) ≠ 0) (φ : R →+* F) : ∃ ψ : S →+* F, ψ.comp (Subring.inclusion le) = φ := by
  let := (Subring.inclusion le).toAlgebra
  have : IsLocalization.Away (2 : R) S := .mk _ unit
    (fun f => (sat f.2).imp fun k m => ⟨⟨_, m⟩, Subtype.ext (mul_comm _ _)⟩)
    fun a b e => ⟨0, congrArg _ (Subring.inclusion_injective le e)⟩
  have u : IsUnit (φ 2) := by rwa [map_ofNat, isUnit_iff_ne_zero]
  exact ⟨_, IsLocalization.Away.lift_comp (S := S) 2 u⟩

theorem mem_of_isIntegral [IsDomain R] [IsIntegrallyClosed R] (two : IsUnit (2 : A)) {f : A}
    (sat : f ∈ saturation R) (hf : IsIntegral R f) : f ∈ R := by
  obtain ⟨⟨k, hk⟩, P, monic, root⟩ := And.intro sat hf
  have : Nontrivial A := (Subtype.val_injective (p := (· ∈ R))).nontrivial
  let j := algebraMap R (FractionRing R)
  have inj : Function.Injective j := IsFractionRing.injective _ _
  have ne : j (2 ^ k) ≠ 0 := (map_ne_zero_iff j inj).2 fun e => (two.pow k).ne_zero (congrArg Subtype.val e)
  have e : (P.scaleRoots (2 ^ k)).eval ⟨_, hk⟩ = 0 := Subtype.ext
    ((eval₂_at_apply (algebraMap R A) _).symm.trans (scaleRoots_eval₂_eq_zero (s := 2 ^ k) _ root))
  obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (x := j ⟨_, hk⟩ / j (2 ^ k))).1
    ⟨P, monic, mul_left_cancel₀ (pow_ne_zero P.natDegree ne) (by
      rw [← scaleRoots_eval₂_mul, mul_div_cancel₀ _ ne, eval₂_at_apply, e, map_zero, mul_zero])⟩
  have : 2 ^ k * r = ⟨_, hk⟩ := inj (by rw [map_mul, hr, mul_div_cancel₀ _ ne])
  exact (two.pow k).mul_left_cancel (congrArg Subtype.val this) ▸ r.2

variable {P : Type} [CommRing P] [IsDomain P] [IsNoetherianRing P] {a Δ : P}

theorem exists_torsion_bound (ha : a ≠ 0) (Δ : P) :
    ∃ C, ∀ j t x, a ^ j ∣ Δ ^ t * x → a ^ j ∣ Δ ^ (C * j) * x := by
  obtain ⟨C, hC⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing P›
    ⟨fun t => Submodule.comap (LinearMap.mulLeft P (Δ ^ t)) (Ideal.span {a}), fun s t h x m =>
      Ideal.mem_of_dvd (Ideal.span {a}) (mul_dvd_mul_right (pow_dvd_pow Δ h) x) m⟩
  refine ⟨C, fun j t => ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    intro x h
    obtain ⟨y, e⟩ : a ∣ Δ ^ C * x := Ideal.mem_span_singleton.1 ((hC (C + t) (by omega)).ge
      (Ideal.mem_span_singleton.2 (((dvd_pow_self a j.succ_ne_zero).trans h).trans
        (mul_dvd_mul_right (pow_dvd_pow Δ (by omega)) x))))
    have h := h.mul_left (Δ ^ C)
    rw [mul_left_comm, e, mul_left_comm, pow_succ', mul_dvd_mul_iff_left ha] at h
    rw [mul_add_one, pow_add Δ, mul_assoc, e, mul_left_comm, pow_succ']
    exact mul_dvd_mul_left a (ih y h)

theorem exists_denominator_bound [IsIntegrallyClosed P] (B : Type) [CommRing B] [IsDomain B]
    [Algebra P B] [Module.IsTorsionFree P B] (ha : a ≠ 0) (hΔ : Δ ≠ 0) :
    ∃ C, ∀ (j t : ℕ) (u : B), IsIntegral P (a ^ j • u) → IsIntegral P (Δ ^ t • u) →
      IsIntegral P (Δ ^ (C * j) • u) := by
  obtain ⟨C, hC⟩ := exists_torsion_bound ha Δ
  refine ⟨C, fun j t u hp hq => ?_⟩
  have e := IsIntegrallyClosed.minpoly_smul (pow_ne_zero t hΔ) hp
  rw [smul_comm, IsIntegrallyClosed.minpoly_smul (pow_ne_zero j ha) hq] at e
  have root := minpoly.aeval P (a ^ j • u)
  have monic := minpoly.monic hp
  generalize minpoly P (a ^ j • u) = p at e root monic
  have deg := congrArg natDegree e
  simp only [natDegree_scaleRoots] at deg
  choose r hr using fun i => hC (j * (p.natDegree - i)) (t * (p.natDegree - i)) (p.coeff i) (by
    rw [pow_mul, pow_mul, mul_comm, ← coeff_scaleRoots, ← e, coeff_scaleRoots, deg]
    exact dvd_mul_left _ _)
  refine ⟨X ^ p.natDegree + ∑ i : Fin p.natDegree, .C (r i) * X ^ (i : ℕ),
    monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
  rw [aeval_eq_sum_range, Finset.sum_range_succ_comm, monic.coeff_natDegree, Finset.sum_range] at root
  refine (smul_eq_zero_iff_right (pow_ne_zero (j * p.natDegree) ha)).1
    (Eq.trans ?_ (smul_eq_zero_of_right (Δ ^ (C * j * p.natDegree)) root))
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_X_pow, eval₂_C, ← Algebra.smul_def,
    _root_.smul_pow, smul_add, Finset.smul_sum, smul_smul]
  refine congrArg₂ _ (by congr 1; ring) (Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi.le
  have := hr i
  simp only [hm, Nat.add_sub_cancel_left] at this ⊢
  congr 1
  linear_combination (-(a ^ j * Δ ^ (C * j)) ^ i) * this

end MainClauses.AnabelianReciprocity.ProP.Two.NormalisedTower
