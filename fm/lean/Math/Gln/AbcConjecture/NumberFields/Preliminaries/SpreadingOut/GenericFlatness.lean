module
public import Mathlib.Data.Finsupp.PWO
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Groebner
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex

@[expose] public section

namespace SmoothFamily

open MvPolynomial

private theorem flat_away_of_injective {A R M : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module A M] [Module.Flat A M] (a : A) (φ : M →ₗ[A] R)
    (hinj : Function.Injective φ) (hsurj : ∀ r : R, ∃ k : ℕ, ∃ v : M, a ^ k • r = φ v) :
    Module.Flat A (Localization.Away (algebraMap A R a)) := by
  set L := Localization.Away (algebraMap A R a)
  let f : M →ₗ[A] L := (IsScalarTower.toAlgHom A R L).toLinearMap ∘ₗ φ
  have hf : ∀ v, f v = algebraMap R L (φ v) := fun _ => rfl
  have hsmul : ∀ (k : ℕ) (y : L), a ^ k • y = algebraMap R L (algebraMap A R a) ^ k * y := by
    intro k y
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A R L, map_pow, map_pow]
  have hunit : IsUnit (algebraMap R L (algebraMap A R a)) := IsLocalization.Away.algebraMap_isUnit _
  have : IsLocalizedModule (Submonoid.powers a) f := by
    constructor
    · rintro ⟨_, k, rfl⟩
      rw [Module.End.isUnit_iff]
      convert (hunit.pow k).unit.mulLeft_bijective using 1
      funext y
      simp only [Module.algebraMap_end_apply, IsUnit.unit_spec]
      exact hsmul k y
    · intro y
      obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj (algebraMap A R a) y
      obtain ⟨k, v, hv⟩ := hsurj r
      refine ⟨⟨v, ⟨a ^ (k + n), k + n, rfl⟩⟩, ?_⟩
      rw [Submonoid.smul_def, hsmul, hf, ← hv, Algebra.smul_def, map_mul, map_pow, map_pow, ← hr]
      ring
    · intro x₁ x₂ h
      rw [hf, hf] at h
      obtain ⟨⟨_, n, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (algebraMap A R a)) h
      refine ⟨⟨a ^ n, n, rfl⟩, hinj ?_⟩
      simp only [Submonoid.smul_def, map_smul, Algebra.smul_def, map_pow]
      exact hc
  have : Module.Flat A (LocalizedModule (Submonoid.powers a) M) :=
    .trans A (Localization (Submonoid.powers a)) _
  exact Module.Flat.of_linearEquiv (IsLocalizedModule.iso (Submonoid.powers a) f).symm

theorem exists_flat_away (A R : Type*) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    [Algebra.FiniteType A R] :
    ∃ a : A, a ≠ 0 ∧ Module.Flat A (Localization.Away (algebraMap A R a)) := by
  classical
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  let m : MonomialOrder (Fin n) := MonomialOrder.degLex
  set D : Set (Fin n →₀ ℕ) := {d | ∃ f, π f = 0 ∧ f ≠ 0 ∧ m.degree f = d} with hD
  set F : Set (Fin n →₀ ℕ) := {d | Minimal (· ∈ D) d} with hFdef
  have hF : F.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  have hFD : ∀ d ∈ F, ∃ f, π f = 0 ∧ f ≠ 0 ∧ m.degree f = d := fun d hd => hd.prop
  choose! g hg using hFD
  set a : A := ∏ d ∈ hF.toFinset, m.leadingCoeff (g d) with ha_def
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d hd =>
    fun h => (hg d (hF.mem_toFinset.mp hd)).2.1 (m.leadingCoeff_eq_zero_iff.mp h)
  have hdvd : ∀ d ∈ F, m.leadingCoeff (g d) ∣ a := fun d hd =>
    Finset.dvd_prod_of_mem _ (hF.mem_toFinset.mpr hd)
  set S : Set (Fin n →₀ ℕ) := {s | ∀ d ∈ D, ¬ d ≤ s} with hS_def
  have key : ∀ f, ∃ k : ℕ, ∃ p ∈ restrictSupport A S, π (C (a ^ k) * f) = π p := by
    suffices H : ∀ δ : m.syn, ∀ f, m.toSyn (m.degree f) = δ →
        ∃ k : ℕ, ∃ p ∈ restrictSupport A S, π (C (a ^ k) * f) = π p from fun f => H _ f rfl
    intro δ
    induction δ using WellFoundedLT.induction with
    | _ δ ih =>
    intro f hfδ
    have ih' : ∀ f', (f' = 0 ∨ m.toSyn (m.degree f') < δ) →
        ∃ k : ℕ, ∃ p ∈ restrictSupport A S, π (C (a ^ k) * f') = π p := by
      rintro f' (rfl | hlt)
      · exact ⟨0, 0, zero_mem _, by simp⟩
      · exact ih _ hlt f' rfl
    by_cases hfS : m.degree f ∈ S
    ·
      obtain ⟨k, p, hp, hkp⟩ := ih' (f - m.leadingTerm f) (by
        by_cases h0 : f - m.leadingTerm f = 0
        · exact .inl h0
        · exact .inr (hfδ ▸ m.degree_sub_leadingTerm_lt_degree
            (m.degree_ne_zero_of_sub_leadingTerm_ne_zero h0)))
      refine ⟨k, p + C (a ^ k) * m.leadingTerm f, add_mem hp ?_, ?_⟩
      · rw [MonomialOrder.leadingTerm, C_mul_monomial]
        rw [mem_restrictSupport_iff]
        exact fun x hx => (Finset.mem_singleton.mp (support_monomial_subset hx)) ▸ hfS
      · rw [map_add, ← hkp, ← map_add]
        congr 1
        ring
    ·
      simp only [hS_def, Set.mem_ofPred_eq, not_forall, not_not] at hfS
      obtain ⟨d, hdD, hdle⟩ := hfS
      obtain ⟨e, hed, heF⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ D) d hdD
      obtain ⟨hge0, -, hgdeg⟩ := hg e heF
      obtain ⟨b, hb⟩ := hdvd e heF
      have hle : m.degree (g e) ≤ m.degree f := by rw [hgdeg]; exact hed.trans hdle
      have hs : π (m.sPolynomial f (g e)) = π (C (m.leadingCoeff (g e)) * f) := by
        rw [MonomialOrder.sPolynomial_def, sup_eq_left.mpr hle, tsub_self, ← C_apply, map_sub,
          map_mul π _ (g e), hge0, mul_zero, sub_zero]
      obtain ⟨k, p, hp, hkp⟩ := ih' (m.sPolynomial f (g e)) (by
        rcases m.degree_sPolynomial f (g e) with h | h
        · right
          rw [sup_eq_left.mpr hle] at h
          rw [← hfδ]
          exact h
        · exact .inl h)
      refine ⟨k + 1, C b * p, ?_, ?_⟩
      · rw [← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ hp
      · have hpoly : C (a ^ (k + 1)) * f = C b * (C (a ^ k) * (C (m.leadingCoeff (g e)) * f)) := by
          rw [pow_succ, hb, map_mul, map_mul]
          ring
        rw [hpoly, map_mul, map_mul, hs.symm, ← map_mul, hkp, ← map_mul]
  have : Module.Free A (restrictSupport A S) := Module.Free.of_basis (basisRestrictSupport A S)
  refine ⟨a, ha, flat_away_of_injective a (π.toLinearMap ∘ₗ (restrictSupport A S).subtype) ?_ ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨p, hp⟩ h
    by_contra hne
    have hp0 : p ≠ 0 := fun h0 => hne (by simp [h0])
    have hmem : m.degree p ∈ S := hp (m.degree_mem_support hp0)
    exact hmem (m.degree p) ⟨p, h, hp0, rfl⟩ le_rfl
  · intro r
    obtain ⟨f, rfl⟩ := hπ r
    obtain ⟨k, p, hp, hkp⟩ := key f
    refine ⟨k, ⟨p, hp⟩, ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply]
    rw [← hkp, ← map_smul, smul_eq_C_mul]

end SmoothFamily
