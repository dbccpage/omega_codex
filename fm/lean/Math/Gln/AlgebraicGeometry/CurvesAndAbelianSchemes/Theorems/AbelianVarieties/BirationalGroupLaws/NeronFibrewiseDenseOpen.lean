import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.FinitelyGenerated.GenericNoetherNormalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.BirationalGroupLaws.NeronGeneralizationInProduct
section
namespace FermatProofs.S_Algebra_FiniteType_exists_notMem_under_forall_trdeg_quotient_le

set_option autoImplicit false

open Polynomial

universe u v

namespace GenericTrdegBound

theorem isIntegral_map_of_forall_mem {R R' C C' : Type*} [CommRing R] [CommRing R'] [CommRing C] [CommRing C']
    [Algebra R C] [Algebra R' C'] (f : C →+* C') (D : Subalgebra R C) (D' : Subalgebra R' C')
    (hDD' : ∀ x ∈ D, f x ∈ D') {x : C} (hx : IsIntegral D x) : IsIntegral D' (f x) := by
  obtain ⟨p, hmonic, hp⟩ := hx
  let φ : D →+* D' := (f.comp (algebraMap D C)).codRestrict D'.toSubring
    (fun d => hDD' _ (by exact d.2))
  have hφ : (algebraMap D' C').comp φ = f.comp (algebraMap D C) := by
    ext d; rfl
  refine ⟨p.map φ, hmonic.map φ, ?_⟩
  rw [eval₂_map, hφ, ← hom_eval₂, hp, map_zero]

theorem isAlgebraic_of_smul {R A : Type*} [CommRing R] [IsDomain R] [Ring A] [Algebra R A] {z : A} {y : R}
    (hy : y ≠ 0) (h : IsAlgebraic R (y • z)) : IsAlgebraic R z :=
  IsAlgebraic.of_smul (mem_nonZeroDivisors_of_ne_zero hy) h

theorem main
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (𝔮 : Ideal B) [𝔮.IsPrime] :
    ∃ s : A, s ∉ 𝔮.under A ∧ ∀ (𝔔 : Ideal B) [𝔔.IsPrime], 𝔮 ≤ 𝔔 → s ∉ 𝔔.under A →
      Algebra.trdeg (A ⧸ 𝔔.under A) (B ⧸ 𝔔) ≤ Algebra.trdeg (A ⧸ 𝔮.under A) (B ⧸ 𝔮) := by
  classical
  set 𝔭 := 𝔮.under A with h𝔭

  haveI : Algebra.FiniteType (A ⧸ 𝔭) (B ⧸ 𝔮) := inferInstance
  obtain ⟨r, hr, d, z, hz, hint⟩ :=
    Algebra.exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType
      (R := A ⧸ 𝔭) (C := B ⧸ 𝔮)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hs : s ∉ 𝔭 := fun h => hr (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  refine ⟨s, hs, ?_⟩
  intro 𝔔 _ h𝔮𝔔 hs𝔔

  have hd : (d : Cardinal) ≤ Algebra.trdeg (A ⧸ 𝔭) (B ⧸ 𝔮) := by
    simpa using hz.lift_cardinalMk_le_trdeg
  refine le_trans ?_ hd

  set 𝔭' := 𝔔.under A with h𝔭'
  have h𝔭𝔭' : 𝔭 ≤ 𝔭' := Ideal.comap_mono h𝔮𝔔
  let πR : A ⧸ 𝔭 →+* A ⧸ 𝔭' := Ideal.Quotient.factor h𝔭𝔭'
  let πC : B ⧸ 𝔮 →+* B ⧸ 𝔔 := Ideal.Quotient.factor h𝔮𝔔
  have hπ : ∀ x : A ⧸ 𝔭, πC (algebraMap (A ⧸ 𝔭) (B ⧸ 𝔮) x) = algebraMap (A ⧸ 𝔭') (B ⧸ 𝔔) (πR x) := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have hr' : πR (Ideal.Quotient.mk 𝔭 s) ≠ 0 := by
    change Ideal.Quotient.mk 𝔭' s ≠ 0
    exact fun h => hs𝔔 (Ideal.Quotient.eq_zero_iff_mem.mp h)

  let z' : Fin d → B ⧸ 𝔔 := fun i => πC (z i)
  let D : Subalgebra (A ⧸ 𝔭) (B ⧸ 𝔮) := Algebra.adjoin (A ⧸ 𝔭) (Set.range z)
  let D' : Subalgebra (A ⧸ 𝔭') (B ⧸ 𝔔) := Algebra.adjoin (A ⧸ 𝔭') (Set.range z')
  have hDD' : ∀ x ∈ D, πC x ∈ D' := by
    intro x hx
    refine Algebra.adjoin_induction (hx := hx) ?_ ?_ ?_ ?_
    · rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
    · intro x; rw [hπ]; exact Subalgebra.algebraMap_mem _ _
    · intro x y _ _ hx hy; rw [map_add]; exact D'.add_mem hx hy
    · intro x y _ _ hx hy; rw [map_mul]; exact D'.mul_mem hx hy

  haveI : Algebra.IsAlgebraic D' (B ⧸ 𝔔) := by
    refine ⟨fun c' => ?_⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.factor_surjective h𝔮𝔔 c'
    change IsAlgebraic D' (πC c)
    obtain ⟨n, hn⟩ := hint c
    have h1 : IsIntegral D' (πC ((Ideal.Quotient.mk 𝔭 s) ^ n • c)) := isIntegral_map_of_forall_mem πC D D' hDD' hn
    simp only [Algebra.smul_def, map_pow, map_mul] at h1
    rw [hπ] at h1

    let ρ : D' := ⟨algebraMap (A ⧸ 𝔭') (B ⧸ 𝔔) (πR (Ideal.Quotient.mk 𝔭 s)) ^ n,
      D'.pow_mem (Subalgebra.algebraMap_mem _ _) n⟩
    have hρ : (ρ : B ⧸ 𝔔) ≠ 0 := by
      refine pow_ne_zero _ ?_
      rw [Ne, ← map_zero (algebraMap (A ⧸ 𝔭') (B ⧸ 𝔔)),
        (FaithfulSMul.algebraMap_injective (A ⧸ 𝔭') (B ⧸ 𝔔)).eq_iff]
      exact hr'
    have hρ' : ρ ≠ 0 := fun h => hρ (by rw [h]; rfl)
    have h2 : IsAlgebraic D' (ρ • πC c) := by
      rw [Algebra.smul_def]
      exact h1.isAlgebraic
    exact isAlgebraic_of_smul hρ' h2
  have hrange : Cardinal.mk (Set.range z') ≤ (d : Cardinal.{v}) := by
    simpa using Cardinal.mk_range_le_lift (f := z')
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk (A ⧸ 𝔭') (Set.range z')).trans hrange

end GenericTrdegBound

theorem solution
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (𝔮 : Ideal B) [𝔮.IsPrime] :
    ∃ s : A, s ∉ 𝔮.under A ∧ ∀ (𝔔 : Ideal B) [𝔔.IsPrime], 𝔮 ≤ 𝔔 → s ∉ 𝔔.under A →
      Algebra.trdeg (A ⧸ 𝔔.under A) (B ⧸ 𝔔) ≤ Algebra.trdeg (A ⧸ 𝔮.under A) (B ⧸ 𝔮) :=
  GenericTrdegBound.main 𝔮
end S_Algebra_FiniteType_exists_notMem_under_forall_trdeg_quotient_le
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem Algebra.FiniteType.exists_notMem_under_forall_trdeg_quotient_le
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (𝔮 : Ideal B) [𝔮.IsPrime] :
    ∃ s : A, s ∉ 𝔮.under A ∧ ∀ (𝔔 : Ideal B) [𝔔.IsPrime], 𝔮 ≤ 𝔔 → s ∉ 𝔔.under A →
      Algebra.trdeg (A ⧸ 𝔔.under A) (B ⧸ 𝔔) ≤ Algebra.trdeg (A ⧸ 𝔮.under A) (B ⧸ 𝔮) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_FiniteType_exists_notMem_under_forall_trdeg_quotient_le.solution
end
section
namespace FermatProofs.S_Algebra_TensorProduct_trdeg_quotient_le_and_mem_minimalPrimes_iff_of_mem_minimalPrimes

set_option autoImplicit false
set_option linter.unusedSectionVars false

open TensorProduct Polynomial

universe u

namespace TensorProductTrdeg

section General

theorem isAlgebraic_of_smul' {R A : Type*} [CommRing R] [IsDomain R] [Ring A] [Algebra R A] {z : A} {y : R}
    (hy : y ≠ 0) (h : IsAlgebraic R (y • z)) : IsAlgebraic R z :=
  IsAlgebraic.of_smul (mem_nonZeroDivisors_of_ne_zero hy) h

theorem isIntegral_map_of_forall_mem {R R' C C' : Type*} [CommRing R] [CommRing R'] [CommRing C] [CommRing C']
    [Algebra R C] [Algebra R' C'] (f : C →+* C') (D : Subalgebra R C) (D' : Subalgebra R' C')
    (hDD' : ∀ x ∈ D, f x ∈ D') {x : C} (hx : IsIntegral D x) : IsIntegral D' (f x) := by
  obtain ⟨p, hmonic, hp⟩ := hx
  let φ : D →+* D' := (f.comp (algebraMap D C)).codRestrict D'.toSubring
    (fun d => hDD' _ (by exact d.2))
  have hφ : (algebraMap D' C').comp φ = f.comp (algebraMap D C) := by
    ext d; rfl
  refine ⟨p.map φ, hmonic.map φ, ?_⟩
  rw [eval₂_map, hφ, ← hom_eval₂, hp, map_zero]

theorem isAlgebraic_quotient_of_noether {E₀ E₀' C C' : Type*} [CommRing E₀] [CommRing E₀'] [IsDomain E₀']
    [CommRing C] [CommRing C'] [IsDomain C']
    [Algebra E₀ C] [Algebra E₀' C'] [FaithfulSMul E₀' C'] (πR : E₀ →+* E₀') (πC : C →+* C')
    (hπ : ∀ x : E₀, πC (algebraMap E₀ C x) = algebraMap E₀' C' (πR x)) (hπsurj : Function.Surjective πC)
    {d : ℕ} (z : Fin d → C) (r : E₀) (hr : πR r ≠ 0)
    (hint : ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin E₀ (Set.range z)) (r ^ n • c)) :
    ∀ x ∈ (⊤ : Subalgebra E₀' C'), IsAlgebraic (Algebra.adjoin E₀' (Set.range (fun i => πC (z i)))) x := by
  intro c' _
  set D : Subalgebra E₀ C := Algebra.adjoin E₀ (Set.range z)
  set D' : Subalgebra E₀' C' := Algebra.adjoin E₀' (Set.range (fun i => πC (z i)))
  have hDD' : ∀ x ∈ D, πC x ∈ D' := by
    intro x hx
    refine Algebra.adjoin_induction (hx := hx) ?_ ?_ ?_ ?_
    · rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
    · intro x; rw [hπ]; exact Subalgebra.algebraMap_mem _ _
    · intro x y _ _ hx hy; rw [map_add]; exact D'.add_mem hx hy
    · intro x y _ _ hx hy; rw [map_mul]; exact D'.mul_mem hx hy
  obtain ⟨c, rfl⟩ := hπsurj c'
  obtain ⟨n, hn⟩ := hint c
  have h1 : IsIntegral D' (πC (r ^ n • c)) := isIntegral_map_of_forall_mem πC D D' hDD' hn
  simp only [Algebra.smul_def, map_pow, map_mul] at h1
  rw [hπ] at h1
  let ρ : D' := ⟨algebraMap E₀' C' (πR r) ^ n, D'.pow_mem (Subalgebra.algebraMap_mem _ _) n⟩
  have hρ : (ρ : C') ≠ 0 := by
    refine pow_ne_zero _ ?_
    rw [Ne, ← map_zero (algebraMap E₀' C'), (FaithfulSMul.algebraMap_injective E₀' C').eq_iff]
    exact hr
  have hρ' : ρ ≠ 0 := fun h => hρ (by rw [h]; rfl)
  have h2 : IsAlgebraic D' (ρ • πC c) := by
    rw [Algebra.smul_def]
    exact h1.isAlgebraic
  exact isAlgebraic_of_smul' hρ' h2

theorem exists_monic_aeval_eq_zero_coeff_ne_zero {D C : Type*} [CommRing D] [CommRing C] [IsDomain C] [Algebra D C]
    {y : C} (hy : y ≠ 0) (hint : IsIntegral D y) :
    ∃ p : D[X], p.Monic ∧ aeval y p = 0 ∧ p.coeff 0 ≠ 0 := by
  classical

  have hex : ∃ n : ℕ, ∃ p : D[X], p.Monic ∧ aeval y p = 0 ∧ p.natDegree = n := by
    obtain ⟨p, hp, hpy⟩ := hint
    exact ⟨p.natDegree, p, hp, by rwa [aeval_def], rfl⟩
  obtain ⟨p, hp, hpy, hpn⟩ := Nat.find_spec hex
  have hmin : ∀ q : D[X], q.Monic → aeval y q = 0 → p.natDegree ≤ q.natDegree := by
    intro q hq hqy
    rw [hpn]
    exact Nat.find_min' hex ⟨q, hq, hqy, rfl⟩
  refine ⟨p, hp, hpy, fun h0 => ?_⟩

  have hp' : X * p.divX = p := by
    have := X_mul_divX_add p
    rw [h0, map_zero, add_zero] at this
    exact this
  have hnd : p.natDegree ≠ 0 := by
    intro h
    have h1 : p = 1 := hp.natDegree_eq_zero.mp h
    rw [h1] at hpy
    simp at hpy
  have hdiv_monic : p.divX.Monic := by
    have h := hp
    rw [← hp'] at h
    exact Monic.of_mul_monic_left monic_X h
  have hdiv_deg : p.divX.natDegree < p.natDegree := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  have hdiv_y : aeval y p.divX = 0 := by
    have h := hpy
    rw [← hp', map_mul, aeval_X] at h
    exact (mul_eq_zero.mp h).resolve_left hy
  exact absurd (hmin _ hdiv_monic hdiv_y) (not_le.mpr hdiv_deg)

end General

section StrictDrop

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3200000 in

theorem trdeg_quotient_lt_of_lt [Algebra.FiniteType A B] (𝔭 : Ideal A) [𝔭.IsPrime] (Q 𝔓 : Ideal B) [Q.IsPrime]
    [𝔓.IsPrime] [Q.LiesOver 𝔭] [𝔓.LiesOver 𝔭] (hlt : Q < 𝔓) :
    Algebra.trdeg (A ⧸ 𝔭) (B ⧸ 𝔓) < Algebra.trdeg (A ⧸ 𝔭) (B ⧸ Q) := by
  classical

  haveI : Algebra.FiniteType (A ⧸ 𝔭) (B ⧸ Q) := by
    have h : 𝔭 = Q.under A := Q.over_def 𝔭
    subst h
    infer_instance
  obtain ⟨r, hr, e, z, hz, hint⟩ :=
    Algebra.exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType
      (R := A ⧸ 𝔭) (C := B ⧸ Q)

  have halgC : Algebra.IsAlgebraic (Algebra.adjoin (A ⧸ 𝔭) (Set.range z)) (B ⧸ Q) := by
    have h := isAlgebraic_quotient_of_noether (E₀ := A ⧸ 𝔭) (E₀' := A ⧸ 𝔭) (C := B ⧸ Q) (C' := B ⧸ Q)
      (RingHom.id _) (RingHom.id _) (fun _ => rfl) Function.surjective_id z r hr hint
    exact ⟨fun x => h x trivial⟩
  have hbasis : IsTranscendenceBasis (A ⧸ 𝔭) z := hz.isTranscendenceBasis_iff_isAlgebraic.mpr halgC
  have he : (e : Cardinal.{u}) = Algebra.trdeg (A ⧸ 𝔭) (B ⧸ Q) := by
    have h := hbasis.lift_cardinalMk_eq_trdeg
    simpa using h
  rw [← he]

  let π : B ⧸ Q →+* B ⧸ 𝔓 := Ideal.Quotient.factor hlt.le
  have hπ : ∀ x : A ⧸ 𝔭, π (algebraMap (A ⧸ 𝔭) (B ⧸ Q) x) = algebraMap (A ⧸ 𝔭) (B ⧸ 𝔓) x := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have hπsurj : Function.Surjective π := Ideal.Quotient.factor_surjective hlt.le

  let z' : Fin e → B ⧸ 𝔓 := fun i => π (z i)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (A ⧸ 𝔭) (Set.range z')) (B ⧸ 𝔓) := by
    have h := isAlgebraic_quotient_of_noether (E₀ := A ⧸ 𝔭) (E₀' := A ⧸ 𝔭) (C := B ⧸ Q) (C' := B ⧸ 𝔓)
      (RingHom.id _) π hπ hπsurj z r hr hint
    exact ⟨fun x => h x trivial⟩

  obtain ⟨t, ht, htb⟩ := (isAlgebraic_iff_exists_isTranscendenceBasis_subset (R := A ⧸ 𝔭) (A := B ⧸ 𝔓)
    (s := Set.range z')).mp halg
  have htcard : Cardinal.mk t = Algebra.trdeg (A ⧸ 𝔭) (B ⧸ 𝔓) := htb.cardinalMk_eq_trdeg

  have hdep : ¬ AlgebraicIndependent (A ⧸ 𝔭) z' := by
    intro hind

    obtain ⟨b, hb𝔓, hbQ⟩ := Set.exists_of_ssubset hlt
    have hc0 : Ideal.Quotient.mk Q b ≠ 0 := fun h => hbQ (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hcπ : π (Ideal.Quotient.mk Q b) = 0 := by
      change Ideal.Quotient.mk 𝔓 b = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hb𝔓
    obtain ⟨n, hn⟩ := hint (Ideal.Quotient.mk Q b)
    have hy0 : r ^ n • Ideal.Quotient.mk Q b ≠ 0 := by
      rw [Algebra.smul_def, map_pow]
      refine mul_ne_zero (pow_ne_zero _ ?_) hc0
      rw [Ne, ← map_zero (algebraMap (A ⧸ 𝔭) (B ⧸ Q)), (FaithfulSMul.algebraMap_injective (A ⧸ 𝔭) (B ⧸ Q)).eq_iff]
      exact hr
    have hyπ : π (r ^ n • Ideal.Quotient.mk Q b) = 0 := by
      rw [Algebra.smul_def, map_mul, hcπ, mul_zero]
    obtain ⟨p, hpm, hpy, hp0⟩ := exists_monic_aeval_eq_zero_coeff_ne_zero hy0 hn

    have hker : π (algebraMap _ (B ⧸ Q) (p.coeff 0)) = 0 := by
      have h := X_mul_divX_add p
      have h2 : aeval (r ^ n • Ideal.Quotient.mk Q b) (X * p.divX + C (p.coeff 0)) = 0 := by rw [h]; exact hpy
      rw [map_add, map_mul, aeval_X, aeval_C] at h2
      have h3 := eq_neg_of_add_eq_zero_right h2
      rw [h3, map_neg, map_mul, hyπ, zero_mul, neg_zero]

    have hcomp : (π.comp (algebraMap (Algebra.adjoin (A ⧸ 𝔭) (Set.range z)) (B ⧸ Q))).comp
        (hz.aevalEquiv : MvPolynomial (Fin e) (A ⧸ 𝔭) →+* Algebra.adjoin (A ⧸ 𝔭) (Set.range z)) =
        (MvPolynomial.aeval (R := A ⧸ 𝔭) z').toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro x
        change π (algebraMap _ (B ⧸ Q) (hz.aevalEquiv (MvPolynomial.C x))) = MvPolynomial.aeval z' (MvPolynomial.C x)
        rw [hz.algebraMap_aevalEquiv, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
        exact hπ x
      · intro i
        change π (algebraMap _ (B ⧸ Q) (hz.aevalEquiv (MvPolynomial.X i))) = MvPolynomial.aeval z' (MvPolynomial.X i)
        rw [hz.algebraMap_aevalEquiv, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have hinj : Function.Injective (π.comp (algebraMap (Algebra.adjoin (A ⧸ 𝔭) (Set.range z)) (B ⧸ Q))) := by
      have h1 : Function.Injective ((π.comp (algebraMap (Algebra.adjoin (A ⧸ 𝔭) (Set.range z)) (B ⧸ Q))).comp
          (hz.aevalEquiv : MvPolynomial (Fin e) (A ⧸ 𝔭) →+* Algebra.adjoin (A ⧸ 𝔭) (Set.range z))) := by
        rw [hcomp]
        exact algebraicIndependent_iff_injective_aeval.mp hind
      exact Function.Injective.of_comp_right (f := π.comp (algebraMap _ (B ⧸ Q))) h1 hz.aevalEquiv.surjective
    have h0 : p.coeff 0 = 0 := by
      apply hinj
      rw [RingHom.comp_apply, hker, map_zero]
    exact hp0 h0

  have hfin : (Set.range z').Finite := Set.finite_range z'
  have htfin : t.Finite := hfin.subset ht
  have h1 : Cardinal.mk t ≤ Cardinal.mk (Set.range z') := Cardinal.mk_le_mk_of_subset ht
  have h2 : Cardinal.mk (Set.range z') ≤ (e : Cardinal.{u}) := by
    simpa using Cardinal.mk_range_le_lift (f := z')
  rw [← htcard]
  refine lt_of_le_of_ne (h1.trans h2) fun heq => hdep ?_

  have hrange : Cardinal.mk (Set.range z') = (e : Cardinal.{u}) := le_antisymm h2 (heq ▸ h1)
  have hncard_t : (t.ncard : Cardinal.{u}) = e := by rw [Set.cast_ncard htfin]; exact heq
  have hncard_r : ((Set.range z').ncard : Cardinal.{u}) = e := by rw [Set.cast_ncard hfin]; exact hrange
  have hnt : t.ncard = e := by exact_mod_cast hncard_t
  have hnr : (Set.range z').ncard = e := by exact_mod_cast hncard_r
  have hteq : t = Set.range z' := Set.eq_of_subset_of_ncard_le ht (by rw [hnt, hnr]) hfin
  have hzinj : Function.Injective z' := by
    have h : (Finset.image z' Finset.univ).card = (Finset.univ : Finset (Fin e)).card := by
      rw [← Set.ncard_coe_finset (Finset.image z' Finset.univ), Finset.coe_image, Finset.coe_univ,
        Set.image_univ, hnr, Finset.card_univ, Fintype.card_fin]
    have h' := Finset.card_image_iff.mp h
    rwa [Finset.coe_univ, Set.injOn_univ] at h'
  subst hteq
  exact (algebraicIndependent_subtype_range hzinj).mp htb.1

end StrictDrop

section Le

set_option maxHeartbeats 6400000 in

theorem trdeg_le_of_generated {k₀ E₀ L₀ T : Type u} [CommRing k₀] [IsDomain k₀] [CommRing E₀] [CommRing L₀]
    [IsDomain L₀] [CommRing T] [IsDomain T] [Algebra k₀ E₀] [Algebra k₀ L₀] [FaithfulSMul k₀ L₀] [Algebra E₀ T]
    [Algebra k₀ T] [IsScalarTower k₀ E₀ T] (ι : L₀ →ₐ[k₀] T) (hι : Function.Injective ι)
    (hgen : ∀ t : T, t ∈ Algebra.adjoin E₀ (Set.range ι)) :
    Algebra.trdeg E₀ T ≤ Algebra.trdeg k₀ L₀ := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k₀ L₀
  let K₁ : Subalgebra k₀ L₀ := Algebra.adjoin k₀ s
  let K₂ : Subalgebra k₀ T := K₁.map ι
  let D₁ : Subalgebra E₀ T := Algebra.adjoin E₀ (ι '' s)
  have hK : Algebra.IsAlgebraic K₁ L₀ := by
    have h := hs.isAlgebraic
    rwa [Subtype.range_coe_subtype, Set.setOf_mem_eq] at h

  have hA1 : ∀ ℓ : L₀, IsAlgebraic K₂ (ι ℓ) := by
    intro ℓ
    exact (hK.isAlgebraic ℓ).ringHom_of_comp_eq (ι.subalgebraMap K₁) ι
      (fun x y hxy => Subtype.ext (hι (congrArg (fun z : K₂ => (z : T)) hxy))) (RingHom.ext fun _ => rfl)
  have hK₂D₁ : K₂ ≤ D₁.restrictScalars k₀ := by
    change K₁.map ι ≤ _
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le fun x hx => ?_
    exact (Subalgebra.mem_restrictScalars k₀).mpr (Algebra.subset_adjoin hx)
  have hA1' : ∀ ℓ : L₀, IsAlgebraic D₁ (ι ℓ) := by
    intro ℓ
    exact (hA1 ℓ).ringHom_of_comp_eq (Subalgebra.inclusion hK₂D₁) (RingHom.id T)
      (Subalgebra.inclusion_injective hK₂D₁) (RingHom.ext fun _ => rfl)

  have hadj : ∀ x ∈ Algebra.adjoin D₁ (Set.range ι), IsAlgebraic D₁ x :=
    Algebra.isAlgebraic_adjoin_iff.mpr (by rintro _ ⟨ℓ, rfl⟩; exact hA1' ℓ)
  have hle : ∀ x : T, x ∈ Algebra.adjoin E₀ (Set.range ι) → x ∈ Algebra.adjoin D₁ (Set.range ι) := by
    intro x hx
    refine Algebra.adjoin_induction (hx := hx) ?_ ?_ ?_ ?_
    · intro y hy; exact Algebra.subset_adjoin hy
    · intro e
      have : algebraMap E₀ T e = algebraMap D₁ T (algebraMap E₀ D₁ e) := rfl
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    · intro _ _ _ _ hx hy; exact Subalgebra.add_mem _ hx hy
    · intro _ _ _ _ hx hy; exact Subalgebra.mul_mem _ hx hy
  haveI : Algebra.IsAlgebraic D₁ T := ⟨fun t => hadj t (hle t (hgen t))⟩
  calc Algebra.trdeg E₀ T ≤ Cardinal.mk (ι '' s) := Algebra.IsAlgebraic.trdeg_le_cardinalMk E₀ (ι '' s)
    _ ≤ Cardinal.mk s := Cardinal.mk_image_le
    _ = Algebra.trdeg k₀ L₀ := hs.cardinalMk_eq_trdeg

variable {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']

theorem includeRight_algebraMap (r : R) :
    (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom (algebraMap R A' r) =
      algebraMap R (A ⊗[R] A') r :=
  (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).commutes r

theorem trdeg_le (𝔓 : Ideal (A ⊗[R] A')) [𝔓.IsPrime] (𝔭 : Ideal A) [𝔭.IsPrime] [𝔓.LiesOver 𝔭]
    (𝔭' : Ideal A') [𝔭'.IsPrime]
    (h𝔭' : 𝔭' = 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom)
    (𝔫 : Ideal R) [𝔫.IsPrime] [𝔭'.LiesOver 𝔫] [𝔭.LiesOver 𝔫] :
    Algebra.trdeg (A ⧸ 𝔭) ((A ⊗[R] A') ⧸ 𝔓) ≤ Algebra.trdeg (R ⧸ 𝔫) (A' ⧸ 𝔭') := by
  classical
  let inR : A' →+* A ⊗[R] A' := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom

  haveI hPn : (𝔓 : Ideal (A ⊗[R] A')).LiesOver 𝔫 := by
    constructor
    rw [Ideal.LiesOver.over (P := 𝔭) (p := 𝔫), Ideal.LiesOver.over (P := 𝔓) (p := 𝔭), Ideal.under_under]
  haveI : IsScalarTower (R ⧸ 𝔫) (A ⧸ 𝔭) ((A ⊗[R] A') ⧸ 𝔓) := by
    refine IsScalarTower.of_algebraMap_eq fun κ => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective κ
    rfl

  let ιLT : A' ⧸ 𝔭' →+* (A ⊗[R] A') ⧸ 𝔓 := Ideal.quotientMap 𝔓 inR (le_of_eq h𝔭')
  have hιLT : ∀ a' : A', ιLT (Ideal.Quotient.mk 𝔭' a') = Ideal.Quotient.mk 𝔓 (inR a') := fun _ => rfl
  have hιLT_inj : Function.Injective ιLT := Ideal.quotientMap_injective' (le_of_eq h𝔭'.symm)
  have hcompat : ∀ κ : R ⧸ 𝔫, ιLT (algebraMap (R ⧸ 𝔫) (A' ⧸ 𝔭') κ) =
      (algebraMap (R ⧸ 𝔫) ((A ⊗[R] A') ⧸ 𝔓) : (R ⧸ 𝔫) →+* ((A ⊗[R] A') ⧸ 𝔓)) κ := by
    intro κ
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective κ
    change ιLT (Ideal.Quotient.mk 𝔭' (algebraMap R A' r)) = Ideal.Quotient.mk 𝔓 (algebraMap R (A ⊗[R] A') r)
    rw [hιLT, includeRight_algebraMap]
  let ιLTₐ : (A' ⧸ 𝔭') →ₐ[R ⧸ 𝔫] ((A ⊗[R] A') ⧸ 𝔓) := { ιLT with commutes' := hcompat }
  refine trdeg_le_of_generated ιLTₐ hιLT_inj fun t => ?_

  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective t
  induction b using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subalgebra.zero_mem _
  | tmul a a' =>
    have h1 : a ⊗ₜ[R] a' = algebraMap A (A ⊗[R] A') a * inR a' := by
      change a ⊗ₜ[R] a' = (a ⊗ₜ[R] 1) * ((1 : A) ⊗ₜ[R] a')
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1, map_mul]
    refine Subalgebra.mul_mem _ ?_ (Algebra.subset_adjoin ⟨Ideal.Quotient.mk 𝔭' a', hιLT a'⟩)
    exact Subalgebra.algebraMap_mem (Algebra.adjoin (A ⧸ 𝔭) (Set.range ιLTₐ)) (Ideal.Quotient.mk 𝔭 a)
  | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy

end Le

section GoingDown

theorem flat_of_faithfulSMul_field (K' L : Type u) [CommRing K'] [IsDomain K'] [Field L] [Algebra K' L]
    [FaithfulSMul K' L] : Module.Flat K' L := by
  letI : Algebra (FractionRing K') L :=
    (IsFractionRing.lift (FaithfulSMul.algebraMap_injective K' L)).toAlgebra
  haveI : IsScalarTower K' (FractionRing K') L :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective K' L) x).symm
  haveI : Module.Flat K' (FractionRing K') := IsLocalization.flat (FractionRing K') (nonZeroDivisors K')
  exact Module.Flat.trans K' (FractionRing K') L

theorem under_eq_bot_of_forall {S' D : Type u} [CommRing S'] [IsDomain S'] [CommRing D] [Algebra S' D]
    [Algebra.HasGoingDown S' D] (P₂ : Ideal D) [P₂.IsPrime]
    (hmin : ∀ P' : Ideal D, P'.IsPrime → P' ≤ P₂ → P'.under S' = ⊥ → P' = P₂) : P₂.under S' = ⊥ := by
  by_contra h
  have hlt : (⊥ : Ideal S') < P₂.under S' := bot_lt_iff_ne_bot.mpr h
  obtain ⟨P', hP', hP'prime, hP'over⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (p := (⊥ : Ideal S'))
    (q := P₂.under S') P₂ hlt
  have h1 : P'.under S' = ⊥ := (hP'over.over).symm
  exact (ne_of_lt hP') (hmin P' hP'prime hP'.le h1)

end GoingDown

section Ge

variable {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']

set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12800000 in
theorem le_trdeg_of_mem_minimalPrimes [Algebra.FiniteType R A']
    (𝔓 : Ideal (A ⊗[R] A')) [𝔓.IsPrime] (𝔭 : Ideal A) [𝔭.IsPrime] [𝔓.LiesOver 𝔭]
    (𝔭' : Ideal A') [𝔭'.IsPrime]
    (h𝔭' : 𝔭' = 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom)
    (𝔫 : Ideal R) [𝔫.IsPrime] [𝔭'.LiesOver 𝔫] [𝔭.LiesOver 𝔫]
    (hmin : 𝔓 ∈ ((𝔭.map (algebraMap A (A ⊗[R] A'))).minimalPrimes)) :
    Algebra.trdeg (R ⧸ 𝔫) (A' ⧸ 𝔭') ≤ Algebra.trdeg (A ⧸ 𝔭) ((A ⊗[R] A') ⧸ 𝔓) := by
  classical
  let inR : A' →+* A ⊗[R] A' := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom
  have hinR : ∀ a', inR a' = (1 : A) ⊗ₜ[R] a' := fun _ => rfl

  haveI : Algebra.FiniteType (R ⧸ 𝔫) (A' ⧸ 𝔭') := by
    have h : 𝔫 = 𝔭'.under R := Ideal.LiesOver.over
    subst h
    infer_instance
  obtain ⟨r₀, hr₀, d, w, hw, hint⟩ :=
    Algebra.exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType
      (R := R ⧸ 𝔫) (C := A' ⧸ 𝔭')
  have halgL : Algebra.IsAlgebraic (Algebra.adjoin (R ⧸ 𝔫) (Set.range w)) (A' ⧸ 𝔭') := by
    have h := isAlgebraic_quotient_of_noether (E₀ := R ⧸ 𝔫) (E₀' := R ⧸ 𝔫) (C := A' ⧸ 𝔭') (C' := A' ⧸ 𝔭')
      (RingHom.id _) (RingHom.id _) (fun _ => rfl) Function.surjective_id w r₀ hr₀ hint
    exact ⟨fun x => h x trivial⟩
  have hbasis : IsTranscendenceBasis (R ⧸ 𝔫) w := hw.isTranscendenceBasis_iff_isAlgebraic.mpr halgL
  have hd : (d : Cardinal.{u}) = Algebra.trdeg (R ⧸ 𝔫) (A' ⧸ 𝔭') := by
    have h := hbasis.lift_cardinalMk_eq_trdeg
    simpa using h
  rw [← hd]

  let K' := MvPolynomial (Fin d) (R ⧸ 𝔫)
  let S' := MvPolynomial (Fin d) (A ⧸ 𝔭)
  let L := 𝔭'.ResidueField
  let jS : K' →+* S' := MvPolynomial.map (algebraMap (R ⧸ 𝔫) (A ⧸ 𝔭))
  let jL : K' →+* L := (algebraMap (A' ⧸ 𝔭') L).comp (MvPolynomial.aeval w).toRingHom
  have hjL_inj : Function.Injective jL :=
    (IsFractionRing.injective (A' ⧸ 𝔭') L).comp (algebraicIndependent_iff_injective_aeval.mp hw)
  letI algKS : Algebra K' S' := jS.toAlgebra
  letI algKL : Algebra K' L := jL.toAlgebra
  haveI : FaithfulSMul K' L := (faithfulSMul_iff_algebraMap_injective K' L).mpr hjL_inj
  haveI : Module.Flat K' L := flat_of_faithfulSMul_field K' L
  haveI : Module.Flat S' (S' ⊗[K'] L) := inferInstance
  haveI : Algebra.HasGoingDown S' (S' ⊗[K'] L) := inferInstance

  let φBΩ : (A ⊗[R] A') →+* 𝔓.ResidueField := algebraMap (A ⊗[R] A') 𝔓.ResidueField
  let φTΩ := Ideal.Quotient.lift 𝔓 φBΩ (fun b hb => Ideal.algebraMap_residueField_eq_zero.mpr hb)
  have hφTΩ : ∀ b, φTΩ (Ideal.Quotient.mk 𝔓 b) = φBΩ b := fun _ => rfl
  let φE : (A ⧸ 𝔭) →+* 𝔓.ResidueField := Ideal.Quotient.lift 𝔭 (φBΩ.comp (algebraMap A (A ⊗[R] A')))
    (fun a ha => by
      rw [RingHom.comp_apply]
      exact Ideal.algebraMap_residueField_eq_zero.mpr
        (Ideal.mem_comap.mp (by rw [← Ideal.under_def, ← Ideal.LiesOver.over (P := 𝔓) (p := 𝔭)]; exact ha)))
  have hφE : ∀ a : A, φE (Ideal.Quotient.mk 𝔭 a) = φBΩ (algebraMap A (A ⊗[R] A') a) := fun _ => rfl
  let φL : L →+* 𝔓.ResidueField := Ideal.ResidueField.map 𝔭' 𝔓 inR h𝔭'
  have hφL : ∀ a' : A', φL (algebraMap (A' ⧸ 𝔭') L (Ideal.Quotient.mk 𝔭' a')) = φBΩ (inR a') := by
    intro a'
    exact Ideal.ResidueField.map_algebraMap 𝔭' 𝔓 inR h𝔭' a'

  choose wt hwt using fun i => Ideal.Quotient.mk_surjective (I := 𝔭') (w i)
  let ω : Fin d → 𝔓.ResidueField := fun i => φBΩ (inR (wt i))
  let φS : S' →+* 𝔓.ResidueField := MvPolynomial.eval₂Hom φE ω

  have hRR : ∀ r : R, φE (algebraMap (R ⧸ 𝔫) (A ⧸ 𝔭) (Ideal.Quotient.mk 𝔫 r)) =
      φL (algebraMap (A' ⧸ 𝔭') L (algebraMap (R ⧸ 𝔫) (A' ⧸ 𝔭') (Ideal.Quotient.mk 𝔫 r))) := by
    intro r
    change φE (Ideal.Quotient.mk 𝔭 (algebraMap R A r)) =
      φL (algebraMap (A' ⧸ 𝔭') L (Ideal.Quotient.mk 𝔭' (algebraMap R A' r)))
    rw [hφE, hφL, includeRight_algebraMap]
    rfl
  have hSK : φS.comp jS = φL.comp jL := by
    apply MvPolynomial.ringHom_ext
    · intro κ
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective κ
      change φS (MvPolynomial.map _ (MvPolynomial.C _)) = φL (algebraMap (A' ⧸ 𝔭') L (MvPolynomial.aeval w (MvPolynomial.C _)))
      rw [MvPolynomial.map_C, MvPolynomial.algHom_C]
      change (MvPolynomial.eval₂Hom φE ω) (MvPolynomial.C _) = _
      rw [MvPolynomial.eval₂Hom_C]
      exact hRR r
    · intro i
      change φS (MvPolynomial.map _ (MvPolynomial.X i)) = φL (algebraMap (A' ⧸ 𝔭') L (MvPolynomial.aeval w (MvPolynomial.X i)))
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X, ← hwt i, hφL]
      exact MvPolynomial.eval₂Hom_X' φE ω i
  letI algKΩ : Algebra K' 𝔓.ResidueField := (φS.comp jS).toAlgebra
  let φSₐ : S' →ₐ[K'] 𝔓.ResidueField := { φS with commutes' := fun _ => rfl }
  let φLₐ : L →ₐ[K'] 𝔓.ResidueField :=
    { φL with commutes' := fun κ => (RingHom.congr_fun hSK κ).symm }
  let Φ : S' ⊗[K'] L →ₐ[K'] 𝔓.ResidueField := Algebra.TensorProduct.lift φSₐ φLₐ (fun _ _ => Commute.all _ _)
  have hΦ : ∀ (x : S') (y : L), Φ (x ⊗ₜ[K'] y) = φS x * φL y := fun x y => Algebra.TensorProduct.lift_tmul _ _ _ x y
  let P₂ : Ideal (S' ⊗[K'] L) := RingHom.ker Φ.toRingHom
  haveI : P₂.IsPrime := RingHom.ker_isPrime _

  haveI : SMulCommClass K' R S' := ⟨fun κ r x => by simp only [Algebra.smul_def]; ring⟩
  let iS : S' →+* S' ⊗[K'] L := algebraMap S' (S' ⊗[K'] L)
  have hiS : ∀ x, iS x = x ⊗ₜ[K'] (1 : L) := fun _ => rfl
  let iL : L →+* S' ⊗[K'] L := (Algebra.TensorProduct.includeRight (R := K') (A := S') (B := L)).toRingHom
  have hiL : ∀ y, iL y = (1 : S') ⊗ₜ[K'] y := fun _ => rfl
  let ψA₀ : A →+* S' ⊗[K'] L := iS.comp (MvPolynomial.C.comp (Ideal.Quotient.mk 𝔭))
  let ψA'₀ : A' →+* S' ⊗[K'] L := iL.comp ((algebraMap (A' ⧸ 𝔭') L).comp (Ideal.Quotient.mk 𝔭'))

  have hKtmul : ∀ κ : K', (jS κ) ⊗ₜ[K'] (1 : L) = (1 : S') ⊗ₜ[K'] (jL κ) := by
    intro κ
    have h1 : jS κ = κ • (1 : S') := by rw [Algebra.smul_def, mul_one]; rfl
    have h2 : jL κ = κ • (1 : L) := by rw [Algebra.smul_def, mul_one]; rfl
    rw [h1, h2, TensorProduct.smul_tmul]
  have hRD : ∀ r : R, ψA₀ (algebraMap R A r) = ψA'₀ (algebraMap R A' r) := by
    intro r
    change iS (MvPolynomial.C (Ideal.Quotient.mk 𝔭 (algebraMap R A r))) =
      iL (algebraMap (A' ⧸ 𝔭') L (Ideal.Quotient.mk 𝔭' (algebraMap R A' r)))
    have h1 : MvPolynomial.C (Ideal.Quotient.mk 𝔭 (algebraMap R A r)) = jS (MvPolynomial.C (Ideal.Quotient.mk 𝔫 r)) := by
      rw [MvPolynomial.map_C]; rfl
    have h2 : algebraMap (A' ⧸ 𝔭') L (Ideal.Quotient.mk 𝔭' (algebraMap R A' r)) =
        jL (MvPolynomial.C (Ideal.Quotient.mk 𝔫 r)) := by
      change _ = algebraMap (A' ⧸ 𝔭') L (MvPolynomial.aeval w (MvPolynomial.C _))
      rw [MvPolynomial.algHom_C]; rfl
    rw [h1, h2, hiS, hiL, hKtmul]
  have hψA₀R : ∀ r : R, ψA₀ (algebraMap R A r) = algebraMap R (S' ⊗[K'] L) r := by
    intro r
    rw [Algebra.TensorProduct.algebraMap_apply]
    rfl
  let ψAₐ : A →ₐ[R] S' ⊗[K'] L := { ψA₀ with commutes' := hψA₀R }
  let ψA'ₐ : A' →ₐ[R] S' ⊗[K'] L := { ψA'₀ with commutes' := fun r => by rw [← hψA₀R, hRD]; rfl }
  let ψ : A ⊗[R] A' →+* S' ⊗[K'] L :=
    (Algebra.TensorProduct.lift ψAₐ ψA'ₐ (fun _ _ => Commute.all _ _)).toRingHom
  have hψ : ∀ (a : A) (a' : A'), ψ (a ⊗ₜ[R] a') = ψA₀ a * ψA'₀ a' := fun a a' =>
    Algebra.TensorProduct.lift_tmul ψAₐ ψA'ₐ _ a a'
  have hψinR : ∀ a', ψ (inR a') = ψA'₀ a' := by
    intro a'; rw [hinR, hψ, map_one, one_mul]
  have hψA : ∀ a, ψ (algebraMap A (A ⊗[R] A') a) = ψA₀ a := by
    intro a
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hψ, map_one, mul_one]

  have hΦψA : ∀ a : A, Φ (ψA₀ a) = φBΩ (algebraMap A (A ⊗[R] A') a) := by
    intro a
    change Φ ((MvPolynomial.C (Ideal.Quotient.mk 𝔭 a)) ⊗ₜ[K'] (1 : L)) = _
    rw [hΦ, map_one, mul_one, ← hφE]
    exact MvPolynomial.eval₂Hom_C φE ω _
  have hΦψA' : ∀ a' : A', Φ (ψA'₀ a') = φBΩ (inR a') := by
    intro a'
    change Φ ((1 : S') ⊗ₜ[K'] (algebraMap (A' ⧸ 𝔭') L (Ideal.Quotient.mk 𝔭' a'))) = _
    rw [hΦ, map_one, one_mul, hφL]
  have hΦψ : ∀ b : A ⊗[R] A', Φ (ψ b) = φBΩ b := by
    intro b
    induction b using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul a a' =>
      rw [hψ, map_mul, hΦψA, hΦψA', ← map_mul]
      congr 1
      rw [hinR, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  have hcomapP₂ : P₂.comap ψ = 𝔓 := by
    ext b
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change Φ (ψ b) = 0 ↔ b ∈ 𝔓
    rw [hΦψ]
    exact Ideal.algebraMap_residueField_eq_zero

  have hden : ∀ z : S' ⊗[K'] L, ∃ σ : A', σ ∉ 𝔭' ∧ ∃ b : A ⊗[R] A', ψA'₀ σ * z = ψ b := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨1, fun h => Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), 0, by
        rw [mul_zero, map_zero]⟩
    | tmul x ℓ =>
      obtain ⟨num, den, hden, hℓ⟩ := IsFractionRing.div_surjective (A := A' ⧸ 𝔭') ℓ
      obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective num
      obtain ⟨σ, rfl⟩ := Ideal.Quotient.mk_surjective den
      have hσ : σ ∉ 𝔭' := fun h => by
        have : (Ideal.Quotient.mk 𝔭' σ) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
        rw [this] at hden
        exact zero_notMem_nonZeroDivisors hden
      have hσ0 : algebraMap (A' ⧸ 𝔭') L (Ideal.Quotient.mk 𝔭' σ) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hden

      have hx : ∃ b : A ⊗[R] A', x ⊗ₜ[K'] (algebraMap (A' ⧸ 𝔭') L (Ideal.Quotient.mk 𝔭' a₁)) = ψ b := by
        induction x using MvPolynomial.induction_on with
        | C e =>
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective e
          refine ⟨a ⊗ₜ[R] a₁, ?_⟩
          rw [hψ]
          change _ = iS (MvPolynomial.C (Ideal.Quotient.mk 𝔭 a)) *
            iL (algebraMap (A' ⧸ 𝔭') L (Ideal.Quotient.mk 𝔭' a₁))
          rw [hiS, hiL, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        | add p q hp hq =>
          obtain ⟨b₁, hb₁⟩ := hp
          obtain ⟨b₂, hb₂⟩ := hq
          exact ⟨b₁ + b₂, by rw [TensorProduct.add_tmul, hb₁, hb₂, map_add]⟩
        | mul_X p i hp =>
          obtain ⟨b, hb⟩ := hp
          refine ⟨b * inR (wt i), ?_⟩
          have hX : (MvPolynomial.X i : S') ⊗ₜ[K'] (1 : L) = ψ (inR (wt i)) := by
            rw [hψinR]
            change _ = iL (algebraMap (A' ⧸ 𝔭') L (Ideal.Quotient.mk 𝔭' (wt i)))
            rw [hiL, hwt i]
            have h1 : (MvPolynomial.X i : S') = jS (MvPolynomial.X i) := (MvPolynomial.map_X _ i).symm
            have h2 : algebraMap (A' ⧸ 𝔭') L (w i) = jL (MvPolynomial.X i) := by
              change _ = algebraMap (A' ⧸ 𝔭') L (MvPolynomial.aeval w (MvPolynomial.X i))
              rw [MvPolynomial.aeval_X]
            rw [h1, h2, hKtmul]
          rw [map_mul, ← hb, ← hX, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      obtain ⟨b, hb⟩ := hx
      refine ⟨σ, hσ, b, ?_⟩
      change iL (algebraMap (A' ⧸ 𝔭') L (Ideal.Quotient.mk 𝔭' σ)) * (x ⊗ₜ[K'] ℓ) = ψ b
      rw [hiL, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← hb, ← hℓ, mul_div_cancel₀ _ hσ0]
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨σ₁, hσ₁, b₁, hb₁⟩ := h₁
      obtain ⟨σ₂, hσ₂, b₂, hb₂⟩ := h₂
      refine ⟨σ₁ * σ₂, fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hσ₁ hσ₂,
        inR σ₂ * b₁ + inR σ₁ * b₂, ?_⟩
      rw [map_mul, mul_add, map_add, map_mul, map_mul, hψinR, hψinR, ← hb₁, ← hb₂]
      ring

  have hmin' : ∀ P' : Ideal (S' ⊗[K'] L), P'.IsPrime → P' ≤ P₂ → P'.under S' = ⊥ → P' = P₂ := by
    intro P' hP' hle _
    haveI := hP'

    have hQ : P'.comap ψ = 𝔓 := by
      apply le_antisymm
      · rw [← hcomapP₂]; exact Ideal.comap_mono hle
      · refine hmin.2 ⟨Ideal.comap_isPrime ψ P', ?_⟩ (by rw [← hcomapP₂]; exact Ideal.comap_mono hle)
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, Ideal.mem_comap, hψA]
        change iS (MvPolynomial.C (Ideal.Quotient.mk 𝔭 a)) ∈ P'
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
        exact P'.zero_mem
    apply le_antisymm hle
    intro z hz
    obtain ⟨σ, hσ, b, hb⟩ := hden z
    have hb₂ : ψ b ∈ P₂ := by rw [← hb]; exact P₂.mul_mem_left _ hz
    have hb𝔓 : b ∈ 𝔓 := by rw [← hcomapP₂]; exact hb₂
    have hb' : ψ b ∈ P' := by
      have : b ∈ P'.comap ψ := by rw [hQ]; exact hb𝔓
      exact this
    rw [← hb] at hb'
    rcases hP'.mem_or_mem hb' with h | h
    · exfalso
      apply hσ
      rw [← hψinR] at h
      have : inR σ ∈ P'.comap ψ := h
      rw [hQ] at this
      rw [h𝔭']; exact this
    · exact h
  have hP₂S : P₂.under S' = ⊥ := under_eq_bot_of_forall (S' := S') (D := S' ⊗[K'] L) P₂ hmin'

  have hφS : φS = Φ.toRingHom.comp iS := by
    ext x
    · change φS (MvPolynomial.C x) = Φ ((MvPolynomial.C x) ⊗ₜ[K'] (1 : L))
      rw [hΦ, map_one, mul_one]
    · change φS (MvPolynomial.X _) = Φ ((MvPolynomial.X _) ⊗ₜ[K'] (1 : L))
      rw [hΦ, map_one, mul_one]
  have hφS_inj : Function.Injective φS := by
    rw [RingHom.injective_iff_ker_eq_bot, hφS, ← RingHom.comap_ker]
    exact hP₂S

  have haeval : ∀ q : S', φTΩ (MvPolynomial.aeval (R := A ⧸ 𝔭)
      (fun i => Ideal.Quotient.mk 𝔓 (inR (wt i))) q) = φS q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C e =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective e
      rw [MvPolynomial.algHom_C]
      change φTΩ (Ideal.Quotient.mk 𝔓 (algebraMap A (A ⊗[R] A') a)) = (MvPolynomial.eval₂Hom φE ω) (MvPolynomial.C _)
      rw [MvPolynomial.eval₂Hom_C, hφTΩ, hφE]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, MvPolynomial.aeval_X, hφTΩ]
      congr 1
      exact (MvPolynomial.eval₂Hom_X' φE ω i).symm
  have hind : AlgebraicIndependent (A ⧸ 𝔭) (fun i => Ideal.Quotient.mk 𝔓 (inR (wt i))) := by
    rw [algebraicIndependent_iff]
    intro q hq
    apply hφS_inj
    rw [← haeval, hq, map_zero, map_zero]
  simpa using hind.lift_cardinalMk_le_trdeg

end Ge

section Main

variable {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']

theorem comap_includeRight_under (Q : Ideal (A ⊗[R] A')) :
    (Q.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom).under R = Q.under R := by
  rw [Ideal.under, Ideal.under, Ideal.comap_comap]
  congr 1
  ext r
  exact includeRight_algebraMap r

theorem main [Algebra.FiniteType R A']
    (𝔓 : Ideal (A ⊗[R] A')) [𝔓.IsPrime]
    (h : 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom ∈
      ((𝔓.under R).map (algebraMap R A')).minimalPrimes) :
    Algebra.trdeg (A ⧸ 𝔓.under A) ((A ⊗[R] A') ⧸ 𝔓) ≤
        Algebra.trdeg
          (R ⧸ (𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom).under R)
          (A' ⧸ 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom) ∧
      (𝔓 ∈ ((𝔓.under A).map (algebraMap A (A ⊗[R] A'))).minimalPrimes ↔
        Algebra.trdeg (A ⧸ 𝔓.under A) ((A ⊗[R] A') ⧸ 𝔓) =
          Algebra.trdeg
            (R ⧸ (𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom).under R)
            (A' ⧸ 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom)) := by
  classical
  set inR := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom with hinR
  set 𝔭 : Ideal A := 𝔓.under A with h𝔭
  set 𝔭' : Ideal A' := 𝔓.comap inR with h𝔭'def
  set 𝔫 : Ideal R := 𝔭'.under R with h𝔫
  haveI : Algebra.FiniteType A (A ⊗[R] A') := Algebra.FiniteType.baseChange (R := R) (A := A') A
  have h𝔫R : 𝔫 = 𝔓.under R := comap_includeRight_under 𝔓
  haveI : 𝔭.LiesOver 𝔫 := ⟨by rw [h𝔫R, h𝔭, Ideal.under_under]⟩
  have hle : Algebra.trdeg (A ⧸ 𝔭) ((A ⊗[R] A') ⧸ 𝔓) ≤ Algebra.trdeg (R ⧸ 𝔫) (A' ⧸ 𝔭') :=
    trdeg_le 𝔓 𝔭 𝔭' rfl 𝔫
  refine ⟨hle, ⟨fun hmin => le_antisymm hle (le_trdeg_of_mem_minimalPrimes 𝔓 𝔭 𝔭' rfl 𝔫 hmin), fun heq => ?_⟩⟩
  by_contra hnot
  obtain ⟨Q, hQmin, hQle⟩ := Ideal.exists_minimalPrimes_le (I := 𝔭.map (algebraMap A (A ⊗[R] A'))) (J := 𝔓)
    (Ideal.map_le_iff_le_comap.mpr le_rfl)
  haveI hQprime : Q.IsPrime := hQmin.1.1
  have hQne : Q ≠ 𝔓 := by
    rintro rfl
    exact hnot hQmin
  have hlt : Q < 𝔓 := lt_of_le_of_ne hQle hQne
  have hQA : Q.under A = 𝔭 :=
    le_antisymm (h𝔭 ▸ Ideal.comap_mono hQle) (Ideal.map_le_iff_le_comap.mp hQmin.1.2)
  haveI : Q.LiesOver 𝔭 := ⟨hQA.symm⟩

  have hQ𝔭' : 𝔭' = Q.comap inR := by
    have hle' : Q.comap inR ≤ 𝔭' := Ideal.comap_mono hQle
    refine le_antisymm (h.2 ⟨Ideal.comap_isPrime inR Q, ?_⟩ hle') hle'
    rw [Ideal.map_le_iff_le_comap]
    change 𝔓.under R ≤ (Q.comap inR).under R
    rw [comap_includeRight_under Q, ← Ideal.under_under (B := A) Q, hQA, h𝔭, Ideal.under_under]
  have hleQ : Algebra.trdeg (A ⧸ 𝔭) ((A ⊗[R] A') ⧸ Q) ≤ Algebra.trdeg (R ⧸ 𝔫) (A' ⧸ 𝔭') :=
    trdeg_le Q 𝔭 𝔭' hQ𝔭' 𝔫
  have hstrict := trdeg_quotient_lt_of_lt 𝔭 Q 𝔓 hlt
  exact absurd heq (ne_of_lt (lt_of_lt_of_le hstrict hleQ))

end Main

end TensorProductTrdeg

theorem solution
    {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']
    [Algebra.FiniteType R A']
    (𝔓 : Ideal (A ⊗[R] A')) [𝔓.IsPrime]
    (h : 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom ∈
      ((𝔓.under R).map (algebraMap R A')).minimalPrimes) :
    Algebra.trdeg (A ⧸ 𝔓.under A) ((A ⊗[R] A') ⧸ 𝔓) ≤
        Algebra.trdeg
          (R ⧸ (𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom).under R)
          (A' ⧸ 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom) ∧
      (𝔓 ∈ ((𝔓.under A).map (algebraMap A (A ⊗[R] A'))).minimalPrimes ↔
        Algebra.trdeg (A ⧸ 𝔓.under A) ((A ⊗[R] A') ⧸ 𝔓) =
          Algebra.trdeg
            (R ⧸ (𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom).under R)
            (A' ⧸ 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom)) :=
  TensorProductTrdeg.main 𝔓 h
end S_Algebra_TensorProduct_trdeg_quotient_le_and_mem_minimalPrimes_iff_of_mem_minimalPrimes
end FermatProofs
end
section

set_option autoImplicit false

open TensorProduct

universe u

theorem Algebra.TensorProduct.trdeg_quotient_le_and_mem_minimalPrimes_iff_of_mem_minimalPrimes
    {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']
    [Algebra.FiniteType R A']
    (𝔓 : Ideal (A ⊗[R] A')) [𝔓.IsPrime]
    (h : 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom ∈
      ((𝔓.under R).map (algebraMap R A')).minimalPrimes) :
    Algebra.trdeg (A ⧸ 𝔓.under A) ((A ⊗[R] A') ⧸ 𝔓) ≤
        Algebra.trdeg
          (R ⧸ (𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom).under R)
          (A' ⧸ 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom) ∧
      (𝔓 ∈ ((𝔓.under A).map (algebraMap A (A ⊗[R] A'))).minimalPrimes ↔
        Algebra.trdeg (A ⧸ 𝔓.under A) ((A ⊗[R] A') ⧸ 𝔓) =
          Algebra.trdeg
            (R ⧸ (𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom).under R)
            (A' ⧸ 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom)) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_TensorProduct_trdeg_quotient_le_and_mem_minimalPrimes_iff_of_mem_minimalPrimes.solution
end
section
namespace FermatProofs.NeronFibrewiseDenseOpenExistence

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TensorProduct

universe u

namespace DenseSliceLocus

section MaxGen

theorem exists_maximal_specializes {α : Type*} [TopologicalSpace α] [QuasiSober α] [T0Space α] (q : α) :
    ∃ θ : α, θ ⤳ q ∧ ∀ y : α, y ⤳ θ → y = θ := by
  obtain ⟨θ, hθ⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := q)) isClosed_irreducibleComponent
  refine ⟨θ, hθ.specializes mem_irreducibleComponent, fun y hy => ?_⟩
  have hsub : irreducibleComponent q ⊆ closure {y} := by
    rw [← hθ.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr hy.mem_closure) isClosed_closure
  have hy' : IsGenericPoint y (irreducibleComponent q) :=
    (eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible hsub)
  exact hy'.eq hθ

theorem exists_fibre_maximal {P Y : Scheme.{u}} (g : P ⟶ Y) (q : P) :
    ∃ θ : P, g.base θ = g.base q ∧ θ ⤳ q ∧ ∀ y : P, g.base y = g.base q → y ⤳ θ → y = θ := by
  let ε := g.fiberHomeo (g.base q)
  obtain ⟨θ, hθq, hθmax⟩ := exists_maximal_specializes (ε.symm ⟨q, rfl⟩)
  refine ⟨(g.fiberι _).base θ, ?_, ?_, ?_⟩
  · have h := (ε θ).2
    simpa [ε] using h
  · have h := hθq.map (g.fiberι _).continuous
    simpa [ε] using h
  · intro y hy hyθ
    have hy' : (g.fiberι _).base (ε.symm ⟨y, hy⟩) = y := g.fiberι_fiberHomeo_symm _ ⟨y, hy⟩
    have h : ε.symm ⟨y, hy⟩ ⤳ θ := by
      rw [← (g.fiberι _).isEmbedding.isInducing.specializes_iff, hy']
      exact hyθ
    rw [← hy', hθmax _ h]

end MaxGen

section Chart

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable (A A' : Type u) [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']
variable (u : Spec (CommRingCat.of A) ⟶ X) (u' : Spec (CommRingCat.of A') ⟶ X)
variable [IsOpenImmersion u] [IsOpenImmersion u']
variable (hu : u ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)))
variable (hu' : u' ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A')))

def chart : Spec (CommRingCat.of (A ⊗[R] A')) ⟶ pullback f f :=
  (pullbackSpecIso R A A').inv ≫
    pullback.map (Spec.map (CommRingCat.ofHom (algebraMap R A))) (Spec.map (CommRingCat.ofHom (algebraMap R A')))
      f f u u' (𝟙 _) (by rw [Category.comp_id, hu]) (by rw [Category.comp_id, hu'])

include hu hu' in
theorem isOpenImmersion_chart : IsOpenImmersion (chart f A A' u u' hu hu') := by
  unfold chart
  have := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (f := Spec.map (CommRingCat.ofHom (algebraMap R A))) (g := Spec.map (CommRingCat.ofHom (algebraMap R A')))
    (f' := f) (g' := f) (i₁ := u) (i₂ := u') inferInstance inferInstance hu.symm hu'.symm
  infer_instance

theorem chart_fst : chart f A A' u u' hu hu' ≫ pullback.fst f f =
    Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] A'))) ≫ u := by
  simp only [chart, Category.assoc, pullback.lift_fst]
  rw [pullbackSpecIso_inv_fst'_assoc]

theorem chart_snd : chart f A A' u u' hu hu' ≫ pullback.snd f f =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom) ≫ u' := by
  simp only [chart, Category.assoc, pullback.lift_snd]
  rw [pullbackSpecIso_inv_snd_assoc]
  rfl

theorem chart_fst_apply (𝔓 : ↑(Spec (CommRingCat.of (A ⊗[R] A')))) :
    (pullback.fst f f).base ((chart f A A' u u' hu hu').base 𝔓) = u.base ⟨𝔓.asIdeal.under A, inferInstance⟩ := by
  rw [← Scheme.Hom.comp_apply, chart_fst, Scheme.Hom.comp_apply]
  rfl

theorem chart_snd_apply (𝔓 : ↑(Spec (CommRingCat.of (A ⊗[R] A')))) :
    (pullback.snd f f).base ((chart f A A' u u' hu hu').base 𝔓) =
      u'.base ⟨𝔓.asIdeal.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom,
        inferInstance⟩ := by
  rw [← Scheme.Hom.comp_apply, chart_snd, Scheme.Hom.comp_apply]
  rfl

theorem range_chart : Set.range (chart f A A' u u' hu hu').base =
    {q | (pullback.fst f f).base q ∈ Set.range u.base ∧ (pullback.snd f f).base q ∈ Set.range u'.base} := by
  have h := Scheme.Pullback.range_map (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (Spec.map (CommRingCat.ofHom (algebraMap R A'))) f f u u' (𝟙 _)
    (by rw [Category.comp_id, hu]) (by rw [Category.comp_id, hu'])
  unfold chart
  have : ∀ {P Q S : Scheme.{u}} (α : P ⟶ Q) (β : Q ⟶ S),
      Set.range (α ≫ β).base = β.base '' Set.range α.base := by
    intro P Q S α β; rw [← Set.range_comp]; rfl
  rw [this, (show Function.Surjective (pullbackSpecIso R A A').inv.base from
      (Scheme.homeoOfIso (pullbackSpecIso R A A').symm).surjective).range_eq, Set.image_univ, h]
  ext q
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]

include hu in
theorem f_u_apply (p : ↑(Spec (CommRingCat.of A))) :
    f.base (u.base p) = ⟨p.asIdeal.under R, inferInstance⟩ := by
  rw [← Scheme.Hom.comp_apply, hu]
  rfl

include hu' in
theorem f_u'_apply (p : ↑(Spec (CommRingCat.of A'))) :
    f.base (u'.base p) = ⟨p.asIdeal.under R, inferInstance⟩ := by
  rw [← Scheme.Hom.comp_apply, hu']
  rfl

theorem chart_specializes_iff (𝔓 𝔔 : ↑(Spec (CommRingCat.of (A ⊗[R] A')))) :
    (chart f A A' u u' hu hu').base 𝔓 ⤳ (chart f A A' u u' hu hu').base 𝔔 ↔ 𝔓.asIdeal ≤ 𝔔.asIdeal := by
  haveI := isOpenImmersion_chart f A A' u u' hu hu'
  rw [(chart f A A' u u' hu hu').isOpenEmbedding.isInducing.specializes_iff]
  exact (PrimeSpectrum.le_iff_specializes 𝔓 𝔔).symm

theorem mem_range_chart_of_specializes {y : ↑(pullback f f)} {𝔓 : ↑(Spec (CommRingCat.of (A ⊗[R] A')))}
    (h : y ⤳ (chart f A A' u u' hu hu').base 𝔓) : y ∈ Set.range (chart f A A' u u' hu hu').base := by
  haveI := isOpenImmersion_chart f A A' u u' hu hu'
  exact h.mem_open (chart f A A' u u' hu hu').isOpenEmbedding.isOpen_range ⟨𝔓, rfl⟩

theorem fibreMax_iff (𝔓 : ↑(Spec (CommRingCat.of (A ⊗[R] A')))) :
    (∀ y : ↑(pullback f f), (pullback.fst f f).base y = (pullback.fst f f).base ((chart f A A' u u' hu hu').base 𝔓) →
      y ⤳ (chart f A A' u u' hu hu').base 𝔓 → y = (chart f A A' u u' hu hu').base 𝔓) ↔
    𝔓.asIdeal ∈ ((𝔓.asIdeal.under A).map (algebraMap A (A ⊗[R] A'))).minimalPrimes := by
  haveI := isOpenImmersion_chart f A A' u u' hu hu'
  constructor
  · intro hmax
    refine ⟨⟨𝔓.2, Ideal.map_le_iff_le_comap.mpr le_rfl⟩, ?_⟩
    rintro Q ⟨hQ, hIQ⟩ hQ𝔓
    haveI := hQ
    let 𝔔 : ↑(Spec (CommRingCat.of (A ⊗[R] A'))) := ⟨Q, hQ⟩
    have hspec : (chart f A A' u u' hu hu').base 𝔔 ⤳ (chart f A A' u u' hu hu').base 𝔓 :=
      (chart_specializes_iff f A A' u u' hu hu' 𝔔 𝔓).mpr hQ𝔓
    have hunder : Q.under A = 𝔓.asIdeal.under A :=
      le_antisymm (Ideal.comap_mono hQ𝔓) (Ideal.map_le_iff_le_comap.mp hIQ)
    have hfst : (pullback.fst f f).base ((chart f A A' u u' hu hu').base 𝔔) =
        (pullback.fst f f).base ((chart f A A' u u' hu hu').base 𝔓) := by
      rw [chart_fst_apply, chart_fst_apply]
      exact congrArg u.base (PrimeSpectrum.ext hunder)
    have h := hmax _ hfst hspec
    have h' : 𝔔 = 𝔓 := (chart f A A' u u' hu hu').isOpenEmbedding.injective h
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal h').symm
  · rintro ⟨-, hmin⟩ y hy hyθ
    obtain ⟨𝔔, rfl⟩ := mem_range_chart_of_specializes f A A' u u' hu hu' hyθ
    have hle : 𝔔.asIdeal ≤ 𝔓.asIdeal := (chart_specializes_iff f A A' u u' hu hu' 𝔔 𝔓).mp hyθ
    rw [chart_fst_apply, chart_fst_apply] at hy
    have hunder : 𝔔.asIdeal.under A = 𝔓.asIdeal.under A :=
      congrArg PrimeSpectrum.asIdeal (u.isOpenEmbedding.injective hy)
    have hI : (𝔓.asIdeal.under A).map (algebraMap A (A ⊗[R] A')) ≤ 𝔔.asIdeal :=
      Ideal.map_le_iff_le_comap.mpr (le_of_eq hunder.symm)
    have hge := hmin ⟨𝔔.2, hI⟩ hle
    congr 1
    exact PrimeSpectrum.ext (le_antisymm hle hge)

include hu' in

theorem mem_minimalPrimes_of_isSpecialFibreMaximal (p : ↑(Spec (CommRingCat.of A')))
    (hp : f.base (u'.base p) = IsLocalRing.closedPoint R)
    (hmax : ∀ y : X, y ⤳ u'.base p → f.base y = IsLocalRing.closedPoint R → y = u'.base p) :
    p.asIdeal ∈ ((IsLocalRing.maximalIdeal R).map (algebraMap R A')).minimalPrimes := by
  have hpR : p.asIdeal.under R = IsLocalRing.maximalIdeal R := by
    rw [f_u'_apply f A' u' hu'] at hp
    exact congrArg PrimeSpectrum.asIdeal hp
  refine ⟨⟨p.2, Ideal.map_le_iff_le_comap.mpr (le_of_eq hpR.symm)⟩, ?_⟩
  rintro Q ⟨hQ, hIQ⟩ hQp
  haveI := hQ
  let 𝔔 : ↑(Spec (CommRingCat.of A')) := ⟨Q, hQ⟩
  have hspec : u'.base 𝔔 ⤳ u'.base p :=
    (((PrimeSpectrum.le_iff_specializes 𝔔 p).mp hQp).map u'.continuous)
  have hQR : Q.under R = IsLocalRing.maximalIdeal R := by
    refine ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
    exact Ideal.map_le_iff_le_comap.mp hIQ
  have hfy : f.base (u'.base 𝔔) = IsLocalRing.closedPoint R := by
    rw [f_u'_apply f A' u' hu']
    exact PrimeSpectrum.ext hQR
  have h := hmax _ hspec hfy
  have h' : 𝔔 = p := u'.isOpenEmbedding.injective h
  exact le_of_eq (congrArg PrimeSpectrum.asIdeal h').symm

omit [IsLocalRing R] in

theorem trdeg_congr_ideal {I J : Ideal A'} [I.IsPrime] [J.IsPrime] (h : I = J) :
    Algebra.trdeg (R ⧸ I.under R) (A' ⧸ I) = Algebra.trdeg (R ⧸ J.under R) (A' ⧸ J) := by
  subst h; rfl

theorem chart_lemma [Algebra.FiniteType R A] [Algebra.FiniteType R A']
    (c : ↑(pullback f f)) (hc : c ∈ Set.range (chart f A A' u u' hu hu').base)
    (hcs : f.base ((pullback.fst f f).base c) = IsLocalRing.closedPoint R) :
    ∃ T : X.Opens, (pullback.fst f f).base c ∈ T ∧
      ∀ θ : ↑(pullback f f), θ ∈ Set.range (chart f A A' u u' hu hu').base → c ⤳ θ →
        (pullback.fst f f).base θ ∈ T →
        (∀ y : ↑(pullback f f), (pullback.fst f f).base y = (pullback.fst f f).base θ → y ⤳ θ → y = θ) →
        f.base ((pullback.snd f f).base θ) = IsLocalRing.closedPoint R →
        (∀ y : X, y ⤳ (pullback.snd f f).base θ → f.base y = IsLocalRing.closedPoint R →
          y = (pullback.snd f f).base θ) →
        ∀ y : ↑(pullback f f), (pullback.fst f f).base y = (pullback.fst f f).base c → y ⤳ c → y = c := by
  classical
  haveI := isOpenImmersion_chart f A A' u u' hu hu'
  obtain ⟨𝔓c, rfl⟩ := hc
  set χ := chart f A A' u u' hu hu' with hχ
  set B := A ⊗[R] A' with hB
  let inR : A' →+* B := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom

  obtain ⟨s, hs, hbound⟩ :=
    Algebra.FiniteType.exists_notMem_under_forall_trdeg_quotient_le (A := A) (B := B) 𝔓c.asIdeal
  let T : X.Opens := u ''ᵁ (PrimeSpectrum.basicOpen s)
  refine ⟨T, ?_, ?_⟩
  · rw [chart_fst_apply]
    exact ⟨⟨𝔓c.asIdeal.under A, inferInstance⟩, hs, rfl⟩
  intro θ hθ hcθ hθT hθmax hζs hζmax
  obtain ⟨𝔓θ, rfl⟩ := hθ
  have hle : 𝔓c.asIdeal ≤ 𝔓θ.asIdeal := (chart_specializes_iff f A A' u u' hu hu' _ _).mp hcθ

  have hsθ : s ∉ 𝔓θ.asIdeal.under A := by
    rw [chart_fst_apply] at hθT
    obtain ⟨p, hp, hpeq⟩ := hθT
    have : p = ⟨𝔓θ.asIdeal.under A, inferInstance⟩ := u.isOpenEmbedding.injective hpeq
    subst this
    exact hp

  have hθR : 𝔓θ.asIdeal.under R = IsLocalRing.maximalIdeal R := by
    have h1 : f.base ((pullback.fst f f).base (χ.base 𝔓θ)) = IsLocalRing.closedPoint R := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]; exact hζs
    rw [chart_fst_apply, f_u_apply f A u hu] at h1
    have h2 := congrArg PrimeSpectrum.asIdeal h1
    change (𝔓θ.asIdeal.under A).under R = _ at h2
    rwa [Ideal.under_under] at h2
  have hcR : 𝔓c.asIdeal.under R = IsLocalRing.maximalIdeal R := by
    rw [chart_fst_apply, f_u_apply f A u hu] at hcs
    have h2 := congrArg PrimeSpectrum.asIdeal hcs
    change (𝔓c.asIdeal.under A).under R = _ at h2
    rwa [Ideal.under_under] at h2

  set 𝔭'θ : Ideal A' := 𝔓θ.asIdeal.comap inR with h𝔭'θ
  set 𝔭'c : Ideal A' := 𝔓c.asIdeal.comap inR with h𝔭'c
  have hζ : (pullback.snd f f).base (χ.base 𝔓θ) = u'.base ⟨𝔭'θ, inferInstance⟩ := chart_snd_apply f A A' u u' hu hu' _
  have hmin' : 𝔭'θ ∈ ((IsLocalRing.maximalIdeal R).map (algebraMap R A')).minimalPrimes := by
    apply mem_minimalPrimes_of_isSpecialFibreMaximal f A' u' hu' ⟨𝔭'θ, inferInstance⟩
    · rw [← hζ]; exact hζs
    · rw [← hζ]; exact hζmax
  have h𝔭'cR : 𝔭'c.under R = IsLocalRing.maximalIdeal R := by
    rw [h𝔭'c, Ideal.under, Ideal.comap_comap]
    have : inR.comp (algebraMap R A') = algebraMap R B := by
      ext r
      change (1 : A) ⊗ₜ[R] (algebraMap R A' r) = algebraMap R B r
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    rw [this]; exact hcR
  have heq' : 𝔭'c = 𝔭'θ := by
    have hle' : 𝔭'c ≤ 𝔭'θ := Ideal.comap_mono hle
    refine le_antisymm hle' (hmin'.2 ⟨inferInstance, ?_⟩ hle')
    exact Ideal.map_le_iff_le_comap.mpr (le_of_eq h𝔭'cR.symm)

  have hθunderR : (𝔓θ.asIdeal.under R).map (algebraMap R A') = (IsLocalRing.maximalIdeal R).map (algebraMap R A') := by
    rw [hθR]
  have hcunderR : (𝔓c.asIdeal.under R).map (algebraMap R A') = (IsLocalRing.maximalIdeal R).map (algebraMap R A') := by
    rw [hcR]
  have Aθ := Algebra.TensorProduct.trdeg_quotient_le_and_mem_minimalPrimes_iff_of_mem_minimalPrimes
    (R := R) (A := A) (A' := A') 𝔓θ.asIdeal (by rw [hθunderR]; exact hmin')
  have Ac := Algebra.TensorProduct.trdeg_quotient_le_and_mem_minimalPrimes_iff_of_mem_minimalPrimes
    (R := R) (A := A) (A' := A') 𝔓c.asIdeal (by rw [hcunderR]; change 𝔭'c ∈ _; rw [heq']; exact hmin')

  have hθmin : 𝔓θ.asIdeal ∈ ((𝔓θ.asIdeal.under A).map (algebraMap A B)).minimalPrimes :=
    (fibreMax_iff f A A' u u' hu hu' 𝔓θ).mp hθmax
  have e1 : Algebra.trdeg (A ⧸ 𝔓θ.asIdeal.under A) (B ⧸ 𝔓θ.asIdeal) =
      Algebra.trdeg (R ⧸ 𝔭'θ.under R) (A' ⧸ 𝔭'θ) := Aθ.2.mp hθmin
  have e2 : Algebra.trdeg (A ⧸ 𝔓c.asIdeal.under A) (B ⧸ 𝔓c.asIdeal) ≤
      Algebra.trdeg (R ⧸ 𝔭'c.under R) (A' ⧸ 𝔭'c) := Ac.1
  have e3 : Algebra.trdeg (A ⧸ 𝔓θ.asIdeal.under A) (B ⧸ 𝔓θ.asIdeal) ≤
      Algebra.trdeg (A ⧸ 𝔓c.asIdeal.under A) (B ⧸ 𝔓c.asIdeal) := hbound 𝔓θ.asIdeal hle hsθ
  have e4 : Algebra.trdeg (R ⧸ 𝔭'c.under R) (A' ⧸ 𝔭'c) = Algebra.trdeg (R ⧸ 𝔭'θ.under R) (A' ⧸ 𝔭'θ) :=
    trdeg_congr_ideal (R := R) A' heq'
  have hceq : Algebra.trdeg (A ⧸ 𝔓c.asIdeal.under A) (B ⧸ 𝔓c.asIdeal) =
      Algebra.trdeg (R ⧸ 𝔭'c.under R) (A' ⧸ 𝔭'c) := by
    apply le_antisymm e2
    rw [e4, ← e1]
    exact e3
  have hcmin : 𝔓c.asIdeal ∈ ((𝔓c.asIdeal.under A).map (algebraMap A B)).minimalPrimes := Ac.2.mpr hceq
  exact (fibreMax_iff f A A' u u' hu hu' 𝔓c).mpr hcmin

end Chart

section Main

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

def IsSpecialFibreMaximal {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of R)) (x : P) : Prop :=
  p.base x = IsLocalRing.closedPoint R ∧ ∀ y : P, y ⤳ x → p.base y = IsLocalRing.closedPoint R → y = x

theorem main {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (Z : (pullback f f).Opens)
    (hZ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ Z)
    (ξ : X) (hξ : f.base ξ = IsLocalRing.closedPoint R)
    (hξmax : ∀ y : X, y ⤳ ξ → f.base y = IsLocalRing.closedPoint R → y = ξ) :
    ∃ N : X.Opens, ξ ∈ N ∧ ∀ a : X, a ∈ N → f.base a = IsLocalRing.closedPoint R →
      Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = a} → ↑(pullback f f)) ⁻¹'
        (Z : Set ↑(pullback f f))) := by
  classical
  have _hξs := hξ
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsLocallyNoetherian (pullback f f) := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f f ≫ f)
  haveI : CompactSpace ↑(pullback f f) := QuasiCompact.compactSpace_of_compactSpace (pullback.fst f f ≫ f)
  haveI : IsNoetherian (pullback f f) := {}
  set g := pullback.fst f f with hg
  set g' := pullback.snd f f with hg'
  have hpf : ∀ q : ↑(pullback f f), (g ≫ f).base q = f.base (g.base q) := fun q => Scheme.Hom.comp_apply _ _ q
  have hcond : ∀ q : ↑(pullback f f), f.base (g.base q) = f.base (g'.base q) :=
    fun q => by rw [← Scheme.Hom.comp_apply, hg, pullback.condition, Scheme.Hom.comp_apply]

  obtain ⟨t, ht⟩ : ∃ t : Finset X.affineOpens, (Set.univ : Set X) ⊆ ⋃ V ∈ t, ((V : X.Opens) : Set X) := by
    refine isCompact_univ.elim_finite_subcover (fun V : X.affineOpens => ((V : X.Opens) : Set X))
      (fun V => (V : X.Opens).2) fun x _ => ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  have hcov : ∀ x : X, ∃ V ∈ t, x ∈ (V : X.Opens) := by
    intro x
    have hx := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨V, hV, hxV⟩ := hx
    exact ⟨V, hV, hxV⟩

  let φ : ∀ V : X.affineOpens, CommRingCat.of R ⟶ Γ(X, V) := fun V => Spec.preimage (V.2.fromSpec ≫ f)
  have HVW : ∀ V W : X.affineOpens, ∀ c : ↑(pullback f f), g.base c ∈ (V : X.Opens) → g'.base c ∈ (W : X.Opens) →
      f.base (g.base c) = IsLocalRing.closedPoint R →
      ∃ T : X.Opens, g.base c ∈ T ∧ ∀ θ : ↑(pullback f f), g.base θ ∈ (V : X.Opens) → g'.base θ ∈ (W : X.Opens) →
        c ⤳ θ → g.base θ ∈ T →
        (∀ y : ↑(pullback f f), g.base y = g.base θ → y ⤳ θ → y = θ) →
        f.base (g'.base θ) = IsLocalRing.closedPoint R →
        (∀ y : X, y ⤳ g'.base θ → f.base y = IsLocalRing.closedPoint R → y = g'.base θ) →
        ∀ y : ↑(pullback f f), g.base y = g.base c → y ⤳ c → y = c := by
    intro V W c hcV hcW hcs
    letI algV : Algebra R Γ(X, V) := (φ V).hom.toAlgebra
    letI algW : Algebra R Γ(X, W) := (φ W).hom.toAlgebra
    have huV : V.2.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, V))) := by
      rw [show CommRingCat.ofHom (algebraMap R Γ(X, V)) = φ V from rfl, Spec.map_preimage]
    have huW : W.2.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) := by
      rw [show CommRingCat.ofHom (algebraMap R Γ(X, W)) = φ W from rfl, Spec.map_preimage]
    haveI : Algebra.FiniteType R Γ(X, V) := by
      have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, V)))) := by
        rw [← huV]; infer_instance
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h
      exact RingHom.finiteType_algebraMap.mp h
    haveI : Algebra.FiniteType R Γ(X, W) := by
      have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W)))) := by
        rw [← huW]; infer_instance
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h
      exact RingHom.finiteType_algebraMap.mp h
    have hrange : ∀ q : ↑(pullback f f), g.base q ∈ (V : X.Opens) → g'.base q ∈ (W : X.Opens) →
        q ∈ Set.range (chart f Γ(X, V) Γ(X, W) V.2.fromSpec W.2.fromSpec huV huW).base := by
      intro q h1 h2
      rw [range_chart]
      exact ⟨by rw [IsAffineOpen.range_fromSpec]; exact h1, by rw [IsAffineOpen.range_fromSpec]; exact h2⟩
    obtain ⟨T, hcT, hT⟩ := chart_lemma f Γ(X, V) Γ(X, W) V.2.fromSpec W.2.fromSpec huV huW c (hrange c hcV hcW) hcs
    exact ⟨T, hcT, fun θ hθV hθW => hT θ (hrange θ hθV hθW)⟩
  choose Tof hTof₁ hTof₂ using HVW

  let C : Set ↑(pullback f f) := {q | (g ≫ f).base q = IsLocalRing.closedPoint R} \ (Z : Set ↑(pullback f f))
  have hCclosed : IsClosed C :=
    ((IsLocalRing.isClosed_singleton_closedPoint R).preimage (g ≫ f).continuous).sdiff Z.2
  haveI : TopologicalSpace.NoetherianSpace ↥C := TopologicalSpace.NoetherianSpace.set C
  let comps : Set (Set ↥C) := irreducibleComponents ↥C
  have hcomps : comps.Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

  have hgen : ∀ K ∈ comps, ∃ c : ↑(pullback f f), c ∈ C ∧ IsGenericPoint c (closure (Subtype.val '' K)) := by
    intro K hK
    have hirr : IsIrreducible (Subtype.val '' K) := hK.1.image _ continuous_subtype_val.continuousOn
    obtain ⟨c, hc⟩ := QuasiSober.sober hirr.closure isClosed_closure
    refine ⟨c, ?_, hc⟩
    have : closure (Subtype.val '' K) ⊆ C := closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact x.2) hCclosed
    exact this hc.mem
  choose cgen hcgenC hcgen using hgen
  have hcgen_spec : ∀ θ ∈ C, ∃ (K : Set ↥C) (hK : K ∈ comps), cgen K hK ⤳ θ := by
    intro θ hθ
    refine ⟨irreducibleComponent (⟨θ, hθ⟩ : ↥C), irreducibleComponent_mem_irreducibleComponents _, ?_⟩
    exact (hcgen _ _).specializes (subset_closure ⟨⟨θ, hθ⟩, mem_irreducibleComponent, rfl⟩)

  let Bad : ∀ (K : Set ↥C), K ∈ comps → Set X := fun K hK =>
    if g.base (cgen K hK) = ξ then
      ⋃ V ∈ t, ⋃ W ∈ t, if h : g.base (cgen K hK) ∈ (V : X.Opens) ∧ g'.base (cgen K hK) ∈ (W : X.Opens) then
        ((Tof V W (cgen K hK) h.1 h.2 (by rw [← hpf]; exact (hcgenC K hK).1) : X.Opens) : Set X)ᶜ else ∅
    else closure {g.base (cgen K hK)}
  have hBadclosed : ∀ K hK, IsClosed (Bad K hK) := by
    intro K hK
    simp only [Bad]
    split_ifs with h
    · refine Set.Finite.isClosed_biUnion t.finite_toSet fun V _ => ?_
      refine Set.Finite.isClosed_biUnion t.finite_toSet fun W _ => ?_
      split_ifs
      · exact (TopologicalSpace.Opens.isOpen _).isClosed_compl
      · exact isClosed_empty
    · exact isClosed_closure
  have hξBad : ∀ K hK, ξ ∉ Bad K hK := by
    intro K hK hξK
    simp only [Bad] at hξK
    split_ifs at hξK with h
    · simp only [Set.mem_iUnion] at hξK
      obtain ⟨V, hV, W, hW, hξVW⟩ := hξK
      split_ifs at hξVW with h'
      · apply hξVW
        rw [← h]
        exact hTof₁ V W (cgen K hK) h'.1 h'.2 _
      · exact hξVW
    ·
      have hspec : g.base (cgen K hK) ⤳ ξ := by
        rw [specializes_iff_mem_closure]; exact hξK
      exact h (hξmax _ hspec (by rw [← hpf]; exact (hcgenC K hK).1))
  let Nset : Set X := (⋃ K ∈ comps, if hK : K ∈ comps then Bad K hK else ∅)ᶜ
  have hNopen : IsOpen Nset := by
    refine (Set.Finite.isClosed_biUnion hcomps fun K hK => ?_).isOpen_compl
    rw [dif_pos hK]; exact hBadclosed K hK
  have hξN : ξ ∈ Nset := by
    simp only [Nset, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro K hK
    rw [dif_pos hK]; exact hξBad K hK
  have hNBad : ∀ a ∈ Nset, ∀ K hK, a ∉ Bad K hK := by
    intro a ha K hK haK
    apply ha
    simp only [Set.mem_iUnion]
    exact ⟨K, hK, by rw [dif_pos hK]; exact haK⟩
  refine ⟨⟨Nset, hNopen⟩, hξN, ?_⟩

  intro a ha has
  change a ∈ Nset at ha

  suffices key : ∀ θ : ↑(pullback f f), g.base θ = a →
      (∀ y : ↑(pullback f f), g.base y = a → y ⤳ θ → y = θ) → θ ∈ Z by
    have key' : Dense ((Subtype.val : ↥({q : ↑(pullback f f) | g.base q = a} : Set ↑(pullback f f)) →
        ↑(pullback f f)) ⁻¹' (Z : Set ↑(pullback f f))) := by
      rw [Subtype.dense_iff]
      rintro q (hq : g.base q = a)
      obtain ⟨θ, hθa, hθq, hθmax⟩ := exists_fibre_maximal g q
      rw [hq] at hθa hθmax
      have hθZ := key θ hθa hθmax
      have : q ∈ closure {θ} := hθq.mem_closure
      refine closure_mono ?_ this
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨⟨θ, hθa⟩, hθZ, rfl⟩
    exact key'
  intro θ hθa hθmax
  by_contra hθZ

  have hθs : (g ≫ f).base θ = IsLocalRing.closedPoint R := by rw [hpf, hθa]; exact has
  have hθC : θ ∈ C := ⟨hθs, hθZ⟩
  obtain ⟨K, hK, hcθ⟩ := hcgen_spec θ hθC
  set c := cgen K hK with hc

  have hζs : f.base (g'.base θ) = IsLocalRing.closedPoint R := by rw [← hcond, hθa]; exact has
  have hζmax : ∀ y : X, y ⤳ g'.base θ → f.base y = IsLocalRing.closedPoint R → y = g'.base θ := by
    intro y hy hys
    obtain ⟨θ', hθ'θ, hθ'a, hθ'y⟩ :=
      NeronModelInfra.exists_specializes_fst_eq_snd_eq_of_specializes_snd f θ (by rw [← hg, hθa]; exact has) y hy hys
    rw [← hθ'y, hθmax θ' (hθ'a.trans hθa) hθ'θ]

  obtain ⟨V, hV, hθV⟩ := hcov (g.base θ)
  obtain ⟨W, hW, hθW⟩ := hcov (g'.base θ)
  have hcV : g.base c ∈ (V : X.Opens) := (hcθ.map g.continuous).mem_open (V : X.Opens).2 hθV
  have hcW : g'.base c ∈ (W : X.Opens) := (hcθ.map g'.continuous).mem_open (W : X.Opens).2 hθW
  have hcs : f.base (g.base c) = IsLocalRing.closedPoint R := by rw [← hpf]; exact (hcgenC K hK).1
  have haBad : a ∉ Bad K hK := hNBad a ha K hK
  by_cases hcξ : g.base c = ξ
  ·
    have haT : g.base θ ∈ Tof V W c hcV hcW hcs := by
      by_contra hnot
      apply haBad
      simp only [Bad, ← hc, if_pos hcξ, Set.mem_iUnion]
      refine ⟨V, hV, W, hW, ?_⟩
      rw [dif_pos ⟨hcV, hcW⟩]
      rw [← hθa]; exact hnot
    have hcmax := hTof₂ V W c hcV hcW hcs θ hθV hθW hcθ haT
      (by rw [hθa]; exact hθmax) hζs hζmax

    have hcZ : c ∈ Z := by
      refine hZ c (hcgenC K hK).1 fun y hy hys => hcmax y ?_ hy
      have h1 : g.base y ⤳ g.base c := hy.map g.continuous
      rw [hcξ] at h1 ⊢
      exact hξmax _ h1 (by rw [← hpf]; exact hys)
    exact (hcgenC K hK).2 hcZ
  ·
    apply haBad
    simp only [Bad, ← hc, if_neg hcξ]
    rw [← hθa]
    exact (hcθ.map g.continuous).mem_closure

end Main

end DenseSliceLocus

theorem solution
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (Z : (pullback f f).Opens)
    (hZ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ Z)
    (ξ : X) (hξ : f.base ξ = IsLocalRing.closedPoint R)
    (hξmax : ∀ y : X, y ⤳ ξ → f.base y = IsLocalRing.closedPoint R → y = ξ) :
    ∃ N : X.Opens, ξ ∈ N ∧ ∀ a : X, a ∈ N → f.base a = IsLocalRing.closedPoint R →
      Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = a} → ↑(pullback f f)) ⁻¹'
        (Z : Set ↑(pullback f f))) :=
  DenseSliceLocus.main f Z hZ ξ hξ hξmax
end
end NeronFibrewiseDenseOpenExistence
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem NeronModelInfra.exists_mem_opens_forall_dense_preimage_fst_of_forall_maximal_mem
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (Z : (pullback f f).Opens)
    (hZ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ Z)
    (ξ : X) (hξ : f.base ξ = IsLocalRing.closedPoint R)
    (hξmax : ∀ y : X, y ⤳ ξ → f.base y = IsLocalRing.closedPoint R → y = ξ) :
    ∃ N : X.Opens, ξ ∈ N ∧ ∀ a : X, a ∈ N → f.base a = IsLocalRing.closedPoint R →
      Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = a} → ↑(pullback f f)) ⁻¹'
        (Z : Set ↑(pullback f f))) := by p2m_exact_reverting @_root_.FermatProofs.NeronFibrewiseDenseOpenExistence.solution
end
