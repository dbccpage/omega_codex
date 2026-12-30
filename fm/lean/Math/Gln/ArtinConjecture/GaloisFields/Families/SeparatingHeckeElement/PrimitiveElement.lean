import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.RootPoints
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial
namespace ArtinGaloisProofs.MinimalPrimeEtale

variable {R X L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
  [CommRing X] [Algebra R X] [Module.Finite R X] [Field L] [IsAlgClosed L]

theorem gen_of (t : X) (Q0 : Ideal X) [Q0.IsPrime] (yb : X ⧸ Q0 →+* L)
    (huZ : ∀ z : X ⧸ Q0 →+* L, z.comp (algebraMap R (X ⧸ Q0)) = yb.comp (algebraMap R (X ⧸ Q0)) →
      z (Ideal.Quotient.mk Q0 t) = yb (Ideal.Quotient.mk Q0 t) → z = yb)
    (het : ∀ (P : Ideal (X ⧸ Q0)) [P.IsPrime], P = RingHom.ker yb → Algebra.IsEtaleAt R P) :
    ∀ a, ∃ p q : R[X], yb (Ideal.Quotient.mk Q0 (aeval t q)) ≠ 0 ∧ aeval t q * a - aeval t p ∈ Q0 := by
  have hfin : Module.Finite R (X ⧸ Q0) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R Q0).toLinearMap Ideal.Quotient.mk_surjective
  set tb := Ideal.Quotient.mk Q0 t
  let C : Subalgebra R (X ⧸ Q0) := Algebra.adjoin R {tb}
  have : Module.Finite C (X ⧸ Q0) := Module.Finite.of_restrictScalars_finite R C (X ⧸ Q0)
  have htb : tb ∈ C := Algebra.self_mem_adjoin_singleton R tb
  obtain ⟨s, hs, hsurj⟩ := ArtinGaloisProofs.F8A_deg.exists_surj (B := R) (C := C) (Z := X ⧸ Q0) (L := L) yb
    (fun y' hy' => huZ y' (by
        rw [IsScalarTower.algebraMap_eq R C (X ⧸ Q0), ← RingHom.comp_assoc, hy', RingHom.comp_assoc])
      (RingHom.congr_fun hy' ⟨tb, htb⟩)) het
  have hrange : ∀ c : C, ∃ q : R[X], aeval tb q = (c : X ⧸ Q0) := by
    intro c
    obtain ⟨v, hv⟩ := c
    have hv' : v ∈ (aeval (R := R) tb).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact hv
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 hv'
    exact ⟨q, hq⟩
  have hmk : ∀ q : R[X], Ideal.Quotient.mk Q0 (aeval t q) = aeval tb q := fun q => by
    have := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ R Q0) t q
    rw [Ideal.Quotient.mkₐ_eq_mk] at this
    exact this.symm
  intro a
  obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk Q0 a)
  obtain ⟨q, hq⟩ := hrange s
  obtain ⟨p, hp⟩ := hrange c
  refine ⟨p, q, ?_, ?_⟩
  · rw [hmk, hq]; exact hs
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hmk, hmk, hq, hp]
    have hc' : (c : X ⧸ Q0) = (s : X ⧸ Q0) * Ideal.Quotient.mk Q0 a := hc
    rw [hc', sub_self]

theorem core (h11 : ArtinGalois.FA.CharpolyRootsAtPoint) (t : X) :
    ∃ (𝒬 : Finset (Ideal X)) (m : Ideal X → R[X]),
      (∀ Q ∈ 𝒬, Q ∈ minimalPrimes X) ∧ (∀ Q ∈ 𝒬, Q.IsPrime) ∧
      (∀ Q : Ideal X, Q.IsPrime → Q.comap (algebraMap R X) = ⊥ → Q ∈ 𝒬) ∧
      (∀ Q ∈ 𝒬, (m Q).Monic ∧ aeval t (m Q) ∈ Q) ∧
      ∀ Q ∈ 𝒬, ∀ (y : X →+* L) (hQ : Q ≤ RingHom.ker y),
        (∀ z : X →+* L, z.comp (algebraMap R X) = y.comp (algebraMap R X) → z t = y t → z = y) →
        (∀ Q' ∈ minimalPrimes X, Q' ≤ RingHom.ker y → Q' = Q) →
        (∀ (P : Ideal (X ⧸ Q)) [P.IsPrime],
          P = RingHom.ker (Ideal.Quotient.lift Q y fun a ha => RingHom.mem_ker.1 (hQ ha)) →
          Algebra.IsEtaleAt R P) →
        aeval t (derivative (∏ Q ∈ 𝒬, m Q)) ∉ Q ∧
        ∀ a, ∃ p q : R[X], aeval t q ∉ Q ∧ aeval t q * a - aeval t p ∈ Q := by
  classical
  have : IsNoetherianRing X := IsNoetherianRing.of_finite R X
  obtain ⟨𝒬, mem𝒬⟩ : ∃ 𝒬 : Finset (Ideal X),
      ∀ Q, Q ∈ 𝒬 ↔ Q ∈ minimalPrimes X ∧ Q.comap (algebraMap R X) = ⊥ :=
    ⟨(minimalPrimes.finite_of_isNoetherianRing X).toFinset.filter
      (fun Q => Q.comap (algebraMap R X) = ⊥), fun Q => by simp⟩
  obtain ⟨m, hm⟩ : ∃ m : Ideal X → R[X], ∀ Q, m Q = minpoly R (Ideal.Quotient.mk Q t) :=
    ⟨fun Q => minpoly R (Ideal.Quotient.mk Q t), fun _ => rfl⟩
  have hprime : ∀ Q ∈ 𝒬, Q.IsPrime := fun Q hQ => ((mem𝒬 Q).1 hQ).1.1.1
  have hmem : ∀ Q ∈ 𝒬, (m Q).Monic ∧ aeval t (m Q) ∈ Q := by
    intro Q hQ
    have hfin := (quot_facts (R := R) Q ((mem𝒬 Q).1 hQ).2).1
    have hI : IsIntegral R (Ideal.Quotient.mk Q t) := IsIntegral.of_finite R _
    refine ⟨hm Q ▸ minpoly.monic hI, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ R Q) t (m Q)
    rw [Ideal.Quotient.mkₐ_eq_mk] at this
    rw [← this, hm]
    exact minpoly.aeval R _
  refine ⟨𝒬, m, fun Q hQ => ((mem𝒬 Q).1 hQ).1, hprime, fun Q hQ h => (mem𝒬 Q).2 ⟨@min_of_bot R X _ _ _ _ Q hQ h, h⟩, hmem, ?_⟩
  intro Q0 hQ0 y hQy hsep huniq het
  have := hprime Q0 hQ0
  have hbot := ((mem𝒬 Q0).1 hQ0).2
  obtain ⟨hfin, hfa⟩ := quot_facts (R := R) Q0 hbot
  set yb : X ⧸ Q0 →+* L := Ideal.Quotient.lift Q0 y fun a ha => RingHom.mem_ker.1 (hQy ha) with hyb
  have hxZ : yb.comp (algebraMap R (X ⧸ Q0)) = y.comp (algebraMap R X) := by
    rw [IsScalarTower.algebraMap_eq R X (X ⧸ Q0), Ideal.Quotient.algebraMap_eq]; rfl
  have huZ : ∀ z : X ⧸ Q0 →+* L, z.comp (algebraMap R (X ⧸ Q0)) = yb.comp (algebraMap R (X ⧸ Q0)) →
      z (Ideal.Quotient.mk Q0 t) = yb (Ideal.Quotient.mk Q0 t) → z = yb := by
    intro z hz hzt
    have e := hsep (z.comp (Ideal.Quotient.mk Q0)) (by
      rw [RingHom.comp_assoc, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_eq, hz, hxZ]) hzt
    exact Ideal.Quotient.ringHom_ext (e.trans (RingHom.ext fun _ => rfl))
  have hrm := (h11 R (X ⧸ Q0) L (Ideal.Quotient.mk Q0 t) (y.comp (algebraMap R X))).2 yb hxZ
    (fun y' hy' hyt => huZ y' (hy'.trans hxZ.symm) hyt) het
  have hyt : yb (Ideal.Quotient.mk Q0 t) = y t := rfl
  rw [hyt, ← hm, Polynomial.map_pow, ← count_roots, roots_pow, Multiset.count_nsmul, count_roots] at hrm
  have hrm1 := Nat.dvd_one.1 (Dvd.intro_left _ hrm)
  have hyp444 : (m Q0).map (y.comp (algebraMap R X)) ≠ 0 := ((hmem Q0 hQ0).1.map _).ne_zero
  have e1 : y (aeval t (m Q0)) = 0 := RingHom.mem_ker.1 (hQy (hmem Q0 hQ0).2)
  have hd0 : y (aeval t (derivative (m Q0))) ≠ 0 := by
    intro h0
    rw [y_aeval] at h0 e1
    have := (one_lt_rootMultiplicity_iff_isRoot hyp444).2 ⟨e1, by rw [derivative_map]; exact h0⟩
    omega
  have jumpPattern_of_ne : ∀ Q ∈ 𝒬.erase Q0, y (aeval t (m Q)) ≠ 0 := by
    intro Q hQ h0
    obtain ⟨hne, hQ𝒬⟩ := Finset.mem_erase.1 hQ
    have := hprime Q hQ𝒬
    rw [y_aeval, hm] at h0
    obtain ⟨z, hz, hzt, hQz⟩ := root_pt h11 Q ((mem𝒬 Q).1 hQ𝒬).2 t _ (y t) h0
    have ez := hsep z hz hzt
    rw [ez] at hQz
    exact hne (huniq Q ((mem𝒬 Q).1 hQ𝒬).1 hQz)
  have e2 : y (aeval t (∏ Q ∈ 𝒬.erase Q0, m Q)) ≠ 0 := by
    rw [map_prod, map_prod]; exact Finset.prod_ne_zero_iff.2 jumpPattern_of_ne
  have hP : y (aeval t (derivative (∏ Q ∈ 𝒬, m Q))) ≠ 0 := by
    rw [← Finset.mul_prod_erase 𝒬 m hQ0, derivative_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      e1, zero_mul, add_zero]
    exact mul_ne_zero hd0 e2
  refine ⟨fun h => hP (RingHom.mem_ker.1 (hQy h)), fun a => ?_⟩
  obtain ⟨p, q, hq, hpq⟩ := gen_of t Q0 yb huZ het a
  exact ⟨p, q, fun h => hq (by rw [Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]), hpq⟩

end ArtinGaloisProofs.MinimalPrimeEtale
