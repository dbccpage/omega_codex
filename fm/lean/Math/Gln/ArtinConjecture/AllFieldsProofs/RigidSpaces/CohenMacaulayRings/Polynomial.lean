import Mathlib
import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.CohenMacaulayRings.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RCm2
open IsLocalRing RingTheory.Sequence Polynomial

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
theorem height_polynomial {R : Type} [CommRing R] [IsNoetherianRing R] (P : Ideal R[X]) [P.IsPrime] :
    P.height ≤ (P.comap C).height + 1 ∧
      (P = (P.comap C).map C → P.height ≤ (P.comap C).height) := by
  set p := P.comap C with hp
  have hpp : p.IsPrime := Ideal.comap_isPrime C P
  have hover : P.LiesOver p := ⟨rfl⟩
  let Rp := Localization.AtPrime p
  set p' : Ideal Rp := p.map (algebraMap R Rp) with p'_def
  have hp'max : p'.IsMaximal := by
    rw [p'_def, Localization.AtPrime.map_eq_maximalIdeal]
    exact IsLocalRing.maximalIdeal.isMaximal Rp
  let P' : Ideal Rp[X] := P.map (algebraMap R[X] Rp[X])
  have disj : Disjoint (p.primeCompl.map C : Set R[X]) P := by
    refine Set.disjoint_left.mpr fun a ⟨b, hb⟩ ha => hb.1 ?_
    rw [SetLike.mem_coe, hp, Ideal.mem_comap, hb.2]
    exact ha
  have hP'prime : P'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (p.primeCompl.map C) Rp[X] P inferInstance disj
  have hP'over : P'.LiesOver p' :=
    IsLocalization.liesOver_of_isPrime_of_disjoint p.primeCompl _ _ disj
  have eq1 : p'.height = p.height :=
    IsLocalization.height_map_of_disjoint p.primeCompl p
      (Set.disjoint_left.2 fun _ a b => a b)
  have eq2 : P'.height = P.height :=
    IsLocalization.height_map_of_disjoint (p.primeCompl.map C) P disj
  have hmapC : (p.map C).map (algebraMap R[X] Rp[X]) = p'.map C := by
    rw [p'_def, Ideal.map_map, Ideal.map_map]
    congr 1
    ext a
    simp [Polynomial.algebraMap_def]
  constructor
  · rw [← eq2, ← eq1]
    by_cases hcase : P' = p'.map C
    · rw [hcase, Polynomial.height_map_C]
      exact le_self_add
    · have hle : p'.map C ≤ P' := by
        refine Ideal.map_le_iff_le_comap.2 ?_
        exact le_of_eq hP'over.over
      let π : Rp[X] →+* (Rp ⧸ p')[X] := Polynomial.mapRingHom (Ideal.Quotient.mk p')
      have hπ : Function.Surjective π :=
        Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
      have hker : RingHom.ker π = p'.map C := by
        rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
      have hprime : (P'.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ (hker ▸ hle)
      have hback : (P'.map π).comap π = P' := by
        rw [Ideal.comap_map_of_surjective' _ hπ, hker, sup_eq_left.2 hle]
      have hne : P'.map π ≠ ⊥ := by
        intro e
        rw [e, ← RingHom.ker_eq_comap_bot, hker] at hback
        exact hcase hback.symm
      let := Ideal.Quotient.field p'
      have : (P'.map π).IsMaximal := IsPrime.to_maximal_ideal hne
      have : P'.IsMaximal := hback ▸ Ideal.comap_isMaximal_of_surjective π hπ
      rw [Polynomial.height_eq_height_add_one p' P']
  · intro he
    rw [← eq2, ← eq1]
    refine le_of_eq ?_
    have : P' = p'.map C := by rw [← hmapC, ← he]
    rw [this, Polynomial.height_map_C]

theorem polynomial (R : Type) [CommRing R] [IsNoetherianRing R] [ArtinAllFields.IsCM R]
    (hq : ∀ l : List R, IsWeaklyRegular R l → ArtinAllFields.IsCM (R ⧸ Ideal.ofList l)) :
    ArtinAllFields.IsCM R[X] := by
  classical
  refine ⟨fun P hP => ?_⟩
  obtain ⟨hb1, hb2⟩ := height_polynomial P
  set p := P.comap C with hpdef
  have : p.IsPrime := Ideal.comap_isPrime C P
  obtain ⟨h, hh⟩ := exists_height p
  obtain ⟨l0, hl0, hr0, hlen0⟩ := ArtinAllFields.IsCM.out (A := R) p inferInstance
  rw [hh, ENat.natCast_le_natCast] at hlen0
  set l := l0.take h with hldef
  have hr : IsWeaklyRegular R l := weaklyRegular_take hr0 h
  have hlen : l.length = h := by rw [hldef, List.length_take]; omega
  have hlp : ∀ a ∈ l, a ∈ p := fun a ha => hl0 a (List.mem_of_mem_take ha)
  have hr' : IsWeaklyRegular R[X] (l.map C) := by
    rw [← Polynomial.algebraMap_eq]
    exact hr.of_flat
  have hmem : ∀ a ∈ l.map C, a ∈ P := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hlp b hb
  by_cases hcase : P = p.map C
  · exact ⟨l.map C, hmem, hr', by rw [List.length_map, hlen, ← hh]; exact hb2 hcase⟩
  have := hq l hr
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.ofList l)
  have hle : Ideal.ofList l ≤ p := ofList_le_iff.2 hlp
  obtain ⟨f, hfP, hf⟩ : ∃ f ∈ P, ∀ q ∈ hfin.toFinset, f ∉ q.map C := by
    by_contra hne
    push Not at hne
    obtain ⟨q, hq', hPq⟩ := (Ideal.subset_union_prime (⊥ : Ideal R) ⊥ (s := hfin.toFinset)
      (f := fun q => q.map (C : R →+* R[X]))
      (fun q hq' _ _ => by
        have := (hfin.mem_toFinset.1 hq').1.1
        exact Ideal.isPrime_map_C_of_isPrime)).1 fun x hx => by
        obtain ⟨q, hq', hxq⟩ := hne x hx
        simp only [Set.mem_iUnion]
        exact ⟨q, hq', hxq⟩
    have hqm := hfin.mem_toFinset.1 hq'
    have hpq : p ≤ q := fun a ha => by
      have := Ideal.mem_map_C_iff.1 (hPq (show C a ∈ P from ha)) 0
      rwa [Polynomial.coeff_C_zero] at this
    have hqp : q = p := le_antisymm (hqm.2 ⟨inferInstance, hle⟩ hpq) hpq
    subst hqp
    exact hcase (le_antisymm hPq (Ideal.map_le_iff_le_comap.2 le_rfl))
  refine ⟨l.map C ++ [f], ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hmem a ha
    · rw [List.mem_singleton.1 ha]; exact hfP
  · rw [append_singleton_iff, ← Ideal.map_ofList]
    refine ⟨hr', fun g hg => ?_⟩
    rw [Ideal.mem_map_C_iff] at hg ⊢
    let J := Ideal.ofList l
    have hF : f.map (Ideal.Quotient.mk J) ∈ nonZeroDivisors (R ⧸ J)[X] := by
      rw [Polynomial.mem_nonZeroDivisors_iff]
      intro c hc
      by_contra hc0
      obtain ⟨Q, hQ, hle'⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing (R ⧸ J) c hc0
      have hQ' : Q ∈ minimalPrimes (R ⧸ J) := associatedPrimes_eq_minimalPrimes (R ⧸ J) ▸ hQ
      refine hf _ (hfin.mem_toFinset.2 (comap_minimal hQ')) (Ideal.mem_map_C_iff.2 fun n => ?_)
      refine Ideal.mem_comap.2 (hle' ?_)
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, mul_comm]
      have := congrArg (fun q => q.coeff n) hc
      simpa [Polynomial.coeff_smul, Polynomial.coeff_map] using this
    have h0 : g.map (Ideal.Quotient.mk J) * f.map (Ideal.Quotient.mk J) = 0 := by
      rw [← Polynomial.map_mul, mul_comm]
      ext n
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hg n)
    have h1 := (mul_right_mem_nonZeroDivisors_eq_zero_iff hF).1 h0
    intro n
    have := congrArg (fun q => q.coeff n) h1
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · rw [List.length_append, List.length_map, hlen, List.length_singleton, Nat.cast_add,
      Nat.cast_one, ← hh]
    exact hb1

end ArtinAllFieldsProofs.RCm2
