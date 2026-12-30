import Mathlib

noncomputable section

open Classical Cardinal

namespace PadicSections.G.TrdegStrictDrop

theorem trdeg_lt {F A B : Type} [Field F] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra F A] [Algebra F B] [Algebra.FiniteType F A] (π : A →ₐ[F] B) (hπ : Function.Surjective π)
    {c : A} (hc : c ≠ 0) (hπc : π c = 0) : Algebra.trdeg F B < Algebra.trdeg F A := by
  have : Algebra.FiniteType F B := Algebra.FiniteType.of_surjective π hπ
  have : FaithfulSMul F B := (faithfulSMul_iff_algebraMap_injective F B).mpr (algebraMap F B).injective
  have : FaithfulSMul F A := (faithfulSMul_iff_algebraMap_injective F A).mpr (algebraMap F A).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F B
  have hfin : #s < ℵ₀ := by
    rw [hs.cardinalMk_eq_trdeg]; exact trdeg_lt_aleph0_of_finiteType
  have : Finite s := Cardinal.lt_aleph0_iff_finite.mp hfin
  have hlift : ∀ i : s, ∃ a : A, π a = i := fun i => hπ i
  choose t ht using hlift
  have hcomp : (π : A → B) ∘ t = ((↑) : s → B) := funext ht
  have hti : AlgebraicIndependent F t := AlgebraicIndependent.of_comp π (by rw [hcomp]; exact hs.1)
  by_contra hle
  push Not at hle
  have hle' : Algebra.trdeg F A ≤ #s := by rw [hs.cardinalMk_eq_trdeg]; exact hle
  have htb : IsTranscendenceBasis F t := hti.isTranscendenceBasis_of_trdeg_le_of_finite hle'
  have halg := htb.isAlgebraic
  have hne := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker π) hc (RingHom.mem_ker.2 hπc)
    (halg.isAlgebraic c)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Ideal.mem_comap, RingHom.mem_ker] at ha
  have hmem : (a : A) ∈ (MvPolynomial.aeval (R := F) t).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  obtain ⟨Q, hQ⟩ := hmem
  have h1 : MvPolynomial.aeval ((↑) : s → B) Q = 0 := by
    rw [← hcomp]
    show MvPolynomial.aeval (fun i => π (t i)) Q = 0
    rw [← MvPolynomial.comp_aeval_apply]
    have e : MvPolynomial.aeval t Q = (a : A) := hQ
    rw [e]
    exact ha
  have hQ0 : Q = 0 := hs.1 (by rw [h1, map_zero])
  apply ha0
  apply Subtype.ext
  rw [← hQ, hQ0, map_zero]
  rfl

end PadicSections.G.TrdegStrictDrop
