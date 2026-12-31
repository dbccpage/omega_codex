import Mathlib
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.FiniteOrderPointSelection
open Polynomial

theorem monic_const {S T : Type} [CommRing S] [CommRing T] [IsDomain T] [Algebra S T] {x : T} (hx : x ≠ 0)
    (hi : IsIntegral S x) : ∃ p : S[X], p.Monic ∧ aeval x p = 0 ∧ algebraMap S T (p.coeff 0) ≠ 0 := by
  classical
  have hex : ∃ n, ∃ p : S[X], p.Monic ∧ p.natDegree = n ∧ aeval x p = 0 := by
    obtain ⟨p, hm, hp⟩ := hi
    exact ⟨_, p, hm, rfl, by rwa [aeval_def]⟩
  obtain ⟨p, hm, hd, hp⟩ := Nat.find_spec hex
  refine ⟨p, hm, hp, fun h0 => ?_⟩
  have h1 : aeval x (X * divX p) = 0 := by
    have := congrArg (aeval x) (X_mul_divX_add p)
    rw [map_add, aeval_C, h0, add_zero, hp] at this
    exact this
  rw [map_mul, aeval_X, mul_eq_zero] at h1
  have h2 := h1.resolve_left hx
  have hpos : 0 < p.natDegree := by
    by_contra h
    have : p = 1 := eq_one_of_monic_natDegree_zero hm (by omega)
    rw [this, map_one] at hp
    exact one_ne_zero hp
  have hmon : (divX p).Monic := by
    unfold Monic leadingCoeff
    rw [natDegree_divX_eq_natDegree_tsub_one, coeff_divX, Nat.sub_add_cancel hpos]
    exact hm
  exact Nat.find_min hex (m := p.natDegree - 1) (by omega)
    ⟨divX p, hmon, by rw [natDegree_divX_eq_natDegree_tsub_one, hd], h2⟩

theorem kill_const {S T L : Type} [CommRing S] [CommRing T] [CommRing L] [Algebra S T] (p : S[X]) (e : T)
    (y : T →+* L) (hp : y (aeval e p) = 0) (he : y e = 0) : y (algebraMap S T (p.coeff 0)) = 0 := by
  have := congrArg (fun t => y (aeval e t)) (X_mul_divX_add p)
  simp only [map_add, map_mul, aeval_X, aeval_C, he, zero_mul, zero_add, hp] at this
  exact this

theorem quot_integral {S T : Type} [CommRing S] [CommRing T] [Algebra S T] [Algebra.IsIntegral S T]
    (d : Ideal S) (Q : Ideal T) (h : d ≤ Q.comap (algebraMap S T)) :
    letI : Algebra (S ⧸ d) (T ⧸ Q) := (Ideal.quotientMap Q (algebraMap S T) h).toAlgebra
    Algebra.IsIntegral (S ⧸ d) (T ⧸ Q) := by
  letI : Algebra (S ⧸ d) (T ⧸ Q) := (Ideal.quotientMap Q (algebraMap S T) h).toAlgebra
  refine ⟨fun z => ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨P, hP, hP0⟩ := Algebra.IsIntegral.isIntegral (R := S) z
  refine ⟨P.map (Ideal.Quotient.mk _), hP.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← map_zero (Ideal.Quotient.mk Q), ← hP0, Polynomial.hom_eval₂]
  rfl

theorem go_down {S T : Type} [CommRing S] [CommRing T] [Algebra S T] [Algebra.IsIntegral S T]
    (d : Ideal S) [IsIntegrallyClosed (S ⧸ d)] (Q : Ideal T) [Q.IsPrime] (hQ : Q.comap (algebraMap S T) = d)
    (q : Ideal S) [q.IsPrime] (hdq : d ≤ q) (P : Ideal T) [P.IsPrime] (hQP : Q ≤ P)
    (hqP : q ≤ P.comap (algebraMap S T)) :
    ∃ Q1 : Ideal T, Q1.IsPrime ∧ Q ≤ Q1 ∧ Q1 ≤ P ∧ Q1.comap (algebraMap S T) = q := by
  have h : d ≤ Q.comap (algebraMap S T) := hQ.ge
  letI : Algebra (S ⧸ d) (T ⧸ Q) := (Ideal.quotientMap Q (algebraMap S T) h).toAlgebra
  haveI := quot_integral d Q h
  have hinj : Function.Injective (algebraMap (S ⧸ d) (T ⧸ Q)) := Ideal.quotientMap_injective' hQ.le
  haveI : FaithfulSMul (S ⧸ d) (T ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hmkd : Function.Surjective (Ideal.Quotient.mk d) := Ideal.Quotient.mk_surjective
  have hmkQ : Function.Surjective (Ideal.Quotient.mk Q) := Ideal.Quotient.mk_surjective
  have hkd : RingHom.ker (Ideal.Quotient.mk d) ≤ q := by rw [Ideal.mk_ker]; exact hdq
  have hkQ : RingHom.ker (Ideal.Quotient.mk Q) ≤ P := by rw [Ideal.mk_ker]; exact hQP
  let qq : Ideal (S ⧸ d) := q.map (Ideal.Quotient.mk d)
  haveI hqq : qq.IsPrime := Ideal.map_isPrime_of_surjective hmkd hkd
  let PP : Ideal (T ⧸ Q) := P.map (Ideal.Quotient.mk Q)
  haveI : PP.IsPrime := Ideal.map_isPrime_of_surjective hmkQ hkQ
  let pp : Ideal (S ⧸ d) := PP.comap (algebraMap (S ⧸ d) (T ⧸ Q))
  haveI : pp.IsPrime := Ideal.comap_isPrime _ _
  haveI : PP.LiesOver pp := ⟨rfl⟩
  have hcomQ : ∀ s, algebraMap (S ⧸ d) (T ⧸ Q) (Ideal.Quotient.mk d s) = Ideal.Quotient.mk Q (algebraMap S T s) :=
    fun s => Ideal.quotientMap_mk
  have hle : qq ≤ pp := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hmkd).1 hr
    show algebraMap (S ⧸ d) (T ⧸ Q) (Ideal.Quotient.mk d s) ∈ PP
    rw [hcomQ]
    exact Ideal.mem_map_of_mem _ (hqP hs)
  obtain ⟨Q1, hQ1P, hQ1, hlies⟩ := Ideal.exists_ideal_le_liesOver_of_le PP hle
  refine ⟨Q1.comap (Ideal.Quotient.mk Q), Ideal.comap_isPrime _ _, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · show Ideal.Quotient.mk Q x ∈ Q1
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact Q1.zero_mem
  · have : Ideal.Quotient.mk Q x ∈ PP := hQ1P hx
    rw [Ideal.mem_map_iff_of_surjective _ hmkQ] at this
    obtain ⟨x1, hx1, hxe⟩ := this
    rw [Ideal.Quotient.eq] at hxe
    have := P.sub_mem hx1 (hQP hxe)
    rwa [sub_sub_cancel] at this
  · ext s
    have ho := hlies.over
    simp only [Ideal.mem_comap]
    rw [← hcomQ]
    constructor
    · intro hs
      have : Ideal.Quotient.mk d s ∈ qq := by rw [ho]; exact hs
      rw [Ideal.mem_map_iff_of_surjective _ hmkd] at this
      obtain ⟨t, ht, hts⟩ := this
      rw [Ideal.Quotient.eq] at hts
      have := q.sub_mem ht (hdq hts)
      rwa [sub_sub_cancel] at this
    · intro hs
      have : Ideal.Quotient.mk d s ∈ qq := Ideal.mem_map_of_mem _ hs
      rw [ho] at this
      exact this


theorem pick_const {S T : Type} [CommRing S] [CommRing T] [Algebra S T] [Algebra.IsIntegral S T]
    (Q1 : Ideal T) [Q1.IsPrime] {e : T} (he : e ∉ Q1) :
    ∃ b : S, b ∉ Q1.comap (algebraMap S T) ∧ ∀ {L : Type} [CommRing L] (y : T →+* L), Q1 ≤ RingHom.ker y → y e = 0 →
      y (algebraMap S T b) = 0 := by
  have hne : Ideal.Quotient.mk Q1 e ≠ 0 := fun h => he (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hi : IsIntegral S (Ideal.Quotient.mk Q1 e) :=
    (Algebra.IsIntegral.isIntegral (R := S) e).map (Ideal.Quotient.mkₐ S Q1)
  obtain ⟨p, -, hp, h0⟩ := monic_const hne hi
  refine ⟨p.coeff 0, fun hb => h0 ?_, fun y hy hye => kill_const p e y ?_ hye⟩
  · show Ideal.Quotient.mk Q1 (algebraMap S T (p.coeff 0)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 hb
  · apply hy
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ S Q1) e p
    rw [Ideal.Quotient.mkₐ_eq_mk] at this
    rw [← this]
    exact hp

end ArtinGaloisProofs.FiniteOrderPointSelection
