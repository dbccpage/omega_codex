import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.TraceFormDiscriminant

noncomputable section

namespace PadicSections
namespace V

open Polynomial

theorem exists_pow_mem_span_singleton_of_isIntegral {Q : Type*} [CommRing Q] [IsDomain Q] {y : FractionRing Q}
    (hy : IsIntegral Q y) {g a : Q}
    (ha : algebraMap Q (FractionRing Q) a = algebraMap Q (FractionRing Q) g * y) :
    ∃ n, a ^ n ∈ Ideal.span {g} := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.natDegree, ?_⟩
  have h1 : algebraMap Q (FractionRing Q) (∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * g ^ (p.natDegree - i) * a ^ i) = 0 := by
    rw [← mul_zero ((algebraMap Q (FractionRing Q) g) ^ p.natDegree), ← hpy,
      Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, map_mul, map_pow, map_pow, ha, mul_pow, ← pow_sub_mul_pow _ hi']
    ring
  have h2 := IsFractionRing.injective Q (FractionRing Q) (h1.trans (map_zero _).symm)
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree, one_mul] at h2
  have h3 : a ^ p.natDegree =
      -∑ i ∈ Finset.range p.natDegree, p.coeff i * g ^ (p.natDegree - i) * a ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h2
  rw [h3]
  refine (Ideal.span {g}).neg_mem (Ideal.sum_mem _ fun i hi => ?_)
  refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
    (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self g) _ ?_))
  have := Finset.mem_range.mp hi
  omega

theorem mem_ideal_of_pow_mem_of_monogenic_quotient {K Q : Type*} [Field K] [CommRing Q] [Algebra K Q] (I : Ideal Q) (θ : Q)
    (φ a b : Polynomial K) (hab : a * φ + b * Polynomial.derivative φ = 1)
    (hφ : Polynomial.aeval θ φ ∈ I) (hgen : ∀ w : Q, ∃ β : Polynomial K, w - Polynomial.aeval θ β ∈ I)
    (w : Q) (n : ℕ) (hw : w ^ n ∈ I) : w ∈ I := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero] at hw
    rw [(Ideal.eq_top_iff_one I).mpr hw]
    exact Submodule.mem_top
  obtain ⟨β, hβ⟩ := hgen w
  let J : Ideal (Polynomial K) :=
    RingHom.ker ((Ideal.Quotient.mk I).comp (Polynomial.aeval θ).toRingHom)
  have hJ : ∀ p, p ∈ J ↔ Polynomial.aeval θ p ∈ I := fun p => by
    simp only [J, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rfl
  have hsq : Squarefree φ := Polynomial.Separable.squarefree ((Polynomial.separable_def φ).mpr ⟨a, b, hab⟩)
  have hdφ : Submodule.IsPrincipal.generator J ∣ φ :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp ((hJ φ).mpr hφ)
  have hβn : β ^ n ∈ J := by
    rw [hJ, map_pow]
    have : Polynomial.aeval θ β ^ n - w ^ n ∈ I := by
      obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (Polynomial.aeval θ β) w n
      rw [hq]
      refine I.mul_mem_right _ ?_
      rw [← neg_sub]
      exact I.neg_mem hβ
    simpa using I.add_mem this hw
  have hβ' : β ∈ J := (Submodule.IsPrincipal.mem_iff_generator_dvd J).mpr
    (((hsq.squarefree_of_dvd hdφ).dvd_pow_iff_dvd hn.ne').mp
      ((Submodule.IsPrincipal.mem_iff_generator_dvd J).mp hβn))
  simpa using I.add_mem hβ ((hJ β).mp hβ')

theorem mem_range_algebraMap_of_mul_ideal_key {Q : Type*} [CommRing Q] [IsDomain Q] (I : Ideal Q)
    (hrad : ∀ w : Q, ∀ n : ℕ, w ^ n ∈ I → w ∈ I) {r : ℕ} (G H : Fin r → Q)
    (hI : I = Ideal.span (Set.range G)) (d : Q) (hd : d ≠ 0) (hsum : ∑ i, G i * H i = d)
    (hGH : ∀ i j, G i * H j ∈ Ideal.span {d}) (y : FractionRing Q) (hy : IsIntegral Q y)
    (hyI : ∀ g ∈ I, ∃ a, algebraMap Q (FractionRing Q) a = algebraMap Q (FractionRing Q) g * y) :
    ∃ a, algebraMap Q (FractionRing Q) a = y := by
  have hGI : ∀ i, G i ∈ I := fun i => hI ▸ Ideal.subset_span ⟨i, rfl⟩
  choose a ha using fun i => hyI (G i) (hGI i)
  have haI : ∀ i, a i ∈ I := fun i => by
    obtain ⟨n, hn⟩ := exists_pow_mem_span_singleton_of_isIntegral hy (ha i)
    exact hrad _ n ((Ideal.span_singleton_le_iff_mem I).mpr (hGI i) hn)
  have hHI : ∀ i, ∀ w ∈ I, H i * w ∈ Ideal.span {d} := by
    intro i w hw
    rw [hI] at hw
    induction hw using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      rw [mul_comm]
      exact hGH j i
    | zero => rw [mul_zero]; exact Ideal.zero_mem _
    | add u v _ _ hu hv => rw [mul_add]; exact Ideal.add_mem _ hu hv
    | smul s u _ hu => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hu
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp
    (Ideal.sum_mem _ fun i _ => hHI i (a i) (haI i) : ∑ i, H i * a i ∈ Ideal.span {d})
  refine ⟨b, ?_⟩
  have hd' : algebraMap Q (FractionRing Q) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Q _)).mpr hd
  apply mul_left_cancel₀ hd'
  rw [← map_mul, mul_comm d b, hb, map_sum, ← hsum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, ha i]
  ring

theorem exists_algebraMap_eq_of_ideal_pow_mul {Q : Type*} [CommRing Q] [IsDomain Q] (I : Ideal Q)
    (hrad : ∀ w : Q, ∀ n : ℕ, w ^ n ∈ I → w ∈ I) {r : ℕ} (G H : Fin r → Q)
    (hI : I = Ideal.span (Set.range G)) (d : Q) (hd : d ≠ 0) (hsum : ∑ i, G i * H i = d)
    (hGH : ∀ i j, G i * H j ∈ Ideal.span {d}) (N : ℕ) :
    ∀ y : FractionRing Q, IsIntegral Q y →
      (∀ z ∈ I ^ N, ∃ a, algebraMap Q (FractionRing Q) a = algebraMap Q (FractionRing Q) z * y) →
      ∃ a, algebraMap Q (FractionRing Q) a = y := by
  induction N with
  | zero =>
    intro y _ h
    obtain ⟨a, ha⟩ := h 1 (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    exact ⟨a, by rw [ha, map_one, one_mul]⟩
  | succ N ih =>
    intro y hy h
    refine ih y hy fun z hz => ?_
    refine mem_range_algebraMap_of_mul_ideal_key I hrad G H hI d hd hsum hGH _ (isIntegral_algebraMap.mul hy)
      fun g hg => ?_
    obtain ⟨a, ha⟩ := h (z * g) (by rw [pow_succ]; exact Ideal.mul_mem_mul hz hg)
    exact ⟨a, by rw [ha, map_mul]; ring⟩

section

variable {K : Type*} [Field K] {m : ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K}

attribute [local instance] TableRingPolynomialAlgebra

theorem eq_zero_of_aeval_mulTableRing_eq_zero (hli : LinearIndependent K (MulTableMonomial K m c)) (p : Polynomial K)
    (hp : Polynomial.aeval (Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X none)) p = 0) :
    p = 0 := by
  have h := Fintype.linearIndependent_iff.mp (linearIndependent_mulTableRing_omega hli) (Pi.single 0 p) ?_ 0
  · simpa using h
  · simp [Pi.single_apply, ite_smul, mulTableRing_smul_eq_aeval_mul, hp]

end

theorem exists_sub_aeval_mem_ideal_mulTableRing {K : Type*} [Field K] {m : ℕ}
    {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K} (I : Ideal (MulTableRing K m c))
    (θ : MulTableRing K m c)
    (hx : ∃ α : Polynomial K,
      Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X none) - Polynomial.aeval θ α ∈ I)
    (hom : ∀ j, ∃ β : Polynomial K,
      Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some j)) - Polynomial.aeval θ β ∈ I)
    (w : MulTableRing K m c) : ∃ β : Polynomial K, w - Polynomial.aeval θ β ∈ I := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
  induction p using MvPolynomial.induction_on
  · rename_i a
    refine ⟨Polynomial.C a, ?_⟩
    rw [Polynomial.aeval_C, show Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.C a) =
      algebraMap K (MulTableRing K m c) a from rfl, sub_self]
    exact I.zero_mem
  · rename_i p q hp hq
    obtain ⟨β₁, h₁⟩ := hp
    obtain ⟨β₂, h₂⟩ := hq
    refine ⟨β₁ + β₂, ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact I.add_mem h₁ h₂
  · rename_i p v hp
    obtain ⟨β₁, h₁⟩ := hp
    obtain ⟨β₂, h₂⟩ : ∃ β : Polynomial K,
        Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X v) - Polynomial.aeval θ β ∈ I := by
      cases v with
      | none => exact hx
      | some j => exact hom j
    refine ⟨β₁ * β₂, ?_⟩
    have e : ∀ A B C D : MulTableRing K m c, A * B - C * D = (A - C) * B + C * (B - D) :=
      fun A B C D => by ring
    rw [map_mul, map_mul, e]
    exact I.add_mem (I.mul_mem_right _ h₁) (I.mul_mem_left _ h₂)

theorem tableRingIntegrallyClosed_holds : TableRingIntegrallyClosed.{0} := by
  intro K _ m c C hpoly hholds hdom hli
  obtain ⟨hmon, hdisc, hab⟩ := hpoly
  obtain ⟨hsum, hGH, hGM, hφ, hx, hom⟩ := hholds
  rw [isIntegrallyClosed_iff (FractionRing (MulTableRing K m c))]
  intro f hf
  let xx := Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X none)
  let om : Fin (m + 1) → MulTableRing K m c := fun i => Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some i))
  let ψ := algebraMap K (MulTableRing K m c)
  let G : Fin C.r → MulTableRing K m c := fun i => MulTableEval ψ xx om (C.g i)
  let H : Fin C.r → MulTableRing K m c := fun i => MulTableEval ψ xx om (C.h i)
  let Θ := MulTableEval ψ xx om C.θ
  let d := C.de.eval₂ ψ xx
  let I : Ideal (MulTableRing K m c) := Ideal.span (Set.range G)
  have hGI : ∀ i, G i ∈ I := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hsumI : ∀ t : Fin C.r → ℕ × Fin (m + 1) →₀ K, ∑ i, G i * MulTableEval ψ xx om (t i) ∈ I :=
    fun t => Ideal.sum_mem _ fun i _ => I.mul_mem_right _ (hGI i)
  have hd0 : d ≠ 0 := fun h => hmon.ne_zero (eq_zero_of_aeval_mulTableRing_eq_zero hli _ h)
  have hrad : ∀ w : MulTableRing K m c, ∀ n : ℕ, w ^ n ∈ I → w ∈ I := by
    refine mem_ideal_of_pow_mem_of_monogenic_quotient I Θ C.φ C.a C.b hab ?_ ?_
    · show C.φ.eval₂ ψ Θ ∈ I
      rw [hφ]
      exact hsumI _
    · refine exists_sub_aeval_mem_ideal_mulTableRing I Θ ⟨C.α, ?_⟩ fun j => ⟨C.β j, ?_⟩
      · have e : xx - C.α.eval₂ ψ Θ = ∑ i, G i * MulTableEval ψ xx om (C.u i) := by
          rw [sub_eq_iff_eq_add']
          exact hx
        show xx - C.α.eval₂ ψ Θ ∈ I
        rw [e]
        exact hsumI _
      · have e : om j - (C.β j).eval₂ ψ Θ = ∑ i, G i * MulTableEval ψ xx om (C.w j i) := by
          rw [sub_eq_iff_eq_add']
          exact hom j
        show om j - (C.β j).eval₂ ψ Θ ∈ I
        rw [e]
        exact hsumI _
  have hIle : I ≤ (Ideal.span {d}).radical := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h : G i ^ C.M ∈ Ideal.span {d} :=
      Ideal.mem_span_singleton'.mpr ⟨MulTableEval ψ xx om (C.s i), by rw [mul_comm]; exact (hGM i).symm⟩
    exact Ideal.mem_radical_of_pow_mem (Ideal.le_radical h)
  obtain ⟨n0, hn0⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIle
    (Submodule.fg_span (Set.finite_range G))
  have hN : I ^ (n0 * C.M) ≤ Ideal.span {d ^ C.M} := by
    rw [pow_mul, ← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono hn0 C.M
  obtain ⟨a0, ha0⟩ := exists_eq_tableDiscriminant_mul hli f hf
  have hdM : algebraMap (MulTableRing K m c) (FractionRing (MulTableRing K m c)) (C.q.eval₂ ψ xx * a0) =
      algebraMap (MulTableRing K m c) (FractionRing (MulTableRing K m c)) (d ^ C.M) * f := by
    have e : d ^ C.M = Polynomial.aeval xx (TableDiscriminant c) * C.q.eval₂ ψ xx := by
      show (C.de.eval₂ ψ xx) ^ C.M = _
      rw [← Polynomial.eval₂_pow, hdisc, Polynomial.eval₂_mul]
      rfl
    rw [e, map_mul, map_mul, ha0]
    ring
  refine exists_algebraMap_eq_of_ideal_pow_mul I hrad G H rfl d hd0 hsum
    (fun i j => Ideal.mem_span_singleton'.mpr ⟨MulTableEval ψ xx om (C.e i j), by rw [mul_comm]; exact (hGH i j).symm⟩)
    (n0 * C.M) f hf fun z hz => ?_
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp (hN hz)
  refine ⟨b * (C.q.eval₂ ψ xx * a0), ?_⟩
  rw [map_mul, hdM, map_mul]
  ring

end V
end PadicSections
