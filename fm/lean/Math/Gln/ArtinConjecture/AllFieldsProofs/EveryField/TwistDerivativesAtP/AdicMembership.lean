import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
import Mathlib.Algebra.CharP.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.KuranishiAtP
open IsLocalRing

section
variable {B : Type} [CommRing B] {M : Type} [AddCommGroup M] [Module B M]
  {ι : Type} [Fintype ι] (b : Module.Basis ι B M) (I : Ideal B)

theorem tw_mem_smul_top_iff (x : M) : x ∈ I • (⊤ : Submodule B M) ↔ ∀ j, b.repr x j ∈ I := by
  constructor
  · intro hx j
    refine Submodule.smul_induction_on (p := fun y => b.repr y j ∈ I) hx ?_ ?_
    · intro r hr n _
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact I.mul_mem_right _ hr
    · intro x y hx hy
      simp only [map_add, Finsupp.add_apply]
      exact I.add_mem hx hy
  · intro h
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (h j) Submodule.mem_top

theorem tw_ideal_smul_top (J : Ideal B) (x : B) : x ∈ J • (⊤ : Submodule B B) ↔ x ∈ J := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

include b in
theorem tw_isAdicComplete [IsAdicComplete I B] : IsAdicComplete I M := by
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    apply b.repr.injective
    ext j
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    apply IsHausdorff.haus' (I := I) (b.repr x j)
    intro n
    have h1 := SModEq.sub_mem.mp (hx n)
    rw [sub_zero, tw_mem_smul_top_iff b] at h1
    rw [SModEq.sub_mem, sub_zero, tw_ideal_smul_top]
    exact h1 j
  · intro f hf
    choose L hL using fun j => IsPrecomplete.prec' (I := I) (fun n => b.repr (f n) j) (by
      intro m n hmn
      have h1 := SModEq.sub_mem.mp (hf hmn)
      rw [tw_mem_smul_top_iff b] at h1
      rw [SModEq.sub_mem, tw_ideal_smul_top]
      simpa using h1 j)
    refine ⟨∑ j, L j • b j, fun n => ?_⟩
    rw [SModEq.sub_mem, tw_mem_smul_top_iff b]
    intro j
    have h1 := SModEq.sub_mem.mp (hL j n)
    rw [tw_ideal_smul_top] at h1
    have e : (b.repr (∑ j, L j • b j)) j = L j := by
      rw [b.repr_sum_self]
    rw [map_sub, Finsupp.sub_apply, e]
    exact h1
end

section
variable {A : Type} [CommRing A]

theorem tw_pow_prime_pow {p : ℕ} (hp : p.Prime) {K : Ideal A} (hpK : (p : A) ∈ K) {z : A} (hz : z ∈ K)
    (n : ℕ) : (1 + z) ^ (p ^ n) - 1 ∈ K ^ (n + 1) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    set w := (1 + z) ^ (p ^ n) - 1 with hwdef
    have hw : (1 + z) ^ (p ^ n) = 1 + w := by rw [hwdef]; ring
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (1 : A) w
    rw [show p ^ (n + 1) = p ^ n * p from pow_succ p n, pow_mul (1 + z), hw, hr]
    have h1 : w ^ p ∈ K ^ (n + 1 + 1) := by
      have h2 := Ideal.pow_mem_pow ih p
      rw [← pow_mul] at h2
      exact Ideal.pow_le_pow_right (by nlinarith [hp.two_le]) h2
    have h2 : (p : A) * 1 * w * r ∈ K ^ (n + 1 + 1) := by
      rw [pow_succ']
      have e : (p : A) * 1 * w * r = (p : A) * (w * r) := by ring
      rw [e]
      exact Ideal.mul_mem_mul hpK (Ideal.mul_mem_right _ _ ih)
    have e : (1 : A) ^ p + w ^ p + (p : A) * 1 * w * r - 1 = w ^ p + (p : A) * 1 * w * r := by ring
    rw [e]
    exact Ideal.add_mem _ h1 h2

theorem tw_pow_sub_pow {p : ℕ} (hp : p.Prime) {K : Ideal A} (hpK : (p : A) ∈ K) {u : A} (hu : u - 1 ∈ K)
    (n : ℕ) {m m' : ℕ} (h : m ≡ m' [MOD p ^ n]) : u ^ m - u ^ m' ∈ K ^ (n + 1) := by
  have key : ∀ a c : ℕ, u ^ (a + p ^ n * c) - u ^ a ∈ K ^ (n + 1) := by
    intro a c
    have h0 := tw_pow_prime_pow hp hpK hu n
    rw [add_sub_cancel] at h0
    rw [pow_add u, pow_mul u, ← mul_sub_one]
    apply Ideal.mul_mem_left
    obtain ⟨e, he⟩ := sub_dvd_pow_sub_pow (u ^ p ^ n) 1 c
    rw [one_pow] at he
    rw [he]
    exact Ideal.mul_mem_right _ _ h0
  rcases le_total m m' with hle | hle
  · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).mp h
    have e : m' = m + p ^ n * c := by rw [← hc, Nat.add_sub_cancel' hle]
    rw [e, ← neg_sub]
    exact neg_mem (key m c)
  · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).mp h.symm
    have e : m = m' + p ^ n * c := by rw [← hc, Nat.add_sub_cancel' hle]
    rw [e]
    exact key m' c
end

theorem tw_p_mem (p : ℕ) (B : Type) [CommRing B] [IsLocalRing B] (h : IsAdicComplete (Ideal.span {(p : B)}) B) :
    (p : B) ∈ maximalIdeal B := by
  by_contra hn
  have hu : IsUnit (p : B) := by
    by_contra h'
    exact hn ((IsLocalRing.mem_maximalIdeal _).mpr h')
  have htop : Ideal.span {(p : B)} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
  have h10 : (1 : B) = 0 := by
    have := h
    apply IsHausdorff.haus' (I := Ideal.span {(p : B)}) (1 : B)
    intro n
    rw [htop, Ideal.top_pow, Submodule.top_smul]
    exact SModEq.top
  exact one_ne_zero h10

theorem tw_root_pow_mem {B : Type} [CommRing B] {I : Ideal B} {Q : Polynomial B} (d : Q.IsDistinguishedAt I) :
    AdjoinRoot.root Q ^ Q.natDegree ∈ I.map (algebraMap B (AdjoinRoot Q)) := by
  have e := congrArg (Polynomial.eval₂ (AdjoinRoot.of Q) (AdjoinRoot.root Q)) d.monic.as_sum
  rw [AdjoinRoot.eval₂_root] at e
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C] at e
  have e2 : AdjoinRoot.root Q ^ Q.natDegree =
      -∑ i ∈ Finset.range Q.natDegree, AdjoinRoot.of Q (Q.coeff i) * AdjoinRoot.root Q ^ i := by
    rw [eq_neg_iff_add_eq_zero]; exact e.symm
  rw [e2]
  refine neg_mem (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ ?_)
  rw [← AdjoinRoot.algebraMap_eq]
  exact Ideal.mem_map_of_mem _ (d.mem (Finset.mem_range.mp hi))

theorem tw_K_pow_le {B : Type} [CommRing B] {I : Ideal B} {Q : Polynomial B} (d : Q.IsDistinguishedAt I) :
    (Ideal.span {AdjoinRoot.root Q} ⊔ I.map (algebraMap B (AdjoinRoot Q))) ^ (Q.natDegree + 1) ≤
      I.map (algebraMap B (AdjoinRoot Q)) := by
  refine le_trans Ideal.sup_pow_add_le_pow_sup_pow (sup_le ?_ (by rw [pow_one]))
  rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
  exact tw_root_pow_mem d

theorem tw_mem_map_pow_iff {B A : Type} [CommRing B] [CommRing A] [Algebra B A] {ι : Type} [Fintype ι]
    (b : Module.Basis ι B A) (I : Ideal B) (n : ℕ) (x : A) :
    x ∈ (I.map (algebraMap B A)) ^ n ↔ ∀ j, b.repr x j ∈ I ^ n := by
  rw [← Ideal.map_pow, ← tw_mem_smul_top_iff b, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]

theorem tw_local {p : ℕ} (hp : p.Prime) {O B : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] [CommRing B] [IsLocalRing B] [Algebra O B]
    (hpB : (p : B) ∈ maximalIdeal B) {x : O} (hx : x ∈ maximalIdeal O) :
    algebraMap O B x ∈ maximalIdeal B := by
  by_contra hfx
  have hu : IsUnit (algebraMap O B x) := by
    by_contra h
    exact hfx ((IsLocalRing.mem_maximalIdeal _).mpr h)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu
    exact not_isUnit_zero hu
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨j, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
  have hj : j ≠ 0 := by
    rintro rfl
    rw [pow_zero, mul_one] at hv
    exact (IsLocalRing.mem_maximalIdeal _).mp hx (hv ▸ v.isUnit)
  have hϖu : IsUnit (algebraMap O B ϖ) := by
    refine isUnit_of_dvd_unit ?_ hu
    refine map_dvd _ ?_
    rw [hv]
    exact Dvd.dvd.mul_left (dvd_pow_self ϖ hj) _
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨k, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
  have h1 : IsUnit (algebraMap O B (p : O)) := by
    rw [hw, map_mul, map_pow]
    exact (w.isUnit.map _).mul (hϖu.pow _)
  rw [map_natCast] at h1
  exact (IsLocalRing.mem_maximalIdeal _).mp hpB h1

end ArtinAllFieldsProofs.KuranishiAtP
