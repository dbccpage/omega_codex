import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.SubfieldPreimage
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeCoefficientField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob qN)

theorem fix_int {L : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal L) (y : 𝓞 L) :
    g • (algebraMap (𝓞 L) Zb y) = algebraMap (𝓞 L) Zb y := by
  apply Subtype.ext
  show g ((y : L) : Qb) = ((y : L) : Qb)
  exact hg ⟨(y : L), (y : L).2⟩

theorem frob_pow {k : Fld} {P : Ideal Zb} {f : AbsGaloisRat} (hf : IsFrob k P f) (n : ℕ) (x : Zb) :
    Ideal.Quotient.mk P (f ^ n • x) = Ideal.Quotient.mk P x ^ (qN k P ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h1 : Ideal.Quotient.mk P (f • (f ^ n • x)) = Ideal.Quotient.mk P (f ^ n • x) ^ qN k P := by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hf.2 _
    rw [pow_succ', mul_smul, h1, ih, ← pow_mul, pow_succ, mul_comm (qN k P ^ n)]

theorem res_inj {L : Fld} (P : Ideal Zb) :
    Function.Injective (Ideal.quotientMap P (algebraMap (𝓞 L) Zb) le_rfl) :=
  Ideal.quotientMap_injective

theorem root_bound {R : Type*} [CommRing R] [IsDomain R] [Finite R] (q0 d r : ℕ) (hq : 1 < q0) (hc : Nat.card R = q0 ^ d)
    (hr : r < d) (h : ∀ z : R, z ^ (q0 ^ r) = z) : r = 0 := by
  by_contra h0
  haveI := Fintype.ofFinite R
  have hq2 : 1 < q0 ^ r := Nat.one_lt_pow h0 hq
  set p : R[X] := X ^ (q0 ^ r) - X with hp
  have hdeg : p.natDegree = q0 ^ r := by
    rw [hp, natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq2]
  have hne : p ≠ 0 := by
    intro h0'; rw [h0'] at hdeg; simp at hdeg; omega
  have hsub : (Finset.univ : Finset R).val ⊆ p.roots := by
    intro z _
    rw [mem_roots hne]; simp [hp, h z]
  have h1 := card_le_degree_of_subset_roots hsub
  rw [hdeg, Finset.card_univ, ← Nat.card_eq_fintype_card, hc] at h1
  have := Nat.pow_lt_pow_right hq hr
  omega

theorem res_key {L : Fld} [NumberField L] {P : Ideal Zb} (hP : P.IsMaximal) (q0 d : ℕ) (hq : 1 < q0) (hd : 0 < d)
    (hQ : qN L P = q0 ^ d) {f' : AbsGaloisRat} (hf' : IsFrob L P f') {h : AbsGaloisRat} (hh : h ∈ Gal L) (N : ℕ)
    (hN : ∀ x : Zb, Ideal.Quotient.mk P (h • x) = Ideal.Quotient.mk P x ^ (q0 ^ N)) :
    ∃ s : ℕ, h * (f' ^ s)⁻¹ ∈ DworkFamily.St.Ine P := by
  set I := P.under (𝓞 L) with hI
  haveI : I.IsPrime := Ideal.IsPrime.comap _
  set φ := Ideal.quotientMap P (algebraMap (𝓞 L) Zb) (le_rfl : I ≤ _) with hφ
  have hφi : Function.Injective φ := res_inj P
  have hcard : Nat.card (𝓞 L ⧸ I) = q0 ^ d := hQ
  haveI : Finite (𝓞 L ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have fixF : ∀ z : 𝓞 L ⧸ I, z ^ (q0 ^ d) = z := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply hφi
    have e1 := frob_pow hf' 1 (algebraMap (𝓞 L) Zb y)
    rw [pow_one, pow_one, fix_int hf'.1, hQ] at e1
    rw [map_pow, hφ, Ideal.quotientMap_mk, ← e1]
  have fixH : ∀ z : 𝓞 L ⧸ I, z ^ (q0 ^ N) = z := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply hφi
    have e1 := hN (algebraMap (𝓞 L) Zb y)
    rw [fix_int hh] at e1
    rw [map_pow, hφ, Ideal.quotientMap_mk, ← e1]
  have iter : ∀ s : ℕ, ∀ z : 𝓞 L ⧸ I, z ^ (q0 ^ (d * s)) = z := by
    intro s
    induction s with
    | zero => intro z; simp
    | succ s ih => intro z; rw [Nat.mul_succ, pow_add, pow_mul', fixF, ih]
  have hdiv : d ∣ N := by
    have hr : ∀ z : 𝓞 L ⧸ I, z ^ (q0 ^ (N % d)) = z := by
      intro z
      have := fixH z
      rw [← Nat.div_add_mod N d, pow_add, pow_mul, iter] at this
      exact this
    have := root_bound q0 d (N % d) hq hcard (Nat.mod_lt _ hd) hr
    exact Nat.dvd_of_mod_eq_zero this
  obtain ⟨s, rfl⟩ := hdiv
  refine ⟨s, ?_⟩
  rw [DworkFamily.St.Ine]
  intro x
  show (h * (f' ^ s)⁻¹) • x - x ∈ P
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, mul_smul]
  set y := (f' ^ s)⁻¹ • x
  have hx : x = f' ^ s • y := by simp [y]
  have e2 := frob_pow hf' s y
  rw [← hx, hQ, ← pow_mul] at e2
  rw [hN y, e2]

end ArtinGaloisProofs.HeckeCoefficientField
